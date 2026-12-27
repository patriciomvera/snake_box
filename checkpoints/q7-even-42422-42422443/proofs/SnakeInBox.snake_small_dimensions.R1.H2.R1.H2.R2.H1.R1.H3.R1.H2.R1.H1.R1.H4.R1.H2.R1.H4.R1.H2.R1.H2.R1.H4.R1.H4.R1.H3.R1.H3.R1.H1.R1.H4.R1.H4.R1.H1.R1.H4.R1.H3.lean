import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s19084 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035922479141011500) (lf 155653) (lf 155653)) (node (lf 130304812884109) (lf 666609716838957068) (lf 130304812884109) (lf 130304812884109)) (lf 16711884953) (lf 3424565)) (node (node (lf 1400971) (lf 9150666023434607001652) (lf 1400971) (lf 1400971)) (node (lf 9002857885867424759956) (lf 855762000700489742) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9150666052579047833768) (lf 3539325)) (node (node (lf 3825410069) (lf 1135033558256894038) (lf 3825410069) (lf 3825410069)) (node (lf 1135011022429913260) (lf 7674638256163890004000) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 8892402629997261095088) (lf 112159246516300)) (node (node (lf 6641602578041397330052) (lf 1022420479438716948) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399365) (lf 8560262136579375169606) (lf 14027399365) (lf 14027399365)) (lf 14020088513050675347516) (lf 1035930175722176542))) (node (node (node (lf 1597587) (lf 6862999539014284247086) (lf 1597587) (lf 1597587)) (node (lf 105015240155279) (lf 8560009903114404757516) (lf 105015240155279) (lf 105015240155279)) (lf 1876195) (lf 3162439)) (node (node (lf 9961448974183116652550) (lf 1080966172667199546) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1515577) (lf 720657310414012436) (lf 1515577) (lf 1515577)) (lf 7584194637) (lf 112159246352414)) (node (node (lf 1532051) (lf 1135043453861691488) (lf 1532051) (lf 1532051)) (node (lf 1564833) (lf 7969849211738563002400) (lf 1564833) (lf 1564833)) (lf 8121131109) (lf 131950455947360)) (node (node (lf 1384489) (lf 1022418281220735008) (lf 1384489) (lf 1384489)) (lf 130305886822541) (lf 16913465584) (lf 8456421406))) (node (node (node (lf 1171591) (lf 8412634127599762243630) (lf 1171591) (lf 1171591)) (node (lf 11879702697) (lf 7674692288364302270476) (lf 11879702697) (lf 11879702697)) (lf 1892455) (lf 3514795)) (node (node (lf 11879456911) (lf 9150666026733141884986) (lf 11879456911) (lf 11879456911)) (node (lf 1531963) (lf 1044916484390486036) (lf 1531963) (lf 1531963)) (lf 16980484269) (lf 9060728862)) (node (node (lf 34636831121431) (lf 1135039055949430896) (lf 34636831121431) (lf 34636831121431)) (node (lf 11953940559313576148996) (lf 8560118002699601379364) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8121147495) (lf 136348502573176)) (node (node (lf 12416524453) (lf 1022418282294476848) (lf 12416524453) (lf 12416524453)) (lf 62128917192721) (lf 3244303) (lf 1135039055815114782))) (node (node (node (lf 1253521) (lf 8855274923874838855732) (lf 1253521) (lf 1253521)) (node (lf 12550824099) (lf 6493929531958414721038) (lf 12550824099) (lf 12550824099)) (lf 66527500755045) (lf 3457393)) (node (node (lf 10182836929063844724740) (lf 8486529206778466173004) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570860077) (lf 7674692293861860409366) (lf 68723570860077) (lf 68723570860077)) (lf 62129454063665) (lf 1135002772669693998)) (node (node (lf 11476967587) (lf 1022398488803180558) (lf 11476967587) (lf 11476967587)) (node (lf 1035937878814244998) (lf 855785090444673080) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16712130777) (lf 1026916379263352862)) (node (node (lf 1417261) (lf 127558583386204) (lf 1417261) (lf 1417261)) (lf 16443285653) (lf 3195173) (lf 9150395803058917769260)))) (node (node (node (node (lf 286739) (lf 94566456492076) (lf 286739) (lf 286739)) (node (lf 8707709976289488486540) (lf 6936651388628737638412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 8389402717) (lf 3277113)) (node (node (lf 112711552835723) (lf 1116991672091082804) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416606359) (lf 6789077440436839301140) (lf 12416606359) (lf 12416606359)) (lf 909355) (lf 3441023)) (node (node (lf 5973155865) (lf 1135043453861691478) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705567) (lf 7010591498306157215776) (lf 69823216705567) (lf 69823216705567)) (lf 974947) (lf 1135019264605519879)) (node (node (lf 8412526040113757855876) (lf 1022435872601735188) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638077641) (lf 1044953867785830488) (lf 15638077641) (lf 15638077641)) (lf 16980549869) (lf 102263037575198))) (node (node (node (lf 172037) (lf 8412526041208705155118) (lf 172037) (lf 172037)) (node (lf 8781442908838841073806) (lf 7969732107153134878732) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1876069) (lf 3375437)) (node (node (lf 1140973581) (lf 1035930175722487866) (lf 1140973581) (lf 1140973581)) (node (lf 1405189058262794264) (lf 747678908178284564) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 7315693613) (lf 125353386082334)) (node (node (lf 4093911061) (lf 9150621013826612281444) (lf 4093911061) (lf 4093911061)) (node (lf 1548449) (lf 882793494069411872) (lf 1548449) (lf 1548449)) (lf 7852564533) (lf 138546787385351)) (node (node (lf 7046766631) (lf 1022425977802244128) (lf 7046766631) (lf 7046766631)) (lf 129756131000460) (lf 3482023) (lf 136347495694366))) (node (node (node (lf 204817) (lf 1026916379263762478) (lf 204817) (lf 204817)) (node (lf 11879686289) (lf 855760901188861964) (lf 11879686289) (lf 11879686289)) (lf 108202919607636519910162470) (lf 3359079)) (node (node (lf 14026940557) (lf 1135009369135480890) (lf 14026940557) (lf 14026940557)) (node (lf 11585104750433446281258) (lf 6936696430122569564182) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 8523751535) (lf 1135001673158066220)) (node (node (lf 1288063580436160534) (lf 1022405085738827788) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 15369543875) (lf 6789194543922755797030) (lf 15369543875) (lf 15369543875)) (lf 7986798679) (lf 837764092583575582)) (node (node (lf 15637881001) (lf 1022431476971077688) (lf 15637881001) (lf 15637881001)) (lf 14027432137) (lf 3293461) (lf 138546921832478))) (node (node (node (lf 1646745) (lf 918833285802065972) (lf 1646745) (lf 1646745)) (node (lf 33538930286613) (lf 6051252710184853962766) (lf 33538930286613) (lf 33538930286613)) (lf 66527500738601) (lf 3375481)) (node (node (lf 1237015) (lf 9150621000632472748108) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 855766398747000854) (lf 8389107765) (lf 8389107765)) (lf 16175194345) (lf 1116991672560844852)) (node (node (lf 1351717) (lf 1022408384407977998) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 855787289467928636) (lf 5973286983) (lf 5973286983)) (lf 16712114393) (lf 95665967710238)) (node (node (lf 33538124849165) (lf 7674485122781442850828) (lf 33538124849165) (lf 33538124849165)) (lf 134154915709076) (lf 3309863) (lf 837764095133827116)))) (node (node (node (node (lf 1597573) (lf 9298185928430976794668) (lf 1597573) (lf 1597573)) (node (lf 34637904994343) (lf 6789122472035066576908) (lf 34637904994343) (lf 34637904994343)) (lf 53332555735073) (lf 3522875)) (node (node (lf 7527046280383705464964) (lf 8412634134196832010298) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819259559) (lf 6051252713483388846100) (lf 12819259559) (lf 12819259559)) (lf 1941675) (lf 9060728837)) (node (node (lf 14563877015) (lf 1135032458745249888) (lf 14563877015) (lf 14563877015)) (node (lf 12819325103) (lf 7010609512704666730528) (lf 12819325103) (lf 12819325103)) (lf 2007267) (lf 9060483158)) (node (node (lf 10846892702916925472774) (lf 1022418280549646358) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 51132727140421) (lf 1720444884832141422) (lf 1135019264605519902))) (node (node (node (lf 1220741) (lf 837765194645454894) (lf 1220741) (lf 1220741)) (node (lf 1450033) (lf 7010555458514021908492) (lf 1450033) (lf 1450033)) (lf 107598678076771388835266596) (lf 3342673)) (node (node (lf 2214731789) (lf 102263037886522) (lf 2214731789) (lf 2214731789)) (node (lf 1515689) (lf 7969822183543728963604) (lf 1515689) (lf 1515689)) (lf 16175177957) (lf 131948911771655)) (node (node (lf 6241624097) (lf 1080989263351119972) (lf 6241624097) (lf 6241624097)) (node (lf 1450145) (lf 8560226086891635212320) (lf 1450145) (lf 1450145)) (lf 16980549861) (lf 1080989263955099748)) (node (node (lf 3825606697) (lf 1044959918857977888) (lf 3825606697) (lf 3825606697)) (lf 1958097) (lf 3211529) (lf 1117018059967332382))) (node (node (node (lf 598057) (lf 95665968119854) (lf 598057) (lf 598057)) (node (lf 3959857203) (lf 1044912086343974924) (lf 3959857203) (lf 3959857203)) (lf 135805324288199) (lf 3309929)) (node (node (lf 1204243) (lf 1080976068271849548) (lf 1204243) (lf 1204243)) (node (lf 12819325107) (lf 6936714444521079078934) (lf 12819325107) (lf 12819325107)) (lf 8523735087) (lf 837765192095219719)) (node (node (lf 53328528793617) (lf 1022418279878557708) (lf 53328528793617) (lf 53328528793617)) (node (lf 8412634141899923931268) (lf 8560118009296671146032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2039929) (lf 1026915279751708702)) (node (node (lf 3959808043) (lf 124807186972732) (lf 3959808043) (lf 3959808043)) (lf 16174948497) (lf 3326231) (lf 783720899605282860))) (node (node (node (lf 1006739467) (lf 1135006070466068532) (lf 1006739467) (lf 1006739467)) (node (lf 103915996995733) (lf 7674566188674247294990) (lf 103915996995733) (lf 103915996995733)) (lf 136905372803303) (lf 3187075)) (node (node (lf 10256777027746147745798) (lf 1135019264740130892) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16980091067) (lf 7010501426313609642016) (lf 16980091067) (lf 16980091067)) (lf 16175177961) (lf 918836583665713159)) (node (node (lf 88253503491431971867082756) (lf 1022425976594284558) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028805) (lf 972880879779774524) (lf 7047028805) (lf 7047028805)) (lf 16711884985) (lf 1080962874132037662)) (node (node (lf 103915460059301) (lf 6051198665889813790732) (lf 103915460059301) (lf 103915460059301)) (lf 12618104419557713788950) (lf 3359023) (lf 9297996777246626889772)))) (node (node (node (node (lf 1597575) (lf 9298239971626505338924) (lf 1597575) (lf 1597575)) (node (lf 91277957880799342247591950) (lf 7305631306099873546252) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 1585320401323032608) (lf 3547567)) (node (node (lf 25840603766799) (lf 9298077849736501100602) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107989974287270038) (lf 7010483405318030360596) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 130857723248810) (lf 98965106622494)) (node (node (lf 12416458905) (lf 126452293746784) (lf 12416458905) (lf 12416458905)) (node (lf 1564861) (lf 8560136014899087638560) (lf 1564861) (lf 1564861)) (lf 1859763) (lf 9060728918)) (node (node (lf 11745419427) (lf 124804636835862) (lf 11745419427) (lf 11745419427)) (lf 100344827939109294114897932) (lf 14093884496544902529086) (lf 126450683002910))) (node (node (node (lf 122887) (lf 9297996778346138517550) (lf 122887) (lf 122887)) (node (lf 11216124826914795094032) (lf 6936804511016068513804) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 9003074085041039229124) (lf 3375457)) (node (node (lf 5436088337) (lf 8855473085556978401338) (lf 5436088337) (lf 5436088337)) (node (lf 12416622761) (lf 855765299235373076) (lf 12416622761) (lf 12416622761)) (lf 16980484325) (lf 138546786844679)) (node (node (lf 6241624077) (lf 1117019159881777254) (lf 6241624077) (lf 6241624077)) (node (lf 13356277955) (lf 6789194542823244169252) (lf 13356277955) (lf 13356277955)) (lf 16443547829) (lf 126452897923174)) (node (node (lf 11879653543) (lf 1022413883576811558) (lf 11879653543) (lf 11879653543)) (lf 130855843971214) (lf 3326217) (lf 1117019159478976542))) (node (node (node (lf 1384583) (lf 9298239972726016966702) (lf 1384583) (lf 1384583)) (node (lf 12148170899) (lf 7010429358823966933006) (lf 12148170899) (lf 12148170899)) (lf 9076870068535266394278) (lf 3285391)) (node (node (lf 1237139) (lf 1035940071327137868) (lf 1237139) (lf 1237139)) (node (lf 33539064504365) (lf 7010591492808599076886) (lf 33539064504365) (lf 33539064504365)) (lf 1958119) (lf 1026916381478387758)) (node (node (lf 10805772432) (lf 1022431474018287628) (lf 10805772432) (lf 10805772432)) (node (lf 12027664485213765386246) (lf 936845485690978352) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 13872496543863466033208) (lf 94566456066078)) (node (node (lf 12550791339) (lf 1022435876628267088) (lf 12550791339) (lf 12550791339)) (lf 5839151171) (lf 3359007) (lf 6862999537914772619308))) (node (node (node (lf 1155211) (lf 98964503003188) (lf 1155211) (lf 1155211)) (node (lf 101716973625493) (lf 7010591488410552565774) (lf 101716973625493) (lf 101716973625493)) (lf 9150666052579048063176) (lf 3416479)) (node (node (lf 2214797335) (lf 8456503382) (lf 2214797335) (lf 2214797335)) (node (lf 12685058221) (lf 747685505248051232) (lf 12685058221) (lf 12685058221)) (lf 16175145169) (lf 1035930175722176519)) (node (node (lf 99517413499043) (lf 1044959917650018318) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 936853182272372798) (lf 13490512069) (lf 13490512069)) (lf 1040507) (lf 918836583665713182)) (node (node (lf 97318390243469) (lf 7010429357724455305228) (lf 97318390243469) (lf 97318390243469)) (lf 66526426882073) (lf 3244337) (lf 8855355984270085161004))))) (node (node (node (node (node (lf 548869) (lf 1026915279752134700) (lf 548869) (lf 548869)) (node (lf 6936768500368374268044) (lf 8559955859918876213260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 136354006106264) (lf 3178809)) (node (node (lf 1155085) (lf 9298239976024551850036) (lf 1155085) (lf 1155085)) (node (lf 9002839869819446395028) (lf 936826793993306126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9150666052578913616040) (lf 3359103)) (node (node (lf 5972893717) (lf 1117024657037197398) (lf 5972893717) (lf 5972893717)) (node (lf 1564735) (lf 7969786161343779700768) (lf 1564735) (lf 1564735)) (lf 974965) (lf 1035940073541779532)) (node (node (lf 8412490009117514285188) (lf 1022424877485293588) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270277) (lf 972891874896052304) (lf 14564270277) (lf 14564270277)) (lf 14020088513050675216444) (lf 1080966172666970142))) (node (node (node (lf 1597603) (lf 7527082325669036064814) (lf 1597603) (lf 1597603)) (node (lf 96218744414351) (lf 6936714439023520940044) (lf 96218744414351) (lf 96218744414351)) (lf 1892579) (lf 3260743)) (node (node (lf 11745239183) (lf 1116994970223034426) (lf 11745239183) (lf 11745239183)) (node (lf 66524279119913) (lf 8560009907512451268628) (lf 66524279119913) (lf 66524279119913)) (lf 7584194605) (lf 9060401182)) (node (node (lf 1532043) (lf 136347898544224) (lf 1532043) (lf 1532043)) (node (lf 12685090993) (lf 855771896305139744) (lf 12685090993) (lf 12685090993)) (lf 8121131061) (lf 136348368306272)) (node (node (lf 2751782949) (lf 1022420480244023328) (lf 2751782949) (lf 2751782949)) (lf 129756332400836) (lf 3162371) (lf 125351037239326))) (node (node (node (lf 1237127) (lf 9150503890549486485550) (lf 1237127) (lf 1237127)) (node (lf 11879702673) (lf 846753701934104588) (lf 11879702673) (lf 11879702673)) (lf 57731273252903) (lf 3375461)) (node (node (lf 14026940559) (lf 9298239979323086733370) (lf 14026940559) (lf 14026940559)) (node (lf 94905178124558541550665770) (lf 6051252714582900473878) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15906480301) (lf 94567060471852)) (node (node (lf 34636831121423) (lf 1022395190134030348) (lf 34636831121423) (lf 34636831121423)) (node (lf 13490495683) (lf 7010609514903689986084) (lf 13490495683) (lf 13490495683)) (lf 8121147479) (lf 138547525828732)) (node (node (lf 15637749925) (lf 1022431476434206768) (lf 15637749925) (lf 15637749925)) (lf 12396716465226405969936) (lf 3195157) (lf 131949851967518))) (node (node (node (lf 1384593) (lf 9150422829054728552500) (lf 1384593) (lf 1384593)) (node (lf 12550824083) (lf 6789077437138304417806) (lf 12550824083) (lf 12550824083)) (lf 66528037642343) (lf 3482023)) (node (node (lf 12147925139) (lf 9150611993433217990732) (lf 12147925139) (lf 12147925139)) (node (lf 8389107771) (lf 7969840199041750106134) (lf 8389107771) (lf 8389107771)) (lf 13577312605488510992464) (lf 95666572345390)) (node (node (lf 12013838499) (lf 1022399588314824718) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 972878680756518968) (lf 1646665) (lf 1646665)) (lf 136905775456473) (lf 1035923578652311582)) (node (node (lf 33538393350181) (lf 5460875833932270125068) (lf 33538393350181) (lf 33538393350181)) (lf 16376332484) (lf 3227941) (lf 9297969755648862617644)))) (node (node (node (node (lf 548883) (lf 8486529189186280128556) (lf 548883) (lf 548883)) (node (lf 8707709974640019669132) (lf 675616916093714444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8389369933) (lf 3309881)) (node (node (lf 112711552868493) (lf 1135006070600597556) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819308711) (lf 6936651393026784149524) (lf 12819308711) (lf 12819308711)) (lf 109412288176133264657432618) (lf 3473791)) (node (node (lf 10268893333) (lf 1035953265466703968) (lf 10268893333) (lf 10268893333)) (node (lf 69823216607263) (lf 7969822190140798730272) (lf 69823216607263) (lf 69823216607263)) (lf 974899) (lf 1135019265344110668)) (node (node (lf 1368103) (lf 124804502618132) (lf 1368103) (lf 1368103)) (lf 15638143177) (lf 16980549821) (lf 112155958018078))) (node (node (node (lf 303109) (lf 9150395804158429397038) (lf 303109) (lf 303109)) (node (lf 8781505959783715651726) (lf 738667310877016076) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 57731139018789) (lf 3211601)) (node (node (lf 2214731791) (lf 1080966172667281466) (lf 2214731791) (lf 2214731791)) (node (lf 11511308765289616048152) (lf 6936768486617095995412) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 8389501005) (lf 126450682544135)) (node (node (lf 6241394709) (lf 1035953267077333092) (lf 6241394709) (lf 6241394709)) (node (lf 12416589985) (lf 891800693324169248) (lf 12416589985) (lf 12416589985)) (lf 16712114405) (lf 138547525812320)) (node (node (lf 3288670245) (lf 1022431475360464928) (lf 3288670245) (lf 3288670245)) (lf 1712327) (lf 3514795) (lf 138546787385374))) (node (node (node (lf 335889) (lf 1080959575597514798) (lf 335889) (lf 335889)) (node (lf 16174686381) (lf 891789698207891468) (lf 16174686381) (lf 16174686381)) (lf 108203214782563297027211302) (lf 3424615)) (node (node (lf 11879587985) (lf 112156629188684) (lf 11879587985) (lf 11879587985)) (node (lf 11585104751532957909034) (lf 7010483406417541988374) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 7584210991) (lf 94567060717612)) (node (node (lf 1318945) (lf 1022407284762116108) (lf 1318945) (lf 1318945)) (node (lf 13758963909) (lf 8560081975002093977638) (lf 13758963909) (lf 13758963909)) (lf 16712130791) (lf 918828887084204062)) (node (node (lf 1400875) (lf 124806918537272) (lf 1400875) (lf 1400875)) (lf 16174948557) (lf 3227927) (lf 6641611587432091074604))) (node (node (node (lf 1646761) (lf 9150503893848021368884) (lf 1646761) (lf 1646761)) (node (lf 31339638464533) (lf 6493974567954688507918) (lf 31339638464533) (lf 31339638464533)) (lf 108807751456828358694338600) (lf 3408249)) (node (node (lf 47830836387863) (lf 9150666036628746534988) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107757) (lf 7674737329858134196246) (lf 8389107757) (lf 8389107757)) (lf 16175194321) (lf 1116991672695062580)) (node (node (lf 29140078338083) (lf 1022413881966198798) (lf 29140078338083) (lf 29140078338083)) (node (lf 7047028807) (lf 8560145037491505184828) (lf 7047028807) (lf 7047028807)) (lf 136905641238745) (lf 837768490630152222)) (node (node (lf 90673421238059478307651620) (lf 639588119074684940) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 16376168596) (lf 3375405) (lf 8412553061706957799468)))) (node (node (node (node (lf 1138823) (lf 1026915281496997932) (lf 1138823) (lf 1138823)) (node (lf 26941189316623) (lf 6936696424625011425292) (lf 26941189316623) (lf 26941189316623)) (lf 53332287299617) (lf 3162431)) (node (node (lf 918828891447050372) (lf 8486421110491804434490) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12013854871) (lf 6493974571253223391252) (lf 12013854871) (lf 12013854871)) (lf 1958115) (lf 94567060045854)) (node (node (lf 10805780629) (lf 125352782102624) (lf 10805780629) (lf 10805780629)) (node (lf 1564847) (lf 7674692299359418548256) (lf 1564847) (lf 1564847)) (lf 2007219) (lf 125353386082390)) (node (node (lf 10847144904496058220550) (lf 1022420479572934678) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 44535388872717) (lf 14093884496544902529086) (lf 112158642372638))) (node (node (node (lf 1351813) (lf 8412553062806469427246) (lf 1351813) (lf 1351813)) (node (lf 62125695688749) (lf 7674638245168773726220) (lf 62125695688749) (lf 62125695688749)) (lf 130307766132933) (lf 3424599)) (node (node (lf 3288473613) (lf 8486529196882861523002) (lf 3288473613) (lf 3288473613)) (node (lf 1515673) (lf 828743701471100948) (lf 1515673) (lf 1515673)) (lf 16980517101) (lf 131950455947294)) (node (node (lf 4093812749) (lf 9150666050922397696102) (lf 4093812749) (lf 4093812749)) (node (lf 855787295642878112) (lf 972865486616985632) (lf 855787295642878112) (lf 855787295642878112)) (lf 2072821) (lf 1135032459483644004)) (node (node (lf 7046832169) (lf 1022413883442593828) (lf 7046832169) (lf 7046832169)) (lf 1712271) (lf 3227913) (lf 1135032458745249822))) (node (node (node (lf 79791760605869320014184452) (lf 9150611976940543574062) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1482931) (lf 5534689832924518449166) (lf 1482931) (lf 1482931)) (lf 128108608413863) (lf 3359083)) (node (node (lf 1543675923) (lf 1117004865827684428) (lf 1543675923) (lf 1543675923)) (node (lf 12819325099) (lf 6936723451720333836310) (lf 12819325099) (lf 12819325099)) (lf 16175194343) (lf 837765197262700590)) (node (node (lf 6509830169) (lf 1022420478901846028) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 7010609521500759752752) (lf 1630279) (lf 1630279)) (lf 66527500640313) (lf 1035922479140667422)) (node (node (lf 11745468587) (lf 124807723843652) (lf 11745468587) (lf 11745468587)) (lf 132505178579145) (lf 3375389) (lf 8412499018511429255212))) (node (node (node (lf 2885787659) (lf 1080962874132398132) (lf 2885787659) (lf 2885787659)) (node (lf 99517816152213) (lf 720654011879129102) (lf 99517816152213) (lf 99517816152213)) (lf 132506789404841) (lf 3219847)) (node (node (lf 83573018345606) (lf 131948912312406) (lf 83573018345606) (lf 83573018345606)) (node (lf 103916399665325) (lf 7674584212968361459744) (lf 103916399665325) (lf 103916399665325)) (lf 16175177937) (lf 918836587625283642)) (node (node (lf 88255274378863047984037892) (lf 1022431474152505358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973352521) (lf 1044938474623041596) (lf 5973352521) (lf 5973352521)) (lf 136904835801273) (lf 1116991671687872542)) (node (node (lf 95119232770189) (lf 6493920523659648335884) (lf 95119232770189) (lf 95119232770189)) (lf 12618104419557713690646) (lf 3457327) (lf 837764097147093036)))) (node (node (node (node (lf 1335435) (lf 1080958477025542188) (lf 1335435) (lf 1335435)) (node (lf 105015240155303) (lf 7674566187574735667212) (lf 105015240155303) (lf 105015240155303)) (lf 1585320401054597152) (lf 3195205)) (node (node (lf 25840603750411) (lf 918836587021303866) (lf 25840603750411) (lf 25840603750411)) (node (lf 1107986675349635222) (lf 7305631310497920057364) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1941613) (lf 102258473943045)) (node (node (lf 14563942553) (lf 1117024657037197408) (lf 14563942553) (lf 14563942553)) (node (lf 12819308721) (lf 7231979448788838760480) (lf 12819308721) (lf 12819308721)) (lf 135256306630834) (lf 125353251864672)) (node (node (lf 15503515811) (lf 1022407286104293408) (lf 15503515811) (lf 15503515811)) (lf 130306155323589) (lf 2072825) (lf 131948912230430))) (node (node (node (lf 188423) (lf 837765196658720814) (lf 188423) (lf 188423)) (node (lf 11216124826914660876304) (lf 7010591487311040937996) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 9003074085041039229092) (lf 3408225)) (node (node (lf 5436219409) (lf 9150620990736868098106) (lf 5436219409) (lf 5436219409)) (node (lf 16711622837) (lf 891794096254402580) (lf 16711622837) (lf 16711622837)) (lf 15906676941) (lf 138547525812254)) (node (node (lf 1279072875734892564) (lf 1135033558391292006) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 124258103099587) (lf 7969786163542802956324) (lf 124258103099587) (lf 124258103099587)) (lf 2007221) (lf 1135039056553410672)) (node (node (lf 12416524455) (lf 1022431475763118118) (lf 12416524455) (lf 12416524455)) (lf 1712209) (lf 3195149) (lf 1135033558256893982))) (node (node (node (lf 1646727) (lf 1080959576537169966) (lf 1646727) (lf 1646727)) (node (lf 1532083) (lf 7305577264003856629774) (lf 1532083) (lf 1532083)) (lf 9076870067985174806694) (lf 3375473)) (node (node (lf 12013723795) (lf 1117004865827766348) (lf 12013723795) (lf 12013723795)) (node (lf 4094124085) (lf 828744800982728726) (lf 4094124085) (lf 4094124085)) (lf 16040911023) (lf 1026916381612605486)) (node (node (lf 1335331) (lf 1022435872064864268) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 972874282710007856) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 13872496543862660726840) (lf 810743593928343582)) (node (node (lf 12550758563) (lf 124808529150032) (lf 12550758563) (lf 12550758563)) (lf 16443449541) (lf 3490079) (lf 7527082324569524437036))) (node (node (node (lf 11476770955) (lf 9150611980239078457396) (lf 11476770955) (lf 11476770955)) (node (lf 103915996881045) (lf 7305739393590442262542) (lf 103915996881045) (lf 103915996881045)) (lf 9150666052579048063144) (lf 3441021)) (node (node (lf 3825410071) (lf 1117018059967332438) (lf 3825410071) (lf 3825410071)) (node (lf 16980091061) (lf 6789194540624220913696) (lf 16980091061) (lf 16980091061)) (lf 16175145137) (lf 1080966174210916410)) (node (node (lf 125906229436579) (lf 1022399588717477908) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399367) (lf 972881979291402302) (lf 14027399367) (lf 14027399367)) (lf 1007675) (lf 102260353220638)) (node (node (lf 103915728511117) (lf 7305577262904345001996) (lf 103915728511117) (lf 103915728511117)) (lf 12691792317210438467608) (lf 3260721) (lf 9150503889449974857772))))) (node (node (node (node (node (lf 286727) (lf 1116987273641721900) (lf 286727) (lf 286727)) (node (lf 8707709976289488486564) (lf 5903633720499123699724) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 68725987057741) (lf 3211577)) (node (node (lf 5167751181) (lf 1080962875072053300) (lf 5167751181) (lf 5167751181)) (node (lf 9002857884217955877012) (lf 972855591012335630) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 909421) (lf 3383707)) (node (node (lf 3825475609) (lf 1135039055815114838) (lf 3825475609) (lf 3825475609)) (node (lf 34638576082975) (lf 792721501521838112) (lf 34638576082975) (lf 34638576082975)) (lf 958547) (lf 1080976069815566412)) (node (node (lf 8412526037914533249156) (lf 1022425976996937748) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012101) (lf 8560262142076933308496) (lf 15638012101) (lf 15638012101)) (lf 14020088513050138345532) (lf 1116994970222805022))) (node (node (node (lf 7158066364012550996100) (lf 810743596210094126) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7010555477762724118670) (lf 7305649320498383061004) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1859779) (lf 3293511)) (node (node (lf 783705509597364358) (lf 1135009369000951866) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 66524279119897) (lf 6936714443421567451156) (lf 66524279119897) (lf 66524279119897)) (lf 8389501029) (lf 9060483102)) (node (node (lf 12483444874) (lf 138546921832544) (lf 12483444874) (lf 12483444874)) (node (lf 1548473) (lf 8560145022098342395936) (lf 1548473) (lf 1548473)) (lf 8389566565) (lf 136348502524000)) (node (node (lf 3288670247) (lf 1022421579755667488) (lf 3288670247) (lf 3288670247)) (lf 1062963875027648652) (lf 3416479) (lf 126450683084830))) (node (node (node (lf 1368199) (lf 9298077843139431333934) (lf 1368199) (lf 1368199)) (node (lf 16174686383) (lf 8560136003903971360780) (lf 16174686383) (lf 16174686383)) (lf 108203214782563847118798918) (lf 3424613)) (node (node (lf 10805715085) (lf 1080966173606936634) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751533025091634) (lf 6493974572352735019030) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1957999) (lf 1035922481355735084)) (node (node (lf 34636696838159) (lf 1022398488668962828) (lf 34636696838159) (lf 34636696838159)) (node (lf 13758931139) (lf 846766896073637924) (lf 13758931139) (lf 13758931139)) (lf 8523800679) (lf 783720896249823262)) (node (node (lf 12416589993) (lf 124806381666352) (lf 12416589993) (lf 12416589993)) (lf 12396716473473078722576) (lf 3227925) (lf 1135043453861691422))) (node (node (node (lf 1646737) (lf 9297996781644673400884) (lf 1646737) (lf 1646737)) (node (lf 1482805) (lf 6936651389728249266190) (lf 1482805) (lf 1482805)) (lf 66528037642341) (lf 3424627)) (node (node (lf 12147957909) (lf 9298185946023162839116) (lf 12147957909) (lf 12147957909)) (node (lf 4094074925) (lf 846759199492243478) (lf 4094074925) (lf 4094074925)) (lf 13577312605488510992432) (lf 98965106982964)) (node (node (lf 11476983971) (lf 1022405085873045518) (lf 11476983971) (lf 11476983971)) (node (lf 4899528773) (lf 1044936275599786040) (lf 4899528773) (lf 4899528773)) (lf 136905775456441) (lf 1080959575597105182)) (node (node (lf 26941055082509) (lf 5903597691702104670220) (lf 26941055082509) (lf 26941055082509)) (lf 14497120404) (lf 3309861) (lf 810742499382820908)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855464070661142249516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488437388) (lf 6051252709085342334988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 53332555800657) (lf 3359035)) (node (node (lf 774698310208405636) (lf 918836584336949306) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819308695) (lf 7010438369321756573716) (lf 12819308695) (lf 12819308695)) (lf 1958125) (lf 3506559)) (node (node (lf 10805780631) (lf 1080989262411497568) (lf 10805780631) (lf 10805780631)) (node (lf 1432179320012783646) (lf 828750298540867616) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 111830139851395718072385586) (lf 112159246762060)) (node (node (lf 56628003282983) (lf 1044959918052671508) (lf 56628003282983) (lf 56628003282983)) (lf 1679437) (lf 16980484285) (lf 112156629106718))) (node (node (node (lf 565253) (lf 7527109347266800336942) (lf 565253) (lf 565253)) (node (lf 8781505959783715618958) (lf 747674510131773452) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 107598678076773038304280644) (lf 3244369)) (node (node (lf 3288473615) (lf 1116994970223116346) (lf 3288473615) (lf 3288473615)) (node (lf 1515701) (lf 792714904452071444) (lf 1515701) (lf 1515701)) (lf 8389500973) (lf 126452897726494)) (node (node (lf 4093911053) (lf 9150666049822886068324) (lf 4093911053) (lf 4093911053)) (node (lf 1515697) (lf 7969930276531855818784) (lf 1515697) (lf 1515697)) (lf 2040053) (lf 9060728928)) (node (node (lf 3825541157) (lf 1022435873407041568) (lf 3825541157) (lf 3825541157)) (lf 16040730823) (lf 3383707) (lf 8456503326))) (node (node (node (lf 598033) (lf 1116988373153349678) (lf 598033) (lf 598033)) (node (lf 8855234388183685070992) (lf 936825694481678348) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 131407277777095) (lf 3457383)) (node (node (lf 14027071633) (lf 1026932871938097228) (lf 14027071633) (lf 14027071633)) (node (lf 12819341499) (lf 7305631311597431685142) (lf 12819341499) (lf 12819341499)) (lf 8523735143) (lf 837765192095219717)) (node (node (lf 6509830175) (lf 1022408384273760268) (lf 6509830175) (lf 6509830175)) (node (lf 15369576645) (lf 8560118003799113007142) (lf 15369576645) (lf 15369576645)) (lf 2040055) (lf 94563771711518)) (node (node (lf 3154485291) (lf 1022424880169648188) (lf 3154485291) (lf 3154485291)) (lf 14027432081) (lf 3277079) (lf 6862972516317008347180))) (node (node (node (lf 7379454317793767374980) (lf 9298077846437966217268) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538661720085) (lf 6789122473134578204686) (lf 33538661720085) (lf 33538661720085)) (lf 132506789404901) (lf 3424633)) (node (node (lf 47830836371475) (lf 1080976069211586636) (lf 47830836371475) (lf 47830836371475)) (node (lf 12685107381) (lf 891795195766030358) (lf 12685107381) (lf 12685107381)) (lf 16175194289) (lf 1135006071204577332)) (node (node (lf 29140078370853) (lf 1022418280012775438) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436416069) (lf 7969930291925018607676) (lf 5436416069) (lf 5436416069)) (lf 16712016089) (lf 98961818288158)) (node (node (lf 90673421238059478307651596) (lf 5534689831825006821388) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 48934106587207) (lf 3457325) (lf 8855274919476792344620)))) (node (node (node (node (lf 1204359) (lf 8855473077860397006892) (lf 1204359) (lf 1204359)) (node (lf 34637904994319) (lf 7010483400919983849484) (lf 34637904994319) (lf 34637904994319)) (lf 1585320401323098192) (lf 3309887)) (node (node (lf 918828891648401540) (lf 8855355991966666555450) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 855785096216887446) (lf 6789122476433113088020) (lf 855785096216887446) (lf 855785096216887446)) (lf 1958059) (lf 95660598870021)) (node (node (lf 12416393365) (lf 1080990361923141728) (lf 12416393365) (lf 12416393365)) (node (lf 12819325103) (lf 7969840204539308245024) (lf 12819325103) (lf 12819325103)) (lf 2023651) (lf 126452897726550)) (node (node (lf 11745435815) (lf 1022425977131155478) (lf 11745435815) (lf 11745435815)) (lf 51132727140365) (lf 1720444884832141374) (lf 6443155486))) (node (node (node (lf 1613957) (lf 8855274920576303972398) (lf 1613957) (lf 1613957)) (node (lf 11215841098488869093392) (lf 7969786150348663422988) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 128108474179749) (lf 3277145)) (node (node (lf 5435957261) (lf 8855464078357723643962) (lf 5435957261) (lf 5435957261)) (node (lf 2039993) (lf 7010609506107596963860) (lf 2039993) (lf 2039993)) (lf 16175177933) (lf 136348502523934)) (node (node (lf 6241296397) (lf 9298240003512342544486) (lf 6241296397) (lf 6241296397)) (node (lf 4765294659) (lf 8560262115688654241824) (lf 4765294659) (lf 4765294659)) (lf 16980549813) (lf 1080990363332509798)) (node (node (lf 7046897705) (lf 1022431475628900388) (lf 7046897705) (lf 7046897705)) (lf 1958087) (lf 3260681) (lf 125352782102558))) (node (node (node (lf 1187975) (lf 8855473078959908634670) (lf 1187975) (lf 1187975)) (node (lf 12550840499) (lf 5903624714399380570126) (lf 12550840499) (lf 12550840499)) (lf 135805189808295) (lf 3391851)) (node (node (lf 10134659219) (lf 1135019264605601868) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221098) (lf 6936768487716607623190) (lf 855787295844221098) (lf 855787295844221098)) (lf 1974511) (lf 95666437881902)) (node (node (lf 6509830161) (lf 1022424876948422668) (lf 6509830161) (lf 6509830161)) (node (lf 56630687899719) (lf 846773493143404592) (lf 56630687899719) (lf 56630687899719)) (lf 13872496543863466164312) (lf 1080958476085461022)) (node (node (lf 12550774955) (lf 1022431477910601798) (lf 12550774955) (lf 12550774955)) (lf 132505178579089) (lf 3490077) (lf 9150368781461153497132))) (node (node (node (lf 5033271307) (lf 1116991671688233012) (lf 5033271307) (lf 5033271307)) (node (lf 103916265447589) (lf 7305649321597894688782) (lf 103916265447589) (lf 103916265447589)) (lf 136904835899593) (lf 3375485)) (node (node (lf 1253401) (lf 136347495694422) (lf 1253401) (lf 1253401)) (node (lf 139100906021045) (lf 738678305993293856) (lf 139100906021045) (lf 139100906021045)) (lf 16175177905) (lf 102263641866298)) (node (node (lf 88255274414891845003001860) (lf 1022435872199081998) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047094345) (lf 891817185998585918) (lf 7047094345) (lf 7047094345)) (lf 9187586568371679461560) (lf 1135006070465789982)) (node (node (lf 103915460059277) (lf 6789068428839538032652) (lf 103915460059277) (lf 103915460059277)) (lf 1777753) (lf 3178801) (lf 918828887755554860)))) (node (node (node (node (lf 1597579) (lf 9298276000423524368428) (lf 1597579) (lf 1597579)) (node (lf 97318524477583) (lf 7969714092754625363980) (lf 97318524477583) (lf 97318524477583)) (lf 827491) (lf 3293509)) (node (node (lf 81604190059559036492267526) (lf 102261024538682) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1107989974287171734) (lf 7674566191972782178324) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 7584194661) (lf 102258473943047)) (node (node (lf 14564139161) (lf 1135039055815114848) (lf 14564139161) (lf 14564139161)) (node (lf 1564857) (lf 7305766425083811184672) (lf 1564857) (lf 1564857)) (lf 2007157) (lf 125353386082400)) (node (node (lf 15503581351) (lf 1022408385615937568) (lf 15503581351) (lf 15503581351)) (lf 114912724033677) (lf 2072817) (lf 136347495612446))) (node (node (node (lf 319495) (lf 918829987267182638) (lf 319495) (lf 319495)) (node (lf 11879702701) (lf 828739303424589836) (lf 11879702701) (lf 11879702701)) (lf 9003056068993060733092) (lf 3440993)) (node (node (lf 9731956877) (lf 9298194943326812946490) (lf 9731956877) (lf 9731956877)) (node (lf 16711622825) (lf 936830092528189460) (lf 16711622825) (lf 16711622825)) (lf 15906676909) (lf 8926511134)) (node (node (lf 1279072875734892556) (lf 9298276037806919712880) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 1613893) (lf 8560081973902582349860) (lf 1613893) (lf 1613893)) (lf 2023543) (lf 131950456062064)) (node (node (lf 15637749927) (lf 124805710577702) (lf 15637749927) (lf 15637749927)) (lf 53331750395977) (lf 3244301) (lf 126452293746718))) (node (node (node (lf 1253509) (lf 7527109350565335220276) (lf 1253509) (lf 1253509)) (node (lf 1466531) (lf 666610816350584846) (lf 1466531) (lf 1466531)) (lf 1908841) (lf 3408241)) (node (node (lf 1466515) (lf 1135019264605683788) (lf 1466515) (lf 1466515)) (node (lf 68723570860085) (lf 7231970436092025864214) (lf 68723570860085) (lf 68723570860085)) (lf 1958063) (lf 1035923580867362862)) (node (node (lf 2617548835) (lf 124803965747212) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 846777891189915704) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13872496542763149099064) (lf 95663283355678)) (node (node (lf 12550758539) (lf 1044959922079203408) (lf 12550758539) (lf 12550758539)) (lf 14564237461) (lf 3326241) (lf 810742497369554988))) (node (node (node (lf 1171595) (lf 8855473082258443518004) (lf 1171595) (lf 1171595)) (node (lf 6936804533563976614036) (lf 7674692289463813898254) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8855486620552901755048) (lf 3473789)) (node (node (lf 5972893719) (lf 1080990361923141718) (lf 5972893719) (lf 5972893719)) (node (lf 16980091053) (lf 6936768493214165762080) (lf 16980091053) (lf 16980091053)) (lf 132506789224625) (lf 112159246434380)) (node (node (lf 99517413531813) (lf 1022405086275698708) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270279) (lf 1044939574134669374) (lf 14564270279) (lf 14564270279)) (lf 2072701) (lf 102261024309278)) (node (node (lf 103915460010125) (lf 7674512144379207122956) (lf 103915460010125) (lf 103915460010125)) (lf 12691900407449987383320) (lf 3309873) (lf 9298077842039919706156))))) (node (node (node (node (node (lf 155659) (lf 1135001672419639340) (lf 155659) (lf 155659)) (node (lf 8707655931444491223180) (lf 6051207673089068548108) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6510321741) (lf 3227961)) (node (node (lf 81000834017446539126980612) (lf 9298276004821570879540) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857885867424645268) (lf 5903633724897170210836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 892971) (lf 3408255)) (node (node (lf 5972959257) (lf 131949851967574) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705583) (lf 8560081971703559094304) (lf 69823216705583) (lf 69823216705583)) (lf 958515) (lf 1135019264605519877)) (node (node (lf 8412526040113556504708) (lf 1022431474555158548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564335817) (lf 1044949469739319376) (lf 14564335817) (lf 14564335817)) (lf 114852565098911132447113276) (lf 1135009369000722462))) (node (node (node (lf 106501) (lf 810743596881182766) (lf 106501) (lf 106501)) (node (lf 8781505959783715651750) (lf 7674584201973245181964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1859747) (lf 3342663)) (node (node (lf 1187857) (lf 1026922976333529146) (lf 1187857) (lf 1187857)) (node (lf 1405154423310975000) (lf 738671708923527188) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 7315693645) (lf 125351036698629)) (node (node (lf 2214764557) (lf 8855473108646722584676) (lf 2214764557) (lf 2214764557)) (node (lf 1548465) (lf 7674728328156437577760) (lf 1548465) (lf 1548465)) (lf 8389566517) (lf 138546787385349)) (node (node (lf 3825541159) (lf 1022424878290599968) (lf 3825541159) (lf 3825541159)) (lf 129756332400780) (lf 3449251) (lf 131948912312350))) (node (node (node (lf 1630343) (lf 1080959575597432878) (lf 1630343) (lf 1630343)) (node (lf 11879686313) (lf 7674701295563557027852) (lf 11879686313) (lf 11879686313)) (lf 108203214782563847118798886) (lf 3457381)) (node (node (lf 11879456909) (lf 9298276008120105762874) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751533025091626) (lf 6789122477532624715798) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 7584211047) (lf 1080958476085460999)) (node (node (lf 1288047087694561294) (lf 1022399588180606988) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 125907840311491) (lf 1044925280483508260) (lf 125907840311491) (lf 125907840311491)) (lf 8523800663) (lf 810742494416699422)) (node (node (lf 15637815465) (lf 1044959919931719728) (lf 15637815465) (lf 15637815465)) (lf 101553901350691461164236816) (lf 3277077) (lf 136347898544158))) (node (node (node (lf 1384601) (lf 837768495193604148) (lf 1384601) (lf 1384601)) (node (lf 33538930286629) (lf 675618015605342222) (lf 33538930286629) (lf 33538930286629)) (lf 66527500738633) (lf 3252619)) (node (node (lf 810731505810817156) (lf 8855473095452583051340) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570810925) (lf 8560136009401529499670) (lf 68723570810925) (lf 68723570810925)) (lf 13577312605488510795824) (lf 1080962875676033076)) (node (node (lf 12013887651) (lf 1022407284896333838) (lf 12013887651) (lf 12013887651)) (node (lf 5436416071) (lf 7674701321951836094524) (lf 5436416071) (lf 5436416071)) (lf 16712114409) (lf 1135002771930857502)) (node (node (lf 33538393350157) (lf 6493893502061884063756) (lf 33538393350157) (lf 33538393350157)) (lf 16376332436) (lf 3162407) (lf 7527109346167288709164)))) (node (node (node (node (lf 1204357) (lf 9150611975841031946284) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 6493974566855176880140) (lf 1433647) (lf 1433647)) (lf 53332555800609) (lf 3391803)) (node (node (lf 918813498284261508) (lf 918836585008037946) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16577405079) (lf 675621314140225556) (lf 16577405079) (lf 16577405079)) (lf 1941731) (lf 3539327)) (node (node (lf 12416393367) (lf 1117018059967332448) (lf 12416393367) (lf 12416393367)) (node (lf 1564859) (lf 8560118000500578123808) (lf 1564859) (lf 1564859)) (lf 2023669) (lf 6443155461)) (node (node (lf 56628003266595) (lf 1022405086409916438) (lf 56628003266595) (lf 56628003266595)) (lf 51132727140427) (lf 139104597409980) (lf 1035940071326973982))) (node (node (node (lf 1155205) (lf 837765193974366254) (lf 1155205) (lf 1155205)) (node (lf 8781505959233624260750) (lf 6936768482219049484300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 107598678076773038304280612) (lf 3293521)) (node (node (lf 5435957263) (lf 1135009369001033786) (lf 5435957263) (lf 5435957263)) (node (lf 16711622837) (lf 6936804515414115024916) (lf 16711622837) (lf 16711622837)) (lf 7315497005) (lf 131948911771653)) (node (node (lf 6241394701) (lf 9298240002412830916708) (lf 6241394701) (lf 6241394701)) (node (lf 1515681) (lf 936836689597956128) (lf 1515681) (lf 1515681)) (lf 16712114357) (lf 1035953267681312868)) (node (node (lf 7046766629) (lf 124805307924512) (lf 7046766629) (lf 7046766629)) (lf 14027382927) (lf 3178761) (lf 1035953265466703902))) (node (node (node (lf 598041) (lf 1135002771931267118) (lf 598041) (lf 598041)) (node (lf 1466419) (lf 972854491500707852) (lf 1466419) (lf 1466419)) (lf 131407277777063) (lf 3178857)) (node (node (lf 14027202705) (lf 1035940071327055948) (lf 14027202705) (lf 14027202705)) (node (lf 12685107371) (lf 720658409925640214) (lf 12685107371) (lf 12685107371)) (lf 7449927727) (lf 837765197128482862)) (node (node (lf 53328528793625) (lf 1022413881831981068) (lf 53328528793625) (lf 53328528793625)) (node (lf 15369609413) (lf 936839988132839462) (lf 15369609413) (lf 15369609413)) (lf 2023655) (lf 94564442800158)) (node (node (lf 3959791659) (lf 1022431477239513148) (lf 3959791659) (lf 3959791659)) (lf 16174948553) (lf 3293463) (lf 7527055302971760164908))) (node (node (node (lf 1138699) (lf 1116991671688151092) (lf 1138699) (lf 1138699)) (node (lf 93091568025196665124454420) (lf 7010483402019495477262) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 136904835916005) (lf 3449251)) (node (node (lf 10256524826167014998022) (lf 9298276018015710412876) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685107373) (lf 936831192039817238) (lf 12685107373) (lf 12685107373)) (lf 132507191877809) (lf 918836583665713157)) (node (node (lf 55528894341157) (lf 1022421578547707918) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 936852082760745020) (lf 5973286981) (lf 5973286981)) (lf 16712016057) (lf 98962489376798)) (node (node (lf 90673421238057828838834188) (lf 5903624713299868942348) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 48934106488855) (lf 3522861) (lf 9150422824656682041388)))) (node (node (node (node (lf 1335431) (lf 9150666019036560490540) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169894) (lf 7231844329804901122060) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1585320401323098144) (lf 3350935)) (node (node (lf 1171471) (lf 9150503897146556252218) (lf 1171471) (lf 1171471)) (node (lf 1107989974287270054) (lf 6936696429023057936404) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 1859755) (lf 95666571690014)) (node (node (lf 14563877013) (lf 1117019159478976608) (lf 14563877013) (lf 14563877013)) (node (lf 12819341473) (lf 846764697050382368) (lf 12819341473) (lf 12819341473)) (lf 2023603) (lf 138547525812310)) (node (node (lf 15503532199) (lf 1022431474689376278) (lf 15503532199) (lf 15503532199)) (lf 51132458639373) (lf 1720444884832075838) (lf 125351037157406))) (node (node (node (lf 1105927) (lf 9150422825756193669166) (lf 1105927) (lf 1105927)) (node (lf 11216124826914795126800) (lf 792710506405560332) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 130307497435301) (lf 3318163)) (node (node (lf 3288604689) (lf 9298185936127558189114) (lf 3288604689) (lf 3288604689)) (node (lf 16711622825) (lf 846758099980615700) (lf 16711622825) (lf 16711622825)) (lf 16175177901) (lf 138546786844677)) (node (node (lf 6241624085) (lf 1080990362862747750) (lf 6241624085) (lf 6241624085)) (node (lf 5033730115) (lf 1044923081460252704) (lf 5033730115) (lf 5033730115)) (lf 2007269) (lf 1135033558995271782)) (node (node (lf 11342766245) (lf 124805576359972) (lf 11342766245) (lf 11342766245)) (lf 1630351) (lf 3293449) (lf 1080990361923141662))) (node (node (node (lf 1253511) (lf 9150666020136072118318) (lf 1253511) (lf 1253511)) (node (lf 12148170915) (lf 6936642382528994508814) (lf 12148170915) (lf 12148170915)) (lf 9076870068535266394310) (lf 3457387)) (node (node (lf 1220755) (lf 112158642454604) (lf 1220755) (lf 1220755)) (node (lf 1548349) (lf 7010555464011580047382) (lf 1548349) (lf 1548349)) (lf 16175194287) (lf 95666572099630)) (node (node (lf 10625756950164884619280) (lf 1022425976460066828) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 56630687883331) (lf 7969930285327948841008) (lf 56630687883331) (lf 56630687883331)) (lf 13872496543863466164280) (lf 1135001672419213342)) (node (node (lf 11611234443) (lf 124807858061382) (lf 11611234443) (lf 11611234443)) (lf 1080978823225868432) (lf 3522845) (lf 9297942734051098345516))) (node (node (node (lf 9597722763) (lf 1135006070466150452) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447573) (lf 7010555459613533536270) (lf 103916265447573) (lf 103916265447573)) (lf 136904835899561) (lf 3391869)) (node (node (lf 1677910037) (lf 138546787385430) (lf 1677910037) (lf 1677910037)) (node (lf 139100906021037) (lf 7010510433512864399392) (lf 139100906021037) (lf 139100906021037)) (lf 132507057660081) (lf 1035930175722176517)) (node (node (lf 88255274414894044227608580) (lf 124804099964942) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047159881) (lf 7969930293024530235454) (lf 7047159881) (lf 7047159881)) (lf 1024123) (lf 98964502642718)) (node (node (lf 103915728511141) (lf 6936642381429482881036) (lf 103915728511141) (lf 103915728511141)) (lf 66526963769431) (lf 3211569) (lf 8412634126500250615852)))) (node (node (node (node (lf 1335443) (lf 1135001672554086444) (lf 1335443) (lf 1335443)) (node (lf 131403519221927) (lf 720652912367501324) (lf 131403519221927) (lf 131403519221927)) (lf 843875) (lf 3342661)) (node (node (lf 9961376916589078724614) (lf 1035930175722405946) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1107989973884518550) (lf 7969714097152671875092) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 8389533805) (lf 102263641554974)) (node (node (lf 7969822190145161576596) (lf 131949851967584) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564849) (lf 7674701306558673305632) (lf 1564849) (lf 1564849)) (lf 8389599349) (lf 126452897726560)) (node (node (lf 8486285992611741450374) (lf 1022413883174158368) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 130306155323533) (lf 2040049) (lf 138546787303454))) (node (node (node (lf 581639) (lf 918829987938271278) (lf 581639) (lf 581639)) (node (lf 132503030849709) (lf 7010609501709550452748) (lf 132503030849709) (lf 132503030849709)) (lf 9003074083391570215076) (lf 3490145)) (node (node (lf 10805715087) (lf 1035930177333149754) (lf 10805715087) (lf 10805715087)) (node (lf 16711622809) (lf 972858889547218964) (lf 16711622809) (lf 16711622809)) (lf 16980484301) (lf 8455962631)) (node (node (lf 18144022421519) (lf 1117024657439916144) (lf 18144022421519) (lf 18144022421519)) (node (lf 11953832472922519257092) (lf 828752497564123172) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 8523817079) (lf 1135043454599921784)) (node (node (lf 11879653541) (lf 1044959919260631078) (lf 11879653541) (lf 11879653541)) (lf 62128917192781) (lf 3162383) (lf 1117024657037197342))) (node (node (node (lf 1646725) (lf 837768493180338228) (lf 1646725) (lf 1646725)) (node (lf 1466515) (lf 5903633721598635327502) (lf 1466515) (lf 1466515)) (lf 62129454243941) (lf 3441009)) (node (node (lf 1220629) (lf 112158642536524) (lf 1220629) (lf 1220629)) (node (lf 4094124077) (lf 7305757412386998288406) (lf 4094124077) (lf 4094124077)) (lf 1974385) (lf 1080959577141149742)) (node (node (lf 11208532131) (lf 1044959917515800588) (lf 11208532131) (lf 11208532131)) (node (lf 15503777987) (lf 8560136028093227171896) (lf 15503777987) (lf 15503777987)) (lf 16712130793) (lf 95663954444318)) (node (node (lf 6862972516324592599178) (lf 124809066020952) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 16443449493) (lf 3178789) (lf 8412526040109193527340))) (node (node (node (lf 11476787339) (lf 9150620987438333214772) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 8560136005003482988558) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9150634525732254580904) (lf 3506557)) (node (node (lf 2214797333) (lf 1117019159478976598) (lf 2214797333) (lf 2214797333)) (node (lf 139100905971885) (lf 7010555469509138186272) (lf 139100905971885) (lf 139100905971885)) (lf 16174948529) (lf 112156629106695)) (node (node (lf 125906229502117) (lf 1022413882368851988) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012103) (lf 936857580318883910) (lf 15638012103) (lf 15638012103)) (lf 14020088513050675347548) (lf 1026922976333217822)) (node (node (lf 130304812884133) (lf 7969660049559096819724) (lf 130304812884133) (lf 130304812884133)) (lf 16711885001) (lf 3326257) (lf 1026915279752052780))))))
set_option maxRecDepth 524288 in
private def p19084 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f9c2bc82d705e20bbc44387e117e6161433a85ad0be216a40ce8be88b5313240c585a897cf126c24c465d8cee19e432e464b971e196a2d4cbe7033a20aa2d3c54517f20c0c32486890b4e192c2d44649899217ce2bc85928b532fe42a2841f0992062c223844b08be0d4c43d81970c921f842518303099215e42c986830d1616b42d4865b0be62fac5fdc31110552fe612d87730a8a062c5ed82d505ae1514264857905e2221c24f8bf317ef161433a8bf58b5a1a0c2c84bf3881221d25edc4c90af2072c0ea81d90fc220ac119830b17b52fc60ec822a97d7065c0c586490fc2073411984e704320eec04b83b88c93108425e8bc0832f22240cb864917d32f844154649832a19220cbc48d092619240de81b717d6221c0cb84a517d12fb65f18682832f12342498649037a06dc5f5888717da22240cb85770372131424a85930d0616b433a858105ae081417587e097db1474292843b10f52fa65f4887a97d7192424a848d17da19245f58889032f15140cb887e97d722242bc8649098a062c0ca882b039a2fc4431830717b608cc5f54bf184b60bc45f24bef8cde192a5f6c7e105fa2f2a5f3c1cd0466085a32ac65509152f6e2cc8bdb042d2f9624a88148c932f94324819b10fd19263248545111119262208be502be124c24684d50c9221ec5f68481070a14dc21f464997ce221c26a8881093e107c5f2815f098a062c22f8525088e19242d686430cb619d4217849f0aee131424a848d0b02139416b81e3046208143f04bed97ca057c249848d17d314dc21d4be7883e2f940af84c503162fa4223845d17ce21ec22f8beb89aa22025f3c493091a2f9a5f4c64b0b4e1a2426288890b2315e42c84be589ba2f925f3c53108752f9637584d9033d2f8e342867497c30c2c3b94bdf8cc617ca5eec2ef0fc12f6e2f986630d152f662a68bd7856a15d22dac2a900a61824227c6590b69087e022844f043e067a143c033036e057c0c2427d84fa144c143408d805e07ec0464bd584aa0b52587c25305312c1e018825304be039a23dc54f08f52bee5878afb036a2c1a587c1b103662c3a5e9c031022a01b25e8c15f03052f3e29d8280979b2c741b58b24979706e40db8204979312ec25a847c978f26a41b389aa978b05940ef4bc397860d841d5833907452f0e1bc837b07452f060ea8498977f035c0734bbd83620a9a5ddc12505a612625dcc0d7022a039a5dbc621011e2ed60e98bb3898612625d8c04706fe01b25d5c0d704f2039a5d2c621011e130c1024621805e02322f0c6730bc10afe3388620857b0af415f806c8f6f15e41848535175e16620a3c1470f6d2e86342860c973321f420a4b8d85fa163a49bc4af173124ce2bc830709a207442cb8baf058d249e20e852909522e92142c255050910e621084388a6b15e418482df039e0b1a168c2bb0501051e29a8933126e051c168859b1269239e12d851a90fb2e3c31c4815861e0b52168c2d11172176618482e317610b462bc8bab0bb20b4433a85ad0d06165c2688ba085a315e42048b8d102a0b442c185850a3a149c292849b095621f449388e7173f05fc47ec421069e10fa168c57908122e3440a88fd0a4a249c25e82d091fb15e42048b8d0afe205424d84a505a2249a42ac527095a23f22ecc57905e607640ea8855102a13442cb86830b5a19d42ec48fd85ce16022ecc40917190bce12d82d4828f14d449989370af223f4181830b0612215445c825b0a9a076417882b5126a0a640a6840901d20bcc33a85ad0bb2051c04b852d064e08ac249851a91fb24dc2bc8b9f117223f42d6867505e224d420482f385ae160c2c28527095a21f4179881491fb1a0c47e8936973f0b5c5cf8bb112692e8e2bc8bb2972f15e45d185ad0cea2e5c30785a50d0e2ece2ca85970a0612142c04b97858a141c5cb4bb18af210245d185ad0cea160c28185070b2a0b145d7c687175b19e43074ba38af2183434182c50a1616525cfc579173e183c2d2868711f92e6604281ee91fb15e42ca854711f92e5612882c28a6b2e5449a85350a4621f417d8b95126a14d42908927097214742c74535926e2e6445c8ba30a6a2eae181830b10aa2e9e12d873583b20b5229acb9911722e8c5ca89350e6a2e9c43e82550a6a2eac24884bf09820b5447388150246024c0a68407010a0c8450f4bab97462e542c78934974f24dc29f85790b2a1a342d585db0d0616b43348b9911722e8c5ca8935174e1564150830f04b60b54248814d0292163c0748ba98a1e0a625d3c6830b5a190c1fa85330b1e0f8c24d84b909820cf44938815083a2e960b7843097472e54178893497430c5442a4b99972a24d449b853f0af20c242ca86870b4a183c5cc8b9f85ae0b1c16281cf04a2205417f887c973324dc29f85790612165434385a50c1e2e5449a8b99058e0b140e78251102a21f45cec4c1173714d42c74b99972a24d45cc82db10f92e6629a858f09820b7c40a4b9588122e525cbc2c7090e16025cacb950cee169431d814d082e0fdc47e4b958a3e24dc2bc857f0b06126c25284ad124e205416882e311712e4e1c2848085a307545c982d705a20ba443e853902fe0c6e102831b04fd2e4e16b82d504aa0ba443e46558cf219525c8c51f095616025c7c6850d052e3625682eb0b092e2e299858e88f7108c26d819d08b511e623c806b08f5) (ReplayFast.packedGroup 6 0x19ce0e882ca8133071c240400d81320032338c33906c119be2308554801b00342d7426384c62f82336c57717ed19960208c268b5b19942d64667805e2eda331c02f174919860238bc28b4715e42d14659883e3092267c579099d15ee2bd8b948ca3107c3f9421b808a086a320c25b10f516a601585a88c4704545d54449883e1122163c57b058d10b620e842c888b107c2224173805605ca0bac02b02e905c60158170867f00b419f4341805a0d02043c027010d03c601d80f081df00ec07740e18052038204ec0390139028601c80a0813f00e404f4193807a064a0c8c03d032105de015817686b700fc1ad435d807e0d721acc03f06b116562bc8594888f107c22345fb8cb217ea30cc6590c45172e33385ca8b8b199c2e245ef8c3217ba2ebc6190bad176e32085da8bab19042ea448b8cc6122a322c6630cc118de337866c8c0319bc300461f8cde191230bc6170c3d18c630b86308c4f185c313461b8c6e194230ac6370c2917f631b85fc8bd318dc2f445e58c6e1792309c6730c350036338800c8bcf19c430945b98ce2179a029c5b900a516de2db80528b6316c402945af8b5e014a437c4c7083e21ba161c57b05850b2e2bd82ca858b15ec16242c98af60b222bfc5770afd161e2bb85868b0b15dc2c24b918aee2e42217c41d085d10c620e843090d7108c435421f8372087a046c0c701192fa62108be897a306dc5e84bb980622ee25dfc031177d067e022819e86c3011c1b041838066060a049c02f0125023e017808e8677109419d40e78062039a22dc42308b503ce02180f2814b01040524091805e024204ac02f012910ee210843a887b108421e44598846116222bc42308ad06060198180831300cc0c44185806606120c3c033030d0d4601a835090ab15dc42a443f884210fa5f3c04517cd168e18584ce801b168c0064c27814a01fc24c4c25899a111a611c1d9062a08aa60fc041008a08a25f1c423033a2f8a2ccc4a902de07aa267c4cf0a8a1662480c5450a8e240255cca491572049c5914c1d8a5a146a608ca1518072a6433bc135164518362bb860c8b2f165c33b48898aee22225fec525094a16062bb85808bdb198c2f64285806200cc29782848b0715dc2c14b9583a22e525f1c4710a9621aa10bc18b0462085a444c58117c6300a306cc110c1921ee15a830f052d21ae26984588c8f198c32348638072027c18580a08fe7133422245b38cce16cc02947e5878a18ce31980528fc30a1c14d47738c8a19bc33d421b8436067a2e1c6730b851c6e16e87e88dd71f9416e87f28d0b181c2fc46658086011414f450d8cde199428645bf8ce216fa341c62b0b7719cc2dd46798086011414d464d819a01b2321c71b0e3a01b21fec3fd089f014c22786348c6716cc333862c8c5317042f1c6670bc5184608e806c8c1f03ec08483f08b5b0a7c14b80d9021e03ca2d4c1ab02e10c8e20483228b1319bc31944b38c3218421ccc6630c99065e444819710c615e424d85ad0dd612e425984bf0982162443d888110d61f8426481cf0c521a1431c85a910ea1a1c3b983bf082a19e418483f50c1e0b2c1f182c70a0e0cf41cc46298d0616a62d48590873310743218629086207a41cc46eb910e1bac3f084b70b411bae444819710c616b437586750d0a2ff2601c6830c1a164e2bc85930a160b0a5fec60d1112065c43185350ee52fee1718b968b5b21d42d68881096a12cc4358405110d16b643a84df0b4212fc2d64bc1974219d243fc4e50462089a375c57b093615fc2c2852505c221ec25e87e08dd3169c24c45ad880e21aa2cbc6790c750c8e0a68418832f1ba42468bc1110e165c41581d906220c8c17587e1047a12dc113819711010c8e2cb882b06222f0444386eb0dd2126c24681d90af2161433a85ad0d06096c16a8bf310fe06742a78323044d2fce2a284cd0b212f760ce82288dd72f045f988868dd32fec16b8bc1110e165c41581d90af21bac37488750812048c09085a70932131426d887f0a8a2fdc5ee4bfb8b2e20ac0ec82f30b2e2fea5f0c51304c20f8c1a280249783165c41585a583b20c4417882f28b2f15e42688be10b2e19dc2d285791782221c43a840917f92f0617885a5983a16945e08bf310ea221c2038c02983b2f8426885790d0e16a42cc4bc182462f843748677178230744438c1f0a4a21ec25d84bd10d6024c3f0808505d6290a5e0c12102462f845f28bc1183a221a610cab902522c8a5e0c6e90dd6169c5e08bbb0fc20bac5b44be584b62f9260fc579093615fa60ec6e9171612fc25984c110d622043f0809304660214524831f146d306e1e583b88b2f169434385969833113c02946078cce181a305c6370c15305e229847e82cb059424c432386460a5a32bc4c90b21122e32b848a982b12dc5fc4c138b4a19da608c5ad0cea1602607c1d9093130361a783a29817144c1f34c0987ea0f9a603c5790b2d3016032806902b1300e5ff886a8c7f13545e045ab8b5618fa5fec2d705de2ff2600c53307cd2ffe25f8b8a97ef12b45fb4bfd8fc212b42c24bf989aa12625f5c5790a8a13342c9444b883e112a5f4c1bd036e10ea5f3c423084e067a329c5ad0ca6122a5edc1d5102b096c40a486f88be111a2f8cbef0d11169e21284270049065e18785a710fe065c2d4818b17b61dca2d4c54710dd065e17981970846)) (q (ReplayFast.packedGroup 6 0x31da412cc250a06132465842d1973e0fd424f8ce505a220945ea8cd988121612412c4c9104a208c2a38cb199b221f42c842d199ca0fd424f84c9081216142bf82d70a0614942c8868b0d1a19142d58415082e0eec0a6875b05a20f7466f8ce297ab095418182d719622f52672c49f0a4e3386204857e973f10245cf4cdb8246169c66d4cdf87ba14b45e184bb08ba138c1dd83a2973f0fd42648c070d1a16ac66c8b9f093e16142bf84150a4a149c1dd8cdf19c20f7467184bb0745338e1d182eb09861f4a670c2d70a5a0fac1a782d11051337e4118255108233762108cb299b7153428d4cd9877e101420a42d18a5a09541684b9f893e10242c2857f0a06149429384c90be61a342d5852d07ea10541df82e305d620b441988210f9a130c5cf4c778f9e0b844164915897a31da325c64b09c515ae0a389148ac715ac2b1851a99af09ac0b84cd5995a0d82665c0db0a35300e03b80bd0c42023c05284dd17692f3626d8226976306442d74b2581a603820c8c5b90322083c0524b1d88660e6c1a84b1b88a20d8257bc491074d189e00f801b0249174631385d095971204537c0670805269606783d691ff018420146778a1e0f9a311c48d074d179608d840287b7117c47f439f86d616ca14ec25300a50a562a784db033a1162138c39f093107ce14e85170529020e1ed851a809f2b2c590808315fe013c06780c7163e0db4138404f81062bfc027836303e62c6c1b8836506da2c9458e8b1f038e13f45d8802f0bca0eb41d783a909222f242618453045e09322f2c1f316360dc4592808315fe0db458f84fd06c60f5a0f9c08315fe013c01a81f3163e0d9c1ba8b1d164a071c5d841f395962c841ee85e481072b2c5908083142a07cc0278363199507ce1b189a5164a2f341ba8371163e2c6c064839d06720d4429b83ad03e602522dec0dd0a3516a633883ea82ef094c28d40c38a36058c0c240839806020c578804f006608c43118bbf04f60cca041c04d03ca020c58d836506da2c7458f80c316460e5c043807119a9030e0bb81e5018619dc54c8a6f037a2bdc0ae85bd0bc616a4132804f177d29be0188acb1642013c5d88b1d06ca0f7458d427199ae2c6a061c0c302ef2c941b880831635030e601806301062c6c1b68b1f018629bc0f2807106ca2c745658b21009e01340288363134a0f7c5918139072e2c4404385bd177e178c132827102ee146c2148563051f114423f4289851e0a2428d408381062b2c5908cd787ba304266ac3af14dd334e17e8b8a809f013c5908acb86e62c7c1b483ab16391796608839d02eb01e4047404f99aa334c58f836d16360d9c58e867106ea2c942298af702222b2c08b8a9901a604745848067009e01441b18401090610a421a8af104d6057407081750bca172266accd3163e0db458d8367163a19c41ba8b2509b20d8c1af83db08a2015c02e89a508da0d4425a851b074e12640b3807b199d334e66983ab1799024604881f3897a12640f9843a99a7100408b806100ce0d8c27c83d7090633461a7853707d5333e12f8024999b01c40504ccb8ada100a2c9cb8f1742164a664c5190a2a0a6a663c5f3198b2ebc16140538a9a0a5a005cc1900a6173431380f100160d62552caab154a07944fb4cc38ee610b2660c50b0585116e2a7845a997f2c145ad841316b119c61bc8670997b18dc3444cbb82ba05c265cc1f9030532de2568584996b2fb42c24cb38a9a3072658c54d092e3072657c0c5012932b626c8498995705a449b4ca9817a0252653c4d10be5329628f8582994714fc2ca4ca18a8e1652341c683010d327e2558584993b03640794c9b8a7e320a64cc53b0a35325e1788491102914a60b78529085d3256185859497cb0c2c5f24c93855a32461298bce991f0b742bd4be589a2301a39ac2b50a9a1904187825b17ca0b5439a8333092e076c0dc851b033e159c22b4c5585de3152286c5410a19323612e819e9917121c1644c8984a60abc13f4c8783a608aa3fcc4ab0ff132162938c24990715fc5f68594990317f431745878a4e12b42c34c7f80ee009263ec4ad0afd31ee1fb855898e30c446384c378a4e30da63cc17f06360b5263bc17f08751fe625687f88b0f0b9c2c34c758a6e2e7a639c17f087d31c60ec8c4a98df0ba4636c5270b0531ae28f8c2498d331a444182db118531a617482e310c1319e031806702b131960b380248dd3048c09082d30dd1318e032835098c30f9c1f2853706a1317e1a283e298bb01841eb4c5b84aa0a020ffc1ff0931316626e849898af0bac33642638246098a62ac1d505a9314e1ba81b518a318cc1e14c4f894a14942bf45d580f6188209ec67f0baa04f2626cc41082d312e1768bd4989311bc5e14c4786221cd2622cbaf0b29310e1fb8416988318ec31c8c13171e15fc2428590987f2fb42c04c3d984e2f0c1a7838b0806045c1f54c3b8b022f041624c3986a20f8a61bc2e90b0d185e19f861700a530d633283b898670d2c1f14c31854209fa617c07d014919ae609866a985b072423e4c2b8bfa16da5e1c4bb178530a62db85fd047119660da81a70cb1309e1a783e2981b12ec6064243848609040364c25880a2fde255857e97c312ec29b8bc3869e10e25dbc0cd02b116d60d885b49757071c23e4ba58492091c0364b958b6e17f411d487b894a161a3f9c3f70aa9) (ReplayFast.packedGroup 6 0x34e604483dd15160246504813515c9022619c83631326022457080c9073a0d446838537086e0eb4684809081130ce4023803506c6264c1b9837515c62b9c1ee8d07086a070c58d828f0106058c0c18089004934de571837715cd34d626a8d33896a1262698c12100491936086864c8cbb197427346d584a61b5247fc3e507c614ec5df422d80ca23fa112c22d092a0892697c46f0529325e25c8c969a4b15346924d2d86260a62695c25b061e3492140c49d050121f632b887d083500861568b0e803b007401081249a530314693c0790c41349615a82989a47147c47e4d2189a6115a68fc4b10875186e30d846a8ec312ec3b040f18b9a03c2486c90d0ad53476089815899970e7404746198ad21584665456587aa0d42106c26b0c31080e101849104190a3e1bf801f086a061412c853b179e146c2b2828e8ba303c42e8835c9a370dfc1b04d198716100a68bc0c5011d027e054809e9a2b332c0794d1380ee02f40474d1181aa03ca57ecafd025e28ba35ec6c10d7a01b21cfc03f073d003e007801500d9343e2a583609a1b072423f4d0b84ee2ee2684c07b0931341e21a835098ef06dc63b4b9d82223272341c0bd0c410db61b680af072601c434183c285ff0bfc5ce4d0583ca021a681c02306be067a680c11101e516de2db8cff8c160a9a2f4c5e9032518660d682a686b307240e0843a8007186460c800306b133f603e85a692e702ac4b9435b89c226aa15fc2bf06b533ee07b80d301dd23a622f88e8997709b465d4cf9817a01dc0524b8d898214445c648fb80762e521edc4210846240c1ed88fa938f02c405c8958937f09e466e49b99372271c0d289be937306cc0d489b899ef0df46754cf589c22712168c49d05a133ce5df8057196131e60858c78813b16fc04e4cdd8842109c66e490d88c2118c4864cf18856269a4cac03f00762652677ccef082610444ef4cef93b6103c4ec4ced8842109c0e181848c37186c2db4ceb884610941b04ce987020d4233cc5150a3219e2658c0311961339e1c080c9073a0f5a672c687175a0b12671cbb907cd25164a2895d024e262a4a2c12b025e2512670cce1135e25740938c55131533866708949025631544a24ce1825e04d462a897c985730ac11a4cdf850e089a66ec1c10309336e4d0899b04d625f266cc9e1025604bc4c6895f1963035c03c85a699331084211806900ce11f264bc5310b1d2456264853f0be514e629c8914982f0dfc60b444f889e0fea5dec5b70c162ef263cc0d501cd305e0de8c1698ef057c0c04c75818e1882639c25b04c7153c14c426184c2076c16a4255887e070c21c4011802209542898263068a0fac62ac117177d15ce2908572989303141d34c3389fe0cca27bc0bf185d13be27b84ef09312fd6296882a8cd32fd43344c31838206225cfc255193123f661f859090a718841d348438afe2106335855490571534473482988ba138a413c4650aa91f561788c9717151f4625f858e8f970bc440a47618a6e23f236dc1d505de205236cc53902fe1b5617c827e8da7067c14b45f78b7617da367c38506a1192e23785748ac7132425083bf09c50c6e0e782c285a3132429f84650c9617ca13ec205041609240474179898631d2074c0e9093e09f45fe852505ae0bac17482e30afe102c41882d1104e14ec12a812302421b5436b87d1109a20fc15d85a7098609fc60e81790a960094330834506750b46292849f099211943e5853f04aa14ec2c8868b0d12191c31b842f0aae05a4618427d84fa03a416882e310610b4613e80e9093e16142c0840b0a3a147c2938827107e0b444198b9706121d82168c421069e2f8425d8c27087e0fac1398563109909f6074849f04fa0b5c2c0852705da209a13ec0e9093e09f420582d10b02147428f8527104e095418d842104aa1b3c65988428d9f0d3c25d8c7302460ea41d180c90c410c6e36d86d910a6048466d42d188160bac174882705a22f6c3e942d185a212ec29c834f18e61f42168c53904aa1f3c1688c5503aa12f418d427d81d2127c2c282eb17b61f42074c49f01d2102414285850afe0b5c175851d0a3e149413e87d5106e214c12a81d5097a31e22b9c465085909f628f8527105503a60748c250a06127c202858505ae149c292851d077e132414282eb0ae61b3c369882110661f3415d817f097a09f421f827f01ca038c1a4834d04ae00945d281d7040915ce17582d70ae61f2e5ed87ca8ae70bac12a85730fa6315418187610be60c8e34685ab064515ce12a8cdc82fb12ec1d183a90872032423b847500d903a60be80e9093e14b42b98409050a15fc2928c2710652096106820902f2075c0124573905a0a1620482e30b0905f6074849f0a5a05f4204857f0a4a149c4148c2710450a0622f842c82fb127c66c80e9093e0b5c20482eb0afe149414282550a5a0aec140827f01ca0b4441282d105a615cc261817f02fa1b6c619806d174a022c104482598aa15ce61387d28abf157c28d42d1908205fc3e740e9973e0fd424f84c905a220940748bd50ae633625e1c54d055e2c3a2b9c5250a4e0b8c2968303104220cc624834f178612ec21f857308ee05ec0cf829c97ab127c67040e9860620b441e85470b220ad4344858901d2208c5e5c52705ba1602074c54d04a60a7458780e907e2141460e8581091e125c5f382d71796))) (q (q (ReplayFast.packedGroup 6 0x14fc45487810df21bdc2558c6b190619ec2c48637113e0fdc20b84150aaa15640a7815102820ef40da83f307e216bc1ec82be9abf151c32b4d5d8a9a15d26adcc410a3e167c45d4cd38982334a21dc537087507ee0fd80c69ab30e0c01a8041018207126abc113177d28465088135152935561e583a29aa7194c3b98c4e994f0cf406f83ea826712a465340f1824e04ca00cc1b501e1004600c8010922b12c448a4add86262b72225c54508950e9625a83a48a5312a42944bb1807a2ec26a8c4c11715353e2368be09a9b007c0ef481f85b2207a5cdc4bf05f62e6a6a5c4c709c535263dd84630f810ce619c8350991f13541dc45f78bee08d248ac4d3191d0b4648a86890c6e0b4420688269a8314ec1f183e7069635026a3c4b507a60d2c280838b07c935162b98827067a0fd41f148278a42209a6a1c38307d51f5e0e787d69a8303940364c8789ba321a11fc1d309ae08fc1134ab5953204c455a44af85ca073411984ae95970ebc56547e98fd2215442f4d3f893e15fa69ec0610499046608c81589a7314fc32b4d3780660a6a68bc0791a2d348e184831a998f0c1c26881d1198d344669d812499cb0c2467285f29a0f00cc0f94d0584a60ab414b4cff892a082221cc4b10871339e11e8206994f1184294444b899a112a5dec307194d242e232890a95c706c45de443585ba10d256ec1d3047a2b8a21fc181087e2b7266bc3051591333e0dc824c84530a1c1144ad784ba333a53bcaff15ae04fc53b4cd589aa0f2c2804c35879630d46444ccd836e067a665c4210a62239a2bdc4d7176910d621a857a981f135c607408780e202a4043463f89ae18fa65dc1230242169a65cc2cf0931323e2368500991312d41e583a698cb2a04574813f16450e961e583a496af10445ab4c3d896a0e9a286c46d0529107e20f850c986b09641dc40939a12024a297c54d0a5e0abc2ba44578a96115a613c5130a2e15d25d9c4c7176521be0c5886e82bf057c0cf4c11898e118c2a0844697d316f40924bd18a5e322230ac19d052d0a2e145822a8b9f18542e744af810a12bc0f64a43956e290c0938b16826704cc09a8b16979b327414c4bb388c6139213ec92f08c224d2105c27d00f2082a58ec4cb09c91166237854b08b12ae618a8ba693f32ae4608812b025e27e230dc3750c3506ee0dd819e963703246934ae789ba089a572c495092e30d2571c19d17992b7e03c83a695bb120421d443f84aa01ac1c2843e95ab2fa40cf443f830210ea12ac43f04aa0602569c0790125085e2698501042e21aa568c6470c8a10bc0f184e490ff06742a78295052e117415085568ca71294292842e894f129c20e816f039a0b9432985eb126d136e26d8295033a117443f43e18cea12241f0463f83a612dc24c45ef896e18fa2ccc2e7039a08cc42a85990bde1a02565cc3f0be52b265e58bc1191d282612882db05890c6e12882d9063505f6295817c800700ec001400b86d2002a4c9c1ad19fd03c608480f082cb0ddc0b247f98a7e348a36cc38b15951b5629b8c3c80f70e2c03d464d80861932341c2ad0da919660598d048347068c65d4651835a335a0b3c1c302cd19061c48b1c8c53042c6884623870a341a2b9c49d0ae50a76157829c8c2306fc65c44858a8a1962241c49f0ff1114629b8c26889b1514328421b8372086a21ec54d0c8102760568239013a17d21b7c0bd06dd096603b8682806700cc5e8425784b2095a21ac4b30d02160a1f0cba105850ebe2428487198d0eb612982ad0db107160e28610812b032404a43a18a6e10f21b7c07709ba0292078c5530551002e01f83ef0007002c001800101e1081626e83b882cf10d40c24165836a04242d9415b896e1402063c0c71a4d02460608c2e80a3014456e836f15c6056c08b811b01222a2a0adc15b00a22b741b78ae306c6100a0adc05115ba0dc4573836f0ada2b8a048cae502562b22044c48d092a0812028c05115be0da457183dd15162b941b58ae706ce2b8427c805115be0d9c5708ce7075d01ee27c856d0905014603d8339008e00d41b18993074228240488a8b01ae0f74571837715ce0eb458e83e100a234ec012405186720d8c1a884290a6e01ec571837715ce2c741d6808915a2264c028851b02ce1262028c15b075a264c028816515a50f861b1833900f6264c1ee8ae306ee2b9c58e83ad01ae011c01a8499010200940b3834f07c2146c2288d0f079611e21d7c135141105ce06781c709fa093204cc0cd07ad0146026805106c611446878099075e2b5453281e5042605cc3148ccc81230e84048409989fa02621d0c07b00f20a3e0648cca80f7022419c8047006a0d8c4c98ae106e60dd45718ae7163601ec1a88083086603741478a0900f200940b3827d01250a3e570837315c634dc572407b86720d8c570837315c60dd45738b1b006a264c14783a10106097c0238cd500f6319212bc25700490a3e5728a0915c20dcc69c408986720d8c4c98089051e2b841b9837515c62b9c683843503862c6c04181630c462bdc5d98182851f11345728363067234fc0448a09132634f41a783cb051e2b9c1bb8d3995c634de1ee813515150a3e0e1828f08f9113619c83631a0e34e469b428f8672011c01a81c3089a12640b08025030a038c1474d3d86c60ce469e8d3f873610dc1a84d3d93260eb469dc0810931) (ReplayFast.packedGroup 6 0x2f403641f799ea27820dfc421084e07dc0df818286b726c41ad899e90af26dc21589d290ab0e0c1f3484d81b233f240bc0bf04552016134826b16891efe1c483a48d1f12d41d183a907aa349a337c4d71845192657a8b0503ca287a2b9c51f0ae5176e26a80470082306a238c5410cdd115e238845686770ba41d042c7861232545d78672827b032c3df814d058e23043df893f027a0c2c42b8ab902930bc42d0413d86760b1c46085db027a23ac0a4885718e20764440868f127a0ba4324468f85e21f4428982d48bb704f447582c7118220140654149927e1efc16388c1027a23ac06589030a8e3254343868d1826176c0a4868f100b1024565893c8d1f0b1c46086db12060cec09e88eb1646301469485e516f60fbc5ba83ab15ee0dfc625868f12790cee163830f118104f616388c1061e20143df833b102e02140658407058e23040a6893f0616215c63881d9157222043e582d7027a24f2402c33b071a2b4c19d8817010a032c2038a48890313042c7433b89020b1e19d893d058e1a1c5d6884d05fa205c402893e909b1a1c5d6893f1716130440b88058a6a1efa19dc2c70d0e304c17180cb06762ff4202892d0daa23aa163c93f058e0c243df468f98de2202087c10f1939192649f82c717da0cea2f5c2e1039e0c1c2d2c4d10b49164e6458c3689670c245fd44818db6230219dc5850676160a1bfc4bf074d0cee29388810a4a24b425684ab102e05e447542c78b2a151c48140cb9246120419d8921019622b4491837f09661f4416b88550d0e2eb416382c5039e094440282ff10e912ce49180cb115a14ec43a825105b60b14259868f10a90dfe1bf891b067622f21bfc8db06fe201419d8cd312410dfe49184c90676248406588ad039e0b7c2c985eb126e05a432488750a760bec129837e8c93032c4568923063612cc34788bb0c910dee1bd83608f53151c2f947618a0e1602306c60d05911c8e0e88892874b108c210847e86ff0ab413f433b867612ac46d84a5121e12b4402817910ea10841d2891b06fe15ec426437f819622b416e82510676129448784ab11b60e9448d8923198e15146a789168677032c45682e31246032c456833b12460dfc266891709a221341d2891b0a1a243c2928c0686ff248c06588ad0b4a07440e7884d100a0dfc33a8b8f17d62b7448b437f819622b40e7880517960dfc43a45a5911216942838cc48b4b17cc28188888903032c19d88ac874b15f426f85a086ff032c45682e306fd0e8624f858086ff2ff42c2890f081605e446d433b86121ea2179c3490a6e060412a83a1096212041bf833a81970c3c065834710ea0bcc17889210a4e1b6c40284ad05ca3022179c6db100a032c1a3887505ca16941798b4302de1d84487434784b614ec15682ed04fd032e065814b0db60d1c1568c4b05da076c1798333037e310a1a3c0cb0296169436d834717720ac40c486d515a627e21a3c6db18ee032c0a581210b4a07cc63c80f300c2349c4fc40cb987e28fc36d880511ea2e6c50a8d2918ce048409185a50e4a1c8c1308ab9004a310c43a8181168605bc0f2890f16a60d1c06583a50499310e12d853b055a1b540c1827e947f1b6c40288f51736285469485a5187e28fa09ec13d0b0d23d636d880511b6021417982d705e20bb44908875081623d2179c6db100a236c0428ad30b4a0bcc51f849105d62e2c4904a158b4a1b6c4028a150b4a1b6c4028c3f16222e6e17582e512422e6c43a4c3f85e2248417688750a4e1b6c40284ad05ae302649185a5180d285646d8ad3010a285247ac13d11e9301e61f885495970bc45ff4855917616522d2c5a510ea31c442687a90616248a2d2c7a912460c2c42681d90b4a248436d8805095a0c0c392872309ba048c09085a709322b2c48d84c910aa19f433a8645171e136c5f9891695970c0c1328805048a34cc258822711b62b4c4878287081602140b78a2a8b4b248c2d2884d06161ea247ac40b095630da45fc079004922f62ce89209177151c47a43e182de24da1d7c3af15960f842c048b985c630ea3f9c5430fe522ce0a68c4291530c1c3b341ef83de02cc0f545fb8c1217ec11a48278a7e34e465e8826913f2fb46034893860a0b1a414cc070b2a1224660478188be1ee237cc4c9180d1bde22f8d4a8cc3135c699444b807e00f42254639817216da2d7c4d7048a14022b9c541093e118c42143f186ea16da1eccd39077e2e621dec5470b210afe1be8360829f1e04454814d07b222f4204814f11720afc1de8892857f22a41ec88bd029e22e42048781029a0afc343868d182616ac627841711660fd4228414f91520f6445e84090f0205340a78893096a32241e584d5113e198403c88bf0a8e0ee40928d5b1806035c20b85111811053e45f88a907b222f42048781029a053c45d852d07e2105c20c83f507760f9c1f184d50ce20ee420dc0d707e701f409243f191520f6445e84090c76304c5fb85031ab5053e45483d9117a102428f853f1882053a1ecc59d07e20eec1ec889317fe22e429987811152053415f889f0d161a3445f86450b56132420d83f507ee0f9c22888bb1a1622cc2a68575093a20a21f8c3d9112612fc45c83a3067a0d3c45982bf0d16191c2b9859b11750f6645c87811152053420383bd877e106431c8b8f057f227c6af88be82a30ec424c414f8a3e)) (q (ReplayFast.packedGroup 6 0x286001812b0252274204fc4970842123c21389b304ea3372037c0030a2215bc1f3806f038204bc09689d11a160284001806f02aa053428883e7004e04bc4ef89e11396207c4bb803900e205942e0809e80df14441f3800300de009c058812f025a277c4e88107103e342c4bb89cb007202844f083770aa606d41fe40a1800604bc2888679037e0e041f3881f12ee01c409689d11a16272c0588421084a0d441c684fd0392274c4e289bd11b626dc10981e50bee1962037c5110cf206fc1c083e7084a15bc0018035084e256c4ae81070262254c40f80d71a16250c4a880ab074a13f40e489d306c6253c4a688db00b2019c1098025177e01bc13283fb0aa20aac30185bf01410fee2108423147d0e964a8895b0a2a14444af85750aa6032a1b1c42108460d8c1d241c9808a0e0421084230f7e06f40e48363918211f20dfc56f000606fc4ef812f12b506fe001844f017219e42108425091e15bc1d3835106f20e141b1806910aa33bc08386c707f618d443a8947025e04c44ab8953007e2efc13d81be928f25744eb8027025a00fc4e88c191a1606d44e54875800619e42108425091e0e9c1a8838500b600d466c46c7800619e42108425091e15bc1d3835106f201a4363884d93ae04bc4ab46c787de32744a3812f1331113e33c8421084a123c2b783a706a20de41c2836310aa000c67789d912b227744ea8107004e02c401f884d0d8e113a426c1b5035e27244df89b48d8f0fbc31489968adf14442b783e68b67276c09589868adf19e445d85658926207c0858cb083930e142108423185a15940e441bf837e257c4ad895d1296041c20781af089d0d6e05b80b1129d07064ad840f12b906fe01580271295033605c8972811b0e540f387fc8007000c33c89a70842109403280cc8007000c33c851112ca06fc40f8221038202341f342218ade07220e0c6790006259440f81bf070a14440e083a50ada0f9a0e0c9a112fa04042128421070a0d440208035091e109c0e1899b19b60e9c03b802501a203844c985c8837f273440f89b113560dd44be81c1129202d411081bf0202040c4d08d59135906fe0df899b12d626740ae89b1035e00ac4b5899d018201f45d84221935607044a480b512fa26c41ba81bf133606bc0158041006a124c24b848f133e0d6c2808917040e1b1c426898f01ee2e520e0c97d008200d40e080f7109a263a0e0c041006a26ac0e080bb133e33e4110884d04fb25ac28a8519053d070668989b1037e266c0d7802b13560dd40e085b30c5a16c42e18041084a109c01a8077004a03444be84930842123c211838d135e025c0708cdb04b215c46ac8b8d10ea0d6c280827d08120f1a0e0c03f13520de467541bf891e27344d781bf12fa21541d3813704b207f44d141bf935e07044d089b1139a145421084270a220f744d685750aa621d430881bf129204e44d148758926123c1ad8501027907064e681c1137e025c08ec041006a10842478425070604741a88875074d273604689cc93a709ec676408d87ba02344be40cd86a2123c0668c48939b144440f83e6934f269c0ac44fd8842108c27e8baa90ab1084212851110aa0d424d3c03508421094034806700ae018408d83511a8214441a583e70226003c07348bb884210941c088ba8b8b043464e439d8086036445f408d884210941c08351135e0e742e24003800619e421084250a2202341c0835107ce0e741ed898392fa26bc2e2c13512910f6e066836982360562046c0030cf2023421084250a220da41a883e7091e046c5a283a686d3144442a408d800600e433c8421091e108c212897d135602bc1b4838319ee2e741a889af178e263c1c683a715be04dc07b80d3134602344cf83db0c5a0f0c26f835b0b4f15b423c43db8052108421385c50b6603840d081ab04ca06144cd43698006025e28883e68007025c33c803509261084247842501ae000c1b485a715be0d441bc83b886d3025c249810b808e0ee2001c421084a0e041a8839d07ba0f341e583ab1a3a145428889ad129226bc4d480a90272268c68589a10006042c64c898f136215d41f7855307b5000e68589a102120da45df8c9d04f6263c4cd83ef035a000a4aac04118fd24b627f89a48cf324b44c18b4313a6269c4968983026204bc4e689551a1619e46584b45818a05625a1c92d1306124c28883e3103e33dc1dc4acb842a0272524c117070e100a490c2f91241035606a8d00947f13e423c49a7934e044c5db481f8082207a1bdc423084a0dea40bc493092e2f9c51f8313102d28fe28a851902b204346964a1583fa061a45fc427084a00bc45f496b837208745f3493f8c0e0836080820c927b0884617492d81be248e28883ea919301dc046488b815602dc4b547bf837a1efa40fc031084e109403e80d700491bae37588c9103e222a490ccb11237015469348899352267422189b090cf22244d841c78716071c1d246eb8dd60b9c17088668393108421181c9070a11fa48bc949133e07944cd4275830609d4104490f837a067a481c38b074923d60328063074923ae4e289b703ca257246dc1ad036226ca337c2450cdd230628a851109f215d245ecbe7199122ee1ce8350915b275c20889d48acb00d421084250702159415e48938a2a146421184270532086c664488999e2266a223c549088d220628883e290eb) (q (ReplayFast.packedGroup 6 0x42c35083a3067a191c0c782810d51063e02380410772135435984d90d5a357c34586871826131410286970c8a042c60686a0831b127c60686a908be1494216410b877e128427384e304661174231845f0d261ad4354859b0a721aec642869881db0bc45c5409b8dc21ccc39d873f06160b4201bc041008e16cc1d38055002614cc2d3858e801b042c02080470b66003438683a309aa136439680370e86102404d80eb808a0054009843d024900de0238041021616cc006870d0746136426a80370b36026e38c87390e7a1cb402b805900b61d045c9840308c60fdc5c44037806e042c02080470b66003438683a309b21ce426a873d0e5a015c02a805900b61034208859b0e822e4c201846302b22cd201bc10b0082011c2d9800d0e1a0e8c26a84d90b361c6439c873d0e5a015c02c805b0e822e4c201846307ee2e12006c10b09b21ce426a873d09ba1b8c34886c10e5a0efc38c8407008e011401b804100862bbc5a78b7f150603ac076818f031a0d541ab809b0019042e020810a8b6712341dc45a785fa18822d2c73b189e1cc22c2c05700aa056220cc04100862bbc541813f083115be50f8b2f0a230e4c59444fd965e29340968b6e89cb139417f86f50f6e1b0a272c2f5192d130608381050ab1115e01881db1a61113e1298cb2850714ec1414443980a100a1a0c33506ca0d02147c28f07c90ade15b805287fb03bc2e7830c87bf07cc646829887bb14b41f343a5870e24b21bdc029004e27ba1b1c0311976146a1aec40b080e24920f5c4a3039a08cc0f5435b85b2073c128867517420b2219dc0fd01f62d8a19cc1d9044d05862608203041205840c2432b8bda19f42c242ab8a4e0cea145c49f19ad09f60a18145158909d60e6816f05ca24da134c26d04d628e211bc251198d07de18381f68443151c47e421b89a6115a0fbc1d10b49072632b8bed1a7d07165d08b8f061220a20d1c4c909c900c60d1803080bf132424f88fc80bb05bc6a9403584b606742a785ac80630174018803500be100c1f241a3806a00c40d141c187ee150c2ac41a38a5a0faa0c8c51307d5033624f85848183143c1f540bd8a260fa2050c1051561025e29d817680ef0304667404d86f20ce2025c4e106ea30a2024c3df0a3500be0178157014e0da2017c04900de000c19e84210846109c02589ab009a22fc0178045008e2594056899f0c2202f443388890e5d013600180d70199012e03780a7015e02ec4b2899f127a09f2017c02f084e10944aa40498142064402480b300de267c0538d1d012d012644980a1015201bc024896b06562592024c89300ee02f40c8837b00de0124026804b0006068c19589ad133a22244d4833507de0d742e88625001217a20d1c89300de0cac4c74077814202cc05a806f135601dc4e141918142064405a806f135602cc19889c28323029c1b480a1015201bc1d9896482bb000c19e848f0751055e001833d11010286050811d8006033619e8922814301bc4a4881f128602b44a780778656224a037c0b1015601bc4e383b3128501be05080b900de0334464804112d6273c4dd8077084e108430889b51962261c0d181e1018d01de05c806f084e02842108611136a03344b589bb02ba01dc2ef804b014e0642037c4270142108430880ab0006108c05e806f12f2259c215837b023a055c10d839d12de25d44b8842112c60fbc0a0879682af02ac037811d06f625c400180a1017a25e421384210c22259c215896908860cb44ba89790a2a108421185110aea25b42a98928823b02ac037837b12e2000c05080bd12f2109c210861112ce10ac01780a708460e1c0e0815712d2110c397811c83830e1c00180ab00de0dec4b88335014202f44bc8427084218444b3842b005e01340538043022201b40dc89690886070430e83408383057402585e882af011408ec1c5112502f61c484fc81430d6c445806f8082000c19e851119620faa001c67900060284037835b11760722037c0030cf201bc1ee80bd1289027e0d081b3036a06bc04f89c0817b0e7433c88bb02ae000c05e80ff0052028403781c10b8e04744ed89c5133200ec67b88ad06ce30640d981b113c208844e5411d8cf222ec0e085c90c16171c0ab8003017a03fc050806f0822270c4cb803b19ee22b408e89c9036207dc153411d800602f407f80290cf208844ee811d037d07de1328421084e09a413589cf142a26d20e0c0bd000604ac0ab8003017a03fc01480a100de276c4e289990076034c070814d19ee09944568367038230642e68cfa8383108421381a1035606144db4157800619e403783dd0382055c11b81570392123c33c806f07ba21541d38003017a03fc01480a1071a16cc095839d06ea27140fb899903660f1c01d8632823b028403786790926125c2118427034226e408e828b033d08de05e8003025627820abc67900de0e0c21084230ada11fc03381568393028400180b9016e270a0abc67900de0e0c20140bd8cf2108c33880030cf201bc1ee848f10aa26140e483a7073a25ec07c8079071a02844bf80b7130e0d9c4c5841104ea0f1c31885dd0c5e17f40ab813f12c202f40528259041e078411b4275814219e403783dd12fe108421184df09c2169c4c641c9800619e403783dd038322ec4a241bf86d63062050c67900de0f74001894503f602844c581311301) (ReplayFast.packedGroup 6 0x6b40da8b3c8c332cfc0d78b648c1700ec305461194f20504531460b8072297a050c103014102e630880ca8163040407f80f7158d02be05780b1017228ca057ca0f016a2c02054c60b14d602a450740ab8156186405a80af13c9186650d80a914e102ae05880b9015627a230bc10501f22a22308c463121517ae2f58b5716b517ae209840f16b1177e2f585df14a5182e05880ab13cd180e5fe85251985169607d85a486cf0d9c5c04379808e0de403645fd8bfa10442098b888bfb2e1c2078b848bef02b405989e48bd704fc0a18a8c837f00fc0df45e98c3203ca2efc14114b109ce25a8d54835300b430b41a78a7609cc28d41a5834e06a40d981a5169906a60d38b4903522d420d3c1a7036a06c45a541dd861e07722eec06307bd174621883a68b9f0e041eb42c385c2073c2568761058505de29d84230a9e05da2e6c1d30b93108425e8498873f12b42f5410987022692083c1b5005204041cf41038206041c0848a948b8f124c1dc422b80fa020411545c180ce34f22d3ca09175e1ea21cbcb27072e286a2d2c101020a2a1a28ec06901ce14722d1c043008a07ca120cbaf0df106f602281bd00d9058e0b18186831331dc0c48241044d15560d58b94888b2c24578826b1531107e3a4830b0f990fb6410830b0ed50f6616d8236868f0f642cd8813068e1fac1f6875087b31d4440983470fd60f641f6c4b310210f66407880310260fb43ef853b05f611143ff83f707b10fb6409853f068e1fac16d82510b3a20342648ce50ea10d1e20f880f0b360d1c33a8b8f07d90d1e408841f101e10f401983470fbe31bc204880287db0fb4409441f883e1f54408441f883e204a04dc3070135111620384448a6300cc141444597fe1fda20fc751083e200a1f6c3ed0ea1107e1f6868d0b5610240a6841707ee1ffa1f6cbe517e61f4c01a880a87b31f442ce87f7101a0f6440143598a862fbc31b841f088a0fb42aa41dd85e209842cd85310b3a12e43e586db1572077412a83491996153c56a843f00b20d6401280d903e508be03e822e8b1f01a462e44a189420efc6a5457d87ee1fcc23184c08a3b350c1f344e78a9e19c2272c3510a6e0f9a01bc2dd006d130605c85590aaa130462943638a8a14f429f87b904b61ab4296836289c7094c0c7404b8366012a267c8610fda14a445a417b82f62b520afc1b702bd0e261c483d6865712ac175840b065624da262c2331639117e24f8cb51abd10c603c812487df009c0158a2514520fbc50342f7894a0bdc3b9802b005a149421840318062350222bc03115ad110e01886e8886b00c432642578062095a217c031104905f6018817c848700c4121442d80622e92012c031004901b6018806c857b00c415e4419861e04921abc1e71729075e0f381e3144d075610481d703aa049217bc52510f50bd644f83a081df03ec07742d18236110a140c4d5186908760408456821b04340ac4077843a01da01ac315006909fe29d8c5a83f314ec341418f8a7609fa0c6cd3b1775042e2488ae48137149c21a400b81fa002a044c1f9018d01264738be8806f304c5d682511796121c161400d8082011c2d9800d0772081424984d509b2042c01b87210dbe15ac18584cf0d0e2eb460980490e762e2c16b872305e21bea024c4090092147c293813d089e1b9a024c57d0b4a30946068704806f0034023804102160ee426c8493098a081402b805500b2016c04d80370dae1c7c2d1868b0d0e191c3228c1300921cac24f8d3f0b020b5c0c6864308be10bc0d18ad102d208c404486c2831b102c606870080931c442d1868b0c8e151c024871d09ca325c37282d7046e0bc437a404980ae016c140833d0a660f8c1f584030ac22c1c02440378136003402380410b6606345f9868b0d0e191c6098bd5031e0e8c19e8281006e3034399418f8082011c2d9800d0216026c0c68bf30d0e304c5ea868d0b560054009812501da1064385418d801a026c02380410772136438a8d5f0d0e304c0c68bd50e6d0636006804700820ee426c87151abe1a2c32282050dba13140c680370e0506361df84a109ce08cc66986c481370034023804102160ee426c851d0a06026c38f86570d1a16ac0c78737031a1064381418f8a4a0b443978c0d0e05026e00680470082042c1dc8493040a16cc04d86d70b461a2c2f6818f0e56147c2938725089e1b920c7c5070a06147402a80130b1e0b5c663818f0dea1c0417b8852831f141c281851d0b1e0b5c66386f505ea0bdc37284af0d85026e281800d0216195c34685ab0136063c20c86fc831f14740c687170a4a3034389409b8a06011c020800d0cae1a342d5810b077213142d9805700aa026c0ac818f06ae10661df840708310d5e28385030a3a1c2c2c782d719ca0bc4379418f808e010c0a68409031d0b461df84050831026e28180470082003432b868d0b56147408583b909aa124c102818d00ae015400a801302b20494281851d008e010c0a6818f08123034415809a831f2cac56783ef082d063602380410b660e9c3e882fd1235042e02380410772136426a84c5040a16cc02a80130d4a1a8c34b86b30d5a151c6af868b0d0e191c3228c1302161a841d183a7067a063435d818f0a3a141c3e882d7198e1a7c17b8620831f010402385b307721314102869709aa1acc26c86ad1abe1a2c32286871826))))) (q (q (q (ReplayFast.packedGroup 6 0xb1e12882c681c30ab40704405850230ca1f6cd4d09310e4625685928573142c5bb841116410a0615982b100d902ce38880b3096a114415c83a715be167c63a8c03086234d414085d7003e305c2e981de85970bac3ec42b9879602ce38884d50166091427a82ca845712c429b8d1101ae0f9a059c711057202cc26a8ad3062608ac1b6c12501ae03c2059c4d5016612c4165cd3b083e1262059c01d09aa167c569859d09be13fc1f183e511fe14ec06b8061022a3444617833306060b2c1b6839101661baa1b6c4050dd10b2e16583910ade05341b68a7285971ba438a871307da0b2c2a98131011913fe1a8804d00ca17da15cc4ff0571107e0ef801f1a210ae638882b909ae0f3c00e8c6101ae13cc68842b98a0e14ec1f183e70702039426a83d10572107a283c4d5079e007420f8bb918c1107e19984f30d8a1c1469d8d4c87db19a42834197832e16541f682e7083d165616e82e106121d1a285cb7b16f2104c59141978a1616543c340b389361c6405981968e33147c64d4595861620e2285c30911510b2e2838689059618dc45b88a5118e14842a38c7a8a0f1654651854712110b2e34486870c6e2eb416586730a0e142c4388c7b032d19a634486870c6e2eb43344405880a1c6442e82e70fcd1c6616e82e10fb519a633485070596219429188c68cd319a433988a50fe6231a339c251059519a643887f3110d0b2e33987d70595155e29f86690aad1c561ae88f08e27101c4774711849612dc60a84d5003a18fc68880d901ae0f941f385370e1632241e585d71a8e022c0858d1b08e601b4159811e8e171b3c6748500869314dc1a483e28e0b13540c647038dd20e42157c253055e2f442a68d368dfb035c37dc04d003a0494674807d0b651bd620388d48d1f1a3c69a834504391b7629683e287ab12ac3fc433b8dba0cec567439196e22c5c2098b6e86db2ca45978a1f07220db4321886c87a70f541e9806c811b2cb450e808d16051ba6374840f08222db2297cc270a9a14bc3f0451181ae3442055cb2f06e602ac1dc835f0ce214441e146f395a6293a374cb15081a2c4a362c4eb0d890ae615c806c8d331a64567464d8c9a29ca373ca2d1552049c57c469f91be0214404465d8d3e0c2432e426f924e329c13746c589e6126235fc92510f21b14404431b895a1afa161c5950d0e2eb460986e7063600dc16187dc863721dc18d88068dcf1fa445746e5915e131445346e3924a131448946df8f561dbc3be874f0d8b147c25682510d7f073c30641ad835a050409f8a80835b2ba40a18a66834b06b463b81a48d5706540f9469f8f060c1c3b24681881231ba2ebc4b519a9174e18982248b2712941a3413b84a204ec2e985d717421a042c9465d861620d230ec8c50f860c1442d40cd893e197406644c78992131c3de42879a921f120d7c1af036a06941438b3888971afc22586aa83cb286c0f28b008c0721f449545df88ae0a6217ac12b0bbd01fe03f81f281ff132417a40a181fe0282262c4a50c05088e25184c480ff01fc11140f781ee2c92162c1b10c3902ee0e98ce6809702ec025427d94ee09f4530814114d50906184824105891a5e01f869e8cf3281409a8a868c6b279409a8a548adf1f243b386c50f0d11ae1ba846a8447088c5e2448d8cf21a5a0ffc1ff0c690e461c8856e872f1234248822687230e441cb46dd820a03e456d46b583c6079c506464385ce0b6444c44fd89fa190c35a4267956e2acc1338aa68a23144450f469793f604bc55d46838d061a5c54e46838d06049c0958a4c8daf127425183468d8f1ddc3a387750ed60e7c3ad46c592661ace17182df0ead196658382988c6b23a447140b385ce02ca1cac8af05b621da1c3c659166e18d455140b7870e1aca054c0b701510e461ca8391142d1b0e13c8c308d8301341dc45f7985e0ee215dc7750e8e0b843b540b7816e17da0c7c2bb031d1ad650d81391625100e02d805708051ace2c784028d530e1c1eb46a599da081a351cacf028a29ca0b8c6a30d4a04c40b846a5941e04e458246a395fa2d520f2c1e515e5196632c8ac1024e2942321c131025e290230bc6430c2e04bc09589f28a6314c468246a18652324a34fc03b15d919363268a5c8c2f28dc0938aac8bc3123c1d14171825a28da070c257179d034e01f803b159900262e1800880d701ac53740098bc2038400480d302e22b0a2aec55d0c2d1a665058127151d1a5e50d8135165d1a4667b85c68d0727f40978abc8cf3049c0958a4a8c872c143218a928413123c24b82088a37146c33c8a450262294233cc12d025e2dca28dca21163204e459b4129891a33fa078c1290a3603c44f78139154104a633c812d025204c45004679948604ac09789f681e304dc0788a1e8a37284c0788a9683ff119423188e08163146c05841f183e207fa2aec14d01710e0e1c183508ab7130c1d345038ab6140c2ae4659825604bc501464d824e04ac4f54643826a283a31ac1351441064614c8457068a0642319c74905ba1d5a059c81d05ba1fba057c0af016502c60588a8701f62a52317c03f00762baa057c0b7015d02ce05780bb0166286a312c0290056009c4f8462190ce245c1a346178c2e1ec423187ae86fb0df42014619950e2a640a28a54835b18640d681b5168d185e23287808a3703fc30b416382c6061c213851a8c3b) (ReplayFast.packedGroup 6 0x1da048c6890c6e1a2c3238d4480ef01dc0074075835a1a8c6324049872a0b8c174885e806311742ab400f80922ae440a830f0062003c10e8075016a170464e82ff0b4101d655c8815061e0d24078862900ea022e1568d0709c501d65df8bb900ce018461981f31a06042a024c0490062003c03a80f101ae18a4092801b01222ee45df85a101160ccc0f9806900ce14b45ec85c1033a087c23e81090345024604b854d0b41022e1898303057a168404586dd0a5a32cc19e8bd9049e117412682810a4e114424182b9187602aa03acc8909aa08ac03a80f101ae344437d8091022a23fa048c4f5066501d626a8c8904560c4c1a980910a7601d464940918606024205ac0b5066502ce1cd8150815703fc4584091857a167c06582b7023d00c636d80910a76003c1f383e301ca02ac1238249085a00c41a68381068614ec1f380e507c602ac123824906f208f464e80d7024a1bec08584ff0036082c26c8279033e0c7c0f940ab81ae080c094817f04f20ccc0c684c30df5024636d800f0156092c123823d0122156c1d881090b410246048831f01e22ee463c8bbf0b1e168429681b8815704a406780b30155033e094801d01c23224228855b019e05cc2d040e1803a04a410182c701c201a403380610b1e31842d080e717a6068a070cbbf11fe31841a680e0858f007409484b70456075438580d707c90a0637184c50dca24cc424408b81161eaa070c04d05020ee427f80e1185d0a0667485cf01c3008c0318184811723dc4578877124a213c2a382c6801f022c00780e115a614ec62f8280851f0d7446f40e180f210c400e80d701c1022e007828f01150bfe2a68d2a851f349c0308ad311fe0d14140c21d1029022e00780491a4e01845df80c715a6114447f83dd067a022a08fc6bf1161022e06585a1057a175c22e86e50dc61b7c18482b6801f1b6c60180790862007406c80d7051e0f941ee83e70a6e0bfc1a5808b0b42135412583b90bae19c4239800f0502047a17fcc6302e90b0e3be87ad0f561d3c1cf875e857b0b0c15e82e70e350b0e43b885f05c21f7215ec80705b222ba15cc8ab10e62b2442542b78a7e0b0a138c52704a21832126c87710be2e5c43c40958192093404a4161992e0bfc0b04197832e2a12126c5d504e106e60b881f317b2136422983b8832f2a0c2098a72819f0f2c19980cf0b41023602689150ce101260468049055a2ee460040cf879a0f2415e408d811a012405ac2b50b41012602487d5009201de64b8bff171614cc60080758dfa0f8a024c08d0b4201dc295882b00ee02d403a80cf01fa02342d087030a5615345ec847508de025c375801d0092065c1b0807d040901de03a8333011a168403b8123024209840128735087a2ae40dc8d0280ef02d403a8333019e03f404685a10e06153404b8c690dae1bac0cb83dd0a5a18a40b2807680eb023406785a1016a01d2114c5eb197e08a458041a38a5600741ee86dd069a035c0928d1100fa16cc2198d0f0ae902ce601807d06d901d618187030a9a0c3c18980970dd631a437c8687016614ac5ec804908ba11d423b846f00f201d45e483a68167304c5d68313061e153418f83030e060f74296816301ae10c427e80b306760d1c62781a282130f7436e80d702120e6c688417387ba1b7406b8ce907360632067c3890666023405a85a102e62ae406782b9063a0e6c36e4173819e05cc1268c2703720ada1c4c30f011a0e242d0854d0ace16f400e83b1031a190436e4389871216821a9c18d1a760fb205ac08d016a0d4c2d08333047a091c2a68097079e14ac5ec846f02e231e41ee43cf8db616842a6801d0712159c2de84310ab61b3c36e4389984e32ca1a9c08d016a168419982490db60ae4261831d8a9a0ec400e8d3b1a2203642ef42b98a9a163c1c48c27179902d604685a1063e02d425e852b0db615342de843103a907a626e85cc816b02342d0831f03d218a405a81e901ae1b6c2184229881a2c0a073c0d701ce14b436e851d00ce01841a88175004608a2145c5670abd08a60c2820283d302340f3c3dd0b41078e0648174816b02d410141a38fc619cc3f84077899208f41188bd903e611740c580770346081432f865b06a62fbc5c784490cae357c400814f05c224020ebc2e10f1105c62a683de82cb06740f9412d8cba187207ec2b90a1610342078b1e80eb1bac37c868b0c8a158c03a82230c86208a03ac7cf0fb61ff43a5828b0fcd01ce03a8073091502d62a68097016a14ba059c0b301fa17ac580840d0c9103f60eb84130d69030e2fe8b31166e103459a40b58ace070c06140b3816628d40f48b3a8167079c0f18a28815708f40e982030b9208a2046c0b30bde1a3c05983cf07a213542f7870309be2b4c07884fd0c520cec09683730826287c5678027016a00ec07e80ab08860c7418f808d09e22bec0b882eb172902ae0788629159e03f401d84fd143e02d4013837309aa048409184df04c200941a48405065a13ec0488b0d0a3602ac0b2862c880b287c01380f1066605c436181e70aaa2bd219dc1310272103450e408d95a613f426a87030b3a137c221831d063e13c405781710a3606cc1ba808d067604b42098a1f159e009c0f388fa825b1bcc0968b32811b04c4206808c87a3311c188824518e2144c6718332879f02cc1e883cf061e101220fc2ad0665)) (q (ReplayFast.packedGroup 6 0x6e3c6840b0f55001e147830b09a21e341ea87aa8003137c00282cd059e0bc4177812302420c9c19286c50c2e02bc61e8683000e02641c380b707ce02841f286770a6e01340858d21007e000400d820f09ae0624312804a80370294031806101b50006085803f014209340d889f9003602e411c804b0bf200a401380010b9603bc4f640b9841e177405240b7870e185c12681b10d0630f40578005059a27e409184df05e20bbc1608b9d003602dc10782390bea179c18640b7845a029204ec4d107a9006e058824d036202740a6837b00361024203870911e20c2c025401b86f602c41ba824d0d3200ec0258ae30422006a04ec375013a0a3c18582390bfe18c41e3840b0e4e1ca4025409d8d3200ec0a0837b143e012c185869e813313a42788cb8800f30f426f866f000e34041f383e50a6e0134647400793f2006410a824d0162007c03d87670812001a03dc01913f2050c0a2867900e9007e41f884f0ebe102c03a401b8dce31dc0d140198c9a027431a40058032006c5df8c55003a01a40028bff0a66325c61c4005800a006c06b8c5502ae168427684f51a21006e0028331000a00640788431018e037406c832d063e092c2d08ba9090100661938005800a00640798005064a006400d85a119a6040a00dc005064a006421880150036349c1168076803700642188015000a0c9403b80190862005400282b30562006c26a8d1902b5006e1e981e2803300145dc8248800b0064002801b1a5201ec6a885a08037007400c8005180a006c04c85a106fe007a04cc019000a3014633801b013210d41ed83b1016e07d413440b782ba189c63384c31a22037405b81610b4102de0ae8bb518ce0c5c0f98263033d020e17482e30ed501ee19480048033001400c8431003603140868d1700f20c8400a80c506d219dc0c84019803a0014602801b003230f400fc5e518c100660028c0500360f6c00e83e507961392002c01b0106185c07880050b420bf400c868306fe16342c5831913f2007c26e84d9025a13841c386d901c1007e05b807d024a007c05c84230842251442a847900f502e603e812501b201fc24c40b7803a0ee405b8427084610844a288551a3601ea05bcd111a76126400f85bd03be089422a86710181006600d808301e200142d082fd07660ec41d5810b06320064213842102ba251442a83fb00f7061c31040198b4203c400e86170b1616340548d111a7612642de801f01b2077c11281290032189410780b10a7a00fc1dd824d0362038466883f500d601ec1c3836b037e30a43048165055202e42ae846308ca180a00cc0b70211001600d808301e200142ce8300800b020c26a801b01760ecc1d5810b03c2137c30b824d036202a411d85f90c0e03c425b84f9070e00641b58107000a33844c4400583c234440f880d90c4a02c4002410b83ce123454d8135143102ee00d808301e212dc26a815b063202ec08584970d49042e26a815b096e322400e8d11182a007c06c81750686042a041c01b086200540418d27045a01dc0facc010601020e00d8083058905d6032822d18c1020e218801502ea020c693822d0b3a0c04007408382ea135425b81f5010505d6001833d04e605d40f18d1300ca33ac2e3408389aa10c406e801500f201dc116811d02ea199c33283cb0746323c2738082858b334c2d0423f825627b205dc4b709ae08fc09480ba800b08ec5ca85f90bc600fc01c8005058a0b2c52d406786ea0dcc1b3401b81ae0494040801b18aa055c5df805700ce01a400e8d57069a003c1a785a10a66334c2c683e306960d121a7c59d182a0c0217bc6a705ee1ada1a6c119069a12fc1d3815d01ae0ec4688434d8232168425a8c5501ae055c1d384eb1a210d2e2118cac8233035c21840f3818a046206dc0f3003e036c3694129825231da1a4c14514fd0d1621f8350868707cc229890e867730845b4431d955e28e409a8b5c84930c9419780f0813b04bc09589e2800f06c416082490d32193404e800707f90806518812f15fd0406080820082cf059c10342e7842a30a2100c0fb151507d60fa820109310b7e073837517110ade523812f163d09e6014802b1521040e5ff8ad28143028408182de845708ac13c82b685bf2c2c0808105153d0b2e3288a74858f00ec01c8a6484d32ffc2d0424981e20924326832704d10b1601f803914f50af620486f48577287409a8a9e824f2afc5998127149d033611980cc857314fc28f81c8856f0b8c165428189a219b2115c2790456219213cc2e505b60ba43f84269842a185a12ac9f91a1628ec0978b08849b09345598b0d024e28f2126ca11025604bc4fa4249859a27e2123c5490a8624e2121ccb7194a327c3fd41ed894608cc0e681ec84570b6c16f87e2843f14fc2a388a2843b12ec1a7853704a906ee0dd829e8417119429442098a8e129447e42038a9614ac32541e7891a2caa0dcc51f108232920d9c5b3035f045c1be417d869e05f20d6c2b50b4506ae20083ff0485069e16281a7168206ac5a840b9819602e448641a7836606ba0d1cb0d154209ac57a417f8412069c1014173836206cc5af415193ee09a451141298b9a074c66f411f83620d5a08ac0ab057504261f2838118c1039e1bb8373170d038660081e6819f04a40ad40b58922125428040ab8c660b64173878680ef055c007c00f0faa) (ReplayFast.packedGroup 6 0xc24c406f83260862025c4c9099a24d2015c04b00561d5a031c003089d014e176827e807f050c56c403d8ec60c1c0a7402f8a7e151c3ce402d85ba09c2011c02305e5006e18485a68007000c0ab801b05a1000e001801b0806055a001c003023a006c658802d129204e400289a2805b000c08e8cb1003604c4097800512a5000e0ab801b00060cf408e802d14921782016c15700fe0e940f1895d00fe000c0ab811d022e00fc4f08371135e01bc0168421084e271404f8053137e272c082808900c606dc35489bd09be00f45ca811f03c200bc4e84089823a10842478427084a06140c180e304f610ba029c003067a215c029407f82ae04744ed8117007e26bc0018cf713ae01fc001833513b627841b8806f0036108421181ff067e184c31583c280ff0e4c2b2895c807f26bc037801b00060cf42108423038e11e403f838b0112137c68681bd0342070c4e58105011a09cc01f408d80060d9467b89d6807f26f401e89c5000600b45ca8c2903c223ac654803e8113006c481407f803623d203cc3210cb1014e24b8421091e081c4758346807f27144de821312ed00be13d81868037055c00d83310ae214646338321102e014a00dc15700060cf428a8421091e01fc08e801b005e33841d483a502fe2e74157402f80361464017803f0112063a01fc11d003601fc658805900f20e740648493092e198c60f89bf117900be679811c8037023400d8003084610940ab82bf023a01fc046809306ca338413d8277067a123c1d4802d092e10840178995007e15b41d282070c42026404f80950b62184c1a0409992be04bc4f0409580060cf442b842b025e252a049c84d135102360ab811d1242315203fc157023a207c348407180b601541eb4067800a002c000853b0c520a24648402181b210c2007cb0f09c607cc2a78ccc80170014000800f04960914005808b055a12c429d808b09c600840f9854f02f501960028001009b0ab4271400f800a000420f800b861e013406b800b01ae049403e800d000a01dc0d9800e809b001464980008037006c06a8156807f00fc4d080fb131d00fe07c81051321001600283250632000401f862905f2145428c84210a6100fe00285150632008400040058652001200fc2d107cd003e01d8bf8800b001400082ed0232003c17d801f0b421b1461e401f80020bec2d0800105da001420d800f0a762fe4258803f09de323c026801e807f00041768005001e14ec20d86c5191e023400fc1af07c5001600082ad00020bec18c85a1001e001400f82ed08620364587851700c9007e007800105da0bec0028319064a0c9c2d0824d007e007400082650d8a02bc006801f00fa049412b80d900cb0a0c0f98bf9096200ca00fc4df0c2e27e400c8215003d00fe2d28b9d0141003e002800f092a1244049809504b2342400082ed0a7604941d185bd092a139c1dc403b892a12442884029827a0fdc3cd401f836208e434282a6801f1254248800105da0bec0028d3b0c4e04940ef80d101b2035c10785a109be091418c8325049a01fc30b81b113f202a403d801904722b2c2fc80710b9603bc502823f0d31001617c80018002003c211848f0842124c002802915a6031c6938b1b00ca018c23f850104d10016007803b0002001412c8515092614642118427073a0b340fd8bf1003d00ee177800480570b943ba400f800a000400786db1a51003e007800505e2000408180298db60012007c5a10002001436d8d2715a612d401f8055045a003a00fc1bb05310006000801f1aae047200fcce102ad006e4a289828003000400d801f000a0c845d380050b420cbc6ab83210056300200fc01f003600040028029174e355c27b803b000a302c1f282d5092a2bdc1f385370d81012e17482eb0e8d00ee002832f005709846338b9d004d00a600280010036007c197826118ce301421a83b30cde009e0f98c73033d007e190801b800203c45df805718aa003a005c4eb09e60632000c3290001001e00d840708121e42000c00102920012000c001177e03d40308c55177231e426f8005059a0b3c17882d7064e1b1404c8c3d015e002c014801f000e30bc1db85af09ae0e5c03384b10252069c01384090822101c069870718a1009e01d872908161bfa003c66f000d007e61e800b015e2efc07a806118aa2ee463c84df000a0b3417882ef05ae0b7c0d2801f185e0edc10785af09ae0e5c34b8129007608a4614802b004e28aa01dc7e507de1c3a00fc66f00ea007c1148197018600e410a86950095007e065801f0f1a1eac04e87ac8053002c0578bbf00c231545dc84df000a0b3407e80cb0052095410081b1007630bc1db820f00ce08e464083c480770bc41478c79059a0bbc16b866f003e00ec01fc4d5197100ee2688579093612c43fc88dd100e21dc488838f094d00a65be8b7b0aa62d82005c0af177e03d40308c55177231e426f8005059a0bc417782d7005200ec61783b7041e16bc26b83970c5e126c2588129034e002c01f82290186102420388e511de1c1c2338c28807f032c147801b007e102c3fc84cd18e6236201fc8dd100e21dc48881e5010a05bc0a08a0680172bbc5c1800b16fd00ee01480af09be19bc01d8007800e1024203879111e20c2c42240078196001c00f403b95de2e0c5268a83034a2d6401d80e7004e0b9a014c2b716f1))) (q (q (ReplayFast.packedGroup 6 0x18dc3f9888e80e3042c038814f02ee044a038c079112a226c06d810b0b3e225c28f853f0dde1bc45f986890c6e223c1fb818d00e2016a0c6c88f1136042c3bc832317e5044e174885c80f301e4085806310ba0ba444d810b10ba149c264849f0442036a03cc8970216147c44d853f111e10240e440338c520da411685710ac2044c03c402b806600aa0c4c0330d65061e019822a809700cc025418580660bda003c033000d04560198114830700cc143418180661b1a055c03301550126019804882ff00cc35c417d80661ada0bdc0330b4105e6019879e82eb00cc3b3416180661f120aec0331239056e019888282af00cc43b4149806624920a1c0330f91050601988ae827f00cc3c3413b80661eea09cc0330f8104de019893a826300cc482412f806624ba095c03310b104a60198940823f00cc461411d806624d208bc033060104460198774821b00cc3c8410b80662262084c0330ead041e0198818820b00cc3d94059806601643bb4045808a03c2081cae116ce051453e409d85f22f6c17c824b192612dc04e40fd851a18a464840f3822603ca068c0d104cd03ee15d812b025e27fa061c111018503e60b7861f0c0209ba01fc03f158e29b40a28b088187153406140f5855a094c2a783130c2900fe308813f007d01ae3148c9280671f5407a82fb19260394156804d0b36334c64b8033193a07cc19080170c4e01ac0c140f58b360002079c117002d03b6204805281d702b40d88215185503a65aa8a2f026a2aaa06bc22506de089a068c805167e09b45ae40c18b3e0cc4033409d81ae04640ea4091804a1b52047c51f0d121a1c31b8c1318d61302008c01101110096012840108a1015e02b833a810b1484238407785b203e2038c5410af901b616d813a801b0ffc200800c804f098455c802680b31e2416e87c880af2ad4095813716210156036882f00aa20c41fb80571072167417d88351076209c64b883280af0164418840900aa147c0368265105e0fdc2a186d10d9a105c20a815302aa015c33d86370ab21fcc0da83f080af20c420480550a3e01b46358c4f18fa20b402b883280b320c420480550a3e01b4417863d0c7618dc60987f3189e31f422e8059106501b602a85510001016e2048c4c80b314e43e6405782f21f3202ac83700aa20d42cd8839107603a433a8b8f1abe20ba02ac59f106d011e1288240808b025421840438fe632f45f9404182220302008c12300220052018c1d10059002e00581aa804b002c0be4017801601da00ac00b08ad004e0058024801b01b4005c00d001601c400984bf01da03ca009c013001606b42d04013802a004c20c400b8b0a005c00584090816176c380400b8062005c02080470086002c10d801500260494356809d0a8a133462b8692808300540098041008601d4092800d05a60342018c01700ae015400a801300b2016c39684090bb6023c38681250d7a053450f809d010a1b2a00bc59d01e61b6c075873f0e860104079866f0dc213443648045002e010c02c86bb06160c3c048825b053e168c39b850f05420ab438b86ed03021ea4291868b0c8e04cc39980311a3d03ce00980150249038e6af80e2819b127437b40cb97321642048c047008a134c22d406585d60332029c06500a61eb407980cb000a14fc69c8533192e02443d140f38b36014e3d680f50efa1eac03280fb0f4a2fcc3438c1305561dbc007c30f01e60ab463882ed00a6076c314800e81f701943d587951abe1a1c60982ab02ee1dba07ac7ab05c603d4031876f0f5a149c1718065093e132447e85470f2903d6032849f019600040bb84c70ff21eb2032c7ad0f4e167c03287a70b3a1b6c3be87ab05c603d406587ab17222ff43c687a302f2000207ac6db0efa1eac17180cb0cfa191c07a876f075a07e43d18169094a194c0fb845d08c203ec3af40f584ca0002032c7a70e9e01943be80f5019616743d580fd0f46040c3af82eb0a3e00d43d284cd04121e52081c74f05d612b408140fd8e9e16743d582eb019612b407e875f020713443fc40fd80ca1df425880b881f70a543d240f58f4e019406c877c80cb167c3a7859d0f56073c07a878d065605a403240f58b3a0b0416180d50002019c01d853b003d03ce176881481df11b44358c771a3d036e3c588cb01e60af446a80f510d20ba407787f501b619d45c78ba101f2223446b8be517e620f401a88ce81f309440e782c881df235c07988d501de232a07ac78b119603cc46a80f50fea235c077c5d901dd03d63c588cb01e6235407a888d0bb2235a07acc71107a03cc46a82eb11960af404c853d0502235a079c59b11a6235c29f859d11a2132466987f50cae1a2c32386450f161edc44682f101e631c441e822308ca2e2c25c88cc81e7166c469886903ba082c46640ef8db62232073c30905ba071401b86750d0e2e8a071cbf30ad5003e156800e81c3147c42140dd82be0a6a06dc7f50b0e21a2066c4cb0199000e0018bf88077000c01d400b8006002a033c00300cd03660018bf48167000c05940d580061982069c0030515034600186c48193000c60a40978006025a063c0031a21030e0018d148183000c2f440bb800632ca05cc003181d02de001857a814b000c62c409f800618fa04ec0030bdd02660018b9e812b000c2de40938006239a046c003180502260018c1c80ff) (ReplayFast.packedGroup 6 0x20600581610286014c0218523001e044203cc13b0c8a002c0b080c50946088c0ba831509ba03ba020c00f061e0034005816102f21a2408885230c6e010415081c100a50106005816102f21a240888523028600d40ba84d10a9e096c31b853f052e066c04085590aae0fe436d81110286134434585ed001605842bc817f021200ac03c810508d2010203cc1090222153c03c40818222050c01a817509a2153c34585ed001605842bc817f05460a9436d8109005601040828079843a01e4257810c8083073434585ed0c8e1a1c20e84a902de09d429489270caa07bc2338337035100360a1800b02c214fc006813f17e6164409d84d1006a05d2006c081001a050c00581610a7e2ef40ba82c117e6010409d8add0229020612881110083050c00581610a7e2ef40ba8bf301ea04ea006c1430016058429f8cc702ea1374006830317e604ec2a7819d08f60d7c2d68015010208ba006c1430016328c0b0400b817215340a1809702220b6c0058175046e151c0bc400b856a0c4c005813b00820592005c3130a5a0ad4006804103e6062c06a800b00660cca020c62900820f72006c3130a9a022412e80970a5a02e41608327022e074c0068629052601041f480d7072e059c5ec400d864e0c4c29682b50d5607cc0c580d50132003206ac14300da13245ec845d02f2111c2f88d5e8173153409f825b0111004e05c801280f301e4009409d813a004a060c0c10025000e001801280cf019c00940cf819e004a05ac0b50025034606a80128193032400940c78bae004a062c4df0305030e26f85c0817f347c00940bd8872004a05bc0b7002502be2868012813f027c009408f97c6004a03bc46d002501b62cf801280d713c4009406389aa004a02dc4b50025014625880128053137c1eb402381f6049a00dc547048d004e00d88f30026008c43982e90a4e014c48f8547000202ec127825b11560c241d7402380a6004c00788ab0966247a00dc0130036003c0bb8063012e04f429e80230052014448385d9114101460a680130a3e10241fb88b300b601444768091126100a6009813d0a3e102435886af0f361f0c01480e31882012e20a808f00b5008e0a3801318d619d45c780230f36038c3e14023802631ac33f85ab0956147c204804b1166241a00dc01300461e6c3b887c30d0219d45c780e3077a13443b2803515ba1e0c0bd8d2f0035008e009806b110a1764011886080d7004c293806b120e039c34088a10cf619d412d830f0c6e2e3c05d8bf317ca04f42b588470a7e21fa035c013081201ac036825b017604f445985970d0101b6009812d0d0219d45c78ba114123284462406b8046053400984090d0219f433a867f0c8e2e3c5d085ab082e22cc1fa813d0a9a0ad405d852d17ae117403588c501c6080c56e84ce80d71374127831300260ba40a6840901ce01b403b82c901be206c0e580bd03d22b7411e8227070a065423e404b802615fc33a8b8f17e5006e00983911796039c1ad8754802704e4009812b025204c42a38023023e0f640ad8bbd0d0e2eb400d80af009a05dc0af402384b602ec0bd401b825204c42a380130256006c0ad83d9023e10f40bd401b8036004c09584d10262151c09c800f192a047c34387b7175a041c05783ad031a01ac097401b823a153c0988547002604ac09c8c950d0e2eb400d811f0046094c1568d05015e03f2011c11d0a9e006c08f8013025604c42a383d902b5006e187825b0b59004e09881390096056c09485470026047c184801b023a2b740838c451a45006e09c815b099a006a009c1310252012c01a86db0242048c06c80bf018606540cc80230025030e55c83270626076457340bf825e0474035c13d02260572025c129026203d408e8549001e047c129813906260c2402585f30d0e2eb4057806b1a4a05ea057c2f90a6a041a053c75903ae050a043c7890eee1d6429380a280a318ec609863d0c6e0214627813680670b4429680c30aa2046c0ac80c5017e029c5db803306620cbc057854d00c6031c1c680250ab6058c08b81870c4a0b1c074831d020206c42da82a900a218142dd85c301a2021c09a815101ed021e52b89f7154a021a068cab701a203da063c0af05a202ec12f8125010214b401983eb003a018c06185510236056406280bf014e319c5db8331065e0e0c2148171076a16a406385c908822f7422c846f086e045c0c382910c4a0b1c074831d020205cc2da80510206060400380d082070b1c081861b06922daa0b8c32f0772081426c832102e102be168852d01860bfa054c0af076602a2051c2e1063501763b5877f00ba1d2204cc0a3190d004604c8011000106463ae80350f31063e5f9868718261a020c6c2530a9a0ad414e80fd81fa0a6a089c52108c2010a085cbfd0cd60212077c3990c8a30445d9818b04620ce201bc0370d0e0b744148bc11745036e26f817a80f314dc07740718ef2036c038889b021601e444a859f112e147c29f811308ba063c0a784cd11fa126c25687e700f2225412584d50a020eec0c6418f8226117444d8071021601e444a859f112e147c29f854f052a348402a84d1192a0c2c47e868b090e126c5ef83ab042d044e038810b00f222542cf88970a3e06440a7818f08da22445fe81130cf5064644d810b0a3e010c447418f9136042c28f853f052a015464a86890227)) (q (ReplayFast.packedGroup 6 0x36181800d00261b6c00a800100220bfa000c00f00010046008810f01820cca00ac0d90009004e1948303065e319c2e280268023043c64e80c30665003612d80bb18e20002005cbc30626094c06e804c80130274003c0071aae000401983dc800f001c00480f101e62efa004c119000e00042a680450ad2005a003c327001a0204004811703c20b5c00e8007000202a430b8551063227e40088023064a002c12680a1029a06c41bd8013070e034c00a807d00320aa410a85fa802713841bb86830766006401c80ea8023001c5ce856100f60fcc2b48094801b2efc03080690076315404080010dba00340598028801b00042968c550dba0c9c5df80690076002408b801d0ab60d4425e82070c462f62004c11703f607f40468021023207840038325063202c413e803f036201d417a8619001a29a4135820d00121812006c007023200840468319022e07840fe8325007e01d417a861904f2182c0fd827d036202c4056800d009e11142db400d815a06c40038145042a2b0c11a893f0bf1002e003800d0016055c0238148801b0504005c0490016149c003800d04a2028c073880900220c0c182885115ba08f448c809f0026160433e839911f215240e984dd03d2089c43789128027127c25580b711bd004645c84a50956244c04888de801b149c00388b1001a017c2a3889c801b0004293801100e200343438c1317fa0094453401188162fdc33a8b8f001b2f94006400b800e217c2598878800f00bc005800f0f12094c29d8053000e00443de80130f6a0eb43ac80a7095a073c20482850cfa17b405d80910f421f1c00d879307ee06e449b857308ba05a405f4013805e002c3d080110f7a003c3c4825300a6001c05d87c705c60fdc085401182ee002e01780130f7a153c3bb8053000e00ac3c486db006a002c3ac87690b0e19f42f6801101261e4c29b82750f6900ae003802b093e00bc3bb82510582004c3de8007010e00c456e8768805700bc3bb82510582004c3de80070182021c56e87690062129425587b50f2601dc0634013800e00bc3bb852700a6004c3c4805900561f1c01e8c6d0cf618dc02087a107ee1fcc042845d0f6a2f8402887930956018c03f81cb005900ae017877700260164003806d0a4e0e8433f85ab0cfa191433d802f0f12094405d825f0056024401b87b50eb2033426183bb0ba100ae296802f00da014c00382b50f2603b425083bf08ba35741fa8414802700bc12d801301761f1a009c00700a6002c01787770db61d642c3867b0c6e19f42f686470056149c02081330f6a01440098769039a1e843f9845d17c210ec65587928083014c003802f0ae60fdc3d04037800e149c012852d01f21ed2017c02f006e094c05d80da805f00dc04e8041006e0994029800700960e44036817708120b8c14281850cfa19ec33a867f073218dc5c785ab0896001c204802f17e6010c3d787b90f3205540a9852507ee03840e0846708d216da025c06d0095015601d8002809700dc0488053000e01041718409048619d45c7867f0b56019c0a5817700872fcc20b87b907ee1e62020c037001e00dc029869b0d3a001c12980bb02ee1dec3c2821f029e102428f83f717e631040e4804a806f00f402080070086149c03985830cea2e3c041803700aa026c1ad8744806f010c0208037007a01cc041806f00ca001c14a80af00b901960218007008200dc01e8073010601bc29385830cea2e845c7867d0c8e01941de848900f1019614a80af08ba0192037c0070a4e117c3bd806f0e99020e01b8007007a010c041809b01122b743ae4089800e00f4021808304a2149c03985830cea2e845c783bd09120b22041c0070086149c01e80730b0619d45c780410106027c02a4083800e117c3bd405580aa13441de877a80e7001c1748042807b002c0294037806e001c021818f00a500de0038053081201040218007029e00dc01e852700e61d4c0e980830a8e1e62041c00703920322039c0070086149c020814f00df094405140658e9a14a43cb405d88ba0172020c6db000e010c02986810cea2e3c33e86450bda0ba45f98065041e076403780d1014a01440208489006a1d4c3d783e10f1d01065f982c1077a0102037c31103b2001c293849f0992017c26d836280cb001c02180530d0219d45c78bf30cfa19145ef85ed05d2002c29385770102127c264845f00be0ae407f85090eba1d3403281ed03d608cc1118599039a0f04039816d02d611ac32785bf0b72218c037408180da0002021c043000e020c021802b8db600aa021c00100a6001c036840908be1db2020c1910ef500365f98055011e053a005c409000f010409f800d0d0e2eb434481790286002c0b0853f0af2001c291825105b60f6416481750912073c0848add02760d64062809e800f003434685ab0d1218dc2c4868b073205e40a1800b02c214fc0bf817d022205dc09d84cd010211341aa805302260fdc02181050a06141404884850c1e001c0658639082d0206006804102ee04ec29d813f0d1617b4005816108ba031423081050a7202fc084818902d2073c49b809680f3094405582c880831b6c006804102761a2c0bc800b02c2042403c808108ba118408280510111025e048810c811305e4005816100a60fdc0a1813b099a14fc031807f0112001c06583bb018202d2044c0c1018d) (q (ReplayFast.packedGroup 2 0x440038013000a036c1978009002a32bc00184e2802b001c5db80e51925000e19780db0662000c035800700aa3242001c0db000e14ec06780b5002a02f421b8002802b022c003401381b6019a008c0db00b6001c29d800300ce00ec00f400d800e000600682ff000100362e280d9061e0034314800500ad) (ReplayFast.packedGroup 1 0x6800119260ab40bb8629000615340054003801a003c00140018002001c12980bb0009000e00380030c521a8400940038006036c19080668007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19084 : (runProg 6 (evenMask 217) (s19084,get4 s19084 0) p19084).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h64 h78 h79 h91 h96 h103 h106 h109 h110 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u103 Z1911 103) 109) 117)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u111 := (R (R (R u109 (R (R Z2342 u101 101) u105 105) 109) u110 110) u125 125)
  have u77 := (R (R (R u109 (R (R Z2346 u101 101) u105 105) 109) u110 110) u125 125)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u109 (R u103 Z2429 103) 109) 111)
  have u107 := (R u111 (R u109 (R u103 Z2438 103) 109) 111)
  have u127 := (R u111 (R u109 (R u103 Z2441 103) 109) 111)
  have u13 := (R u77 Z599 77)
  have good : Claims4 f s19084 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5160 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1122,(R Z6744 u110 110),Z1122,Z1122⟩,(R u106 Z2284 106),Z3566⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z5412,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1337,(R Z7005 u110 110),Z1337,Z1337⟩,Z2717,Z3879⟩,⟨⟨(R u4 Z560 4),(R Z5809 u107 107),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1551 u78 78),Z7428,(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2908,(R Z4488 u112 112)⟩,⟨⟨Z911,Z6130,Z911,Z911⟩,⟨(R u68 Z1857 68),Z7825,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R Z3180 u64 64),(R Z4974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5194,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1163,Z6791,Z1163,Z1163⟩,(R u121 (R u117 Z2538 117) 121),Z3642⟩,⟨⟨(R Z304 u39 39),(R Z5555 u107 107),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1394,(R Z7078 u110 110),Z1394,Z1394⟩,(R u53 Z2756 53),(R Z4076 u79 79)⟩,⟨⟨(R u109 (R u77 Z644 77) 109),(R Z5850 u112 112),(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z7456,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R u57 Z2948 57),(R Z4660 u112 112)⟩,⟨⟨Z970,Z6306,Z970,Z970⟩,Z1969,(R u128 (R (R Z3311 u112 112) u127 127) 128),(R (R (R Z5028 u79 79) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5252,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1213 96),Z6842,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2613,Z3763⟩,⟨⟨(R u68 Z366 68),Z5581,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1447,(R Z7168 u110 110),Z1447,Z1447⟩,(R u117 Z2788 117),(R (R Z4120 u79 79) u127 127)⟩,⟨⟨Z711,(R Z5871 u127 127),Z711,Z711⟩,⟨(R Z1736 u42 42),Z7520,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u57 Z3001 57),(R Z4728 u127 127)⟩,⟨⟨(R u68 Z1010 68),Z6450,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2050,Z3385,(R Z5052 u79 79)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5336,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1279 121),Z6905,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2668,Z3829⟩,⟨⟨(R Z464 u42 42),Z5693,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1509,Z7251,Z1509,Z1509⟩,Z2878,Z4248⟩,⟨⟨(R u65 Z843 65),Z6030,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1815 u107 107),(R Z7701 u110 110),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u128 Z3084 128),(R Z4931 u79 79)⟩,⟨⟨Z1076,(R Z6694 u110 110),Z1076,Z1076⟩,(R u106 Z2182 106),Z3489,Z5085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5177 u112 112) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1126,Z6754,Z1126,Z1126⟩,(R u14 Z2364 14),Z3585⟩,⟨⟨Z264,(R Z5416 u127 127),Z264,Z264⟩,⟨(R u91 Z1370 91),Z7042,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u53 Z2729 53),Z3883⟩,⟨⟨(R u4 Z566 4),(R Z5814 u107 107),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1569,Z7435,Z1569,Z1569⟩,(R u57 Z2920 57),Z4507⟩,⟨⟨Z916,Z6150,Z916,Z916⟩,⟨(R u68 Z1863 68),(R Z7844 u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u128 Z3195 128),(R (R Z4978 u79 79) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5202,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1178,Z6801,Z1178,Z1178⟩,Z2560,Z3671⟩,⟨⟨(R u4 Z335 4),(R Z5567 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z7103 u110 110),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R u53 Z2760 53),(R Z4100 u79 79)⟩,⟨⟨(R u14 Z664 14),Z5854,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z7464 u110 110),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,(R u57 Z2955 57),(R Z4667 u112 112)⟩,⟨⟨(R u4 Z980 4),Z6322,(R u4 Z980 4),(R u4 Z980 4)⟩,(R (R Z1975 u101 101) u110 110),Z3335,(R (R Z5039 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5292 u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u96 Z1222 96),(R Z6852 u110 110),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2636,Z3784⟩,⟨⟨(R u68 Z373 68),(R Z5586 u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1472 u13 13),Z7192,(R Z1472 u13 13),(R Z1472 u13 13)⟩,(R u53 Z2808 53),Z4184⟩,⟨⟨(R (R Z728 u13 13) u47 47),Z5970,(R (R Z728 u13 13) u47 47),(R (R Z728 u13 13) u47 47)⟩,⟨(R u106 Z1746 106),Z7567,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u57 Z3013 57),(R Z4907 u79 79)⟩,⟨⟨(R u68 Z1016 68),Z6510,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u103 Z2057 103),Z3418,(R (R Z5056 u79 79) u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5354 u107 107),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1300,Z6932,Z1300,Z1300⟩,Z2681,Z3858⟩,⟨⟨Z493,Z5699,Z493,Z493⟩,⟨(R u14 Z1519 14),(R Z7261 u110 110),(R u14 Z1519 14),(R u14 Z1519 14)⟩,(R u128 Z2890 128),Z4302⟩,⟨⟨Z864,Z6050,Z864,Z864⟩,⟨(R u4 Z1827 4),(R Z7737 u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u128 Z3090 128),(R (R Z4936 u79 79) u127 127)⟩,⟨⟨Z1093,Z6725,Z1093,Z1093⟩,(R u106 (R Z2186 u105 105) 106),Z3505,(R Z5108 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5181,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1134,Z6782,Z1134,Z1134⟩,Z2469,Z3596⟩,⟨⟨Z277,Z5526,Z277,Z277⟩,⟨(R u91 Z1378 91),Z7068,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u117 Z2741 117),(R Z3970 u127 127)⟩,⟨⟨(R u68 Z581 68),(R Z5841 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1581 96),Z7444,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u121 Z2932 121),(R (R Z4596 u107 107) u112 112)⟩,⟨⟨(R Z938 u27 27),Z6190,(R Z938 u27 27),(R Z938 u27 27)⟩,Z1935,(R (R Z3232 u47 47) u64 64),(R Z5000 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5228 u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1182,Z6820,Z1182,Z1182⟩,Z2585,Z3696⟩,⟨⟨(R u4 Z345 4),(R (R Z5571 u112 112) u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z7123,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,(R u117 Z2780 117),(R Z4107 u79 79)⟩,⟨⟨(R u14 Z668 14),(R Z5859 u127 127),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z7477,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u121 Z2977 121),Z4680⟩,⟨⟨(R u4 Z987 4),Z6342,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u111 (R u103 Z2011 103) 111),Z3352,(R Z5044 u79 79)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5297 u112 112) u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u57 Z1242 57),(R Z6879 u110 110),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2647,Z3799⟩,⟨⟨Z387,(R Z5676 u107 107),Z387,Z387⟩,⟨(R u77 Z1485 77),Z7205,(R u77 Z1485 77),(R u77 Z1485 77)⟩,(R u53 Z2821 53),Z4199⟩,⟨⟨Z767,Z5986,Z767,Z767⟩,⟨Z1761,Z7641,Z1761,Z1761⟩,Z3052,(R Z4915 u79 79)⟩,⟨⟨(R u53 Z1038 53),(R Z6554 u110 110),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u103 Z2066 103),Z3430,(R Z5066 u112 112)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5388 u107 107),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1320,Z6940,Z1320,Z1320⟩,Z2697,Z3866⟩,⟨⟨(R Z517 u27 27),(R Z5707 u127 127),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 Z1530 96),Z7402,(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u128 Z2896 128),Z4375⟩,⟨⟨Z885,Z6074,Z885,Z885⟩,⟨(R u4 Z1834 4),(R Z7759 u110 110),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u128 Z3097 128),(R Z4948 u79 79)⟩,⟨⟨Z1107,Z6734,Z1107,Z1107⟩,(R Z2212 u47 47),Z3536,Z5113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5188,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1152,Z6786,Z1152,Z1152⟩,(R (R Z2478 u47 47) u64 64),Z3620⟩,⟨⟨Z289,Z5530,Z289,Z289⟩,⟨(R u91 Z1390 91),Z7073,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R Z4060 u79 79)⟩,⟨⟨(R u68 Z589 68),(R (R Z5846 u112 112) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z7451,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,(R u121 Z2943 121),(R (R Z4620 u107 107) u127 127)⟩,⟨⟨(R u91 Z954 91),(R Z6218 u110 110),(R u91 Z954 91),(R u91 Z954 91)⟩,Z1950,(R Z3237 u47 47),(R (R Z5024 u79 79) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5233,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1207 u32 32),Z6829,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2607,Z3758⟩,⟨⟨(R u4 Z352 4),Z5577,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1431 96),(R Z7141 u110 110),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u117 Z2784 117),(R Z4115 u79 79)⟩,⟨⟨(R u14 Z672 14),(R Z5867 u127 127),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u65 Z1689 65),Z7501,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2981 121),(R Z4708 u127 127)⟩,⟨⟨(R u68 Z1002 68),Z6402,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u103 (R Z2026 u101 101) 103),Z3359,(R Z5048 u79 79)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5308,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1271 121),Z6892,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2661,Z3823⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z5688 u112 112),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1505,Z7239,Z1505,Z1505⟩,(R u117 (R u103 Z2844 103) 117),Z4230⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z6006,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R Z1787 u39 39),(R Z7674 u110 110),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R Z3075 u64 64),(R (R Z4920 u79 79) u127 127)⟩,⟨⟨(R u117 Z1064 117),Z6654,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u57 Z2097 57),Z3460,Z5074⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R (R Z5402 u112 112) u127 127),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1328,Z6983,Z1328,Z1328⟩,Z2713,Z3875⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1537 96),(R Z7419 u110 110),(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R u128 Z2902 128),Z4403⟩,⟨⟨Z895,Z6094,Z895,Z895⟩,⟨(R u68 Z1848 68),(R Z7783 u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4967 u79 79)⟩,⟨⟨Z1114,Z6739,Z1114,Z1114⟩,Z2252,Z3547,Z5134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5172 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1123,Z6746,Z1123,Z1123⟩,(R (R Z2293 u107 107) u112 112),Z3581⟩,⟨⟨Z228,Z5413,Z228,Z228⟩,⟨Z1338,(R Z7023 u110 110),Z1338,Z1338⟩,Z2718,Z3880⟩,⟨⟨(R u4 Z561 4),(R Z5811 u107 107),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1553,Z7429,Z1553,Z1553⟩,(R u57 Z2914 57),Z4496⟩,⟨⟨Z913,Z6138,Z913,Z913⟩,⟨(R u68 Z1859 68),(R Z7833 u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R Z3181 u64 64),(R Z4975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5196,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1167,Z6796,Z1167,Z1167⟩,(R u121 (R u117 Z2544 117) 121),Z3647⟩,⟨⟨(R u103 Z317 103),(R Z5556 u107 107),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1409,Z7080,Z1409,Z1409⟩,(R u53 Z2757 53),(R (R Z4088 u79 79) u107 107)⟩,⟨⟨(R u109 (R u77 Z645 77) 109),(R (R Z5851 u112 112) u127 127),(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨(R u96 Z1643 96),(R Z7457 u110 110),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u57 Z2950 57),(R Z4662 u112 112)⟩,⟨⟨(R u4 Z973 4),Z6310,(R u4 Z973 4),(R u4 Z973 4)⟩,(R (R Z1971 u101 101) u110 110),Z3317,(R (R Z5036 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5255,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1216 96),(R Z6844 u110 110),(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2623,Z3775⟩,⟨⟨(R u68 Z367 68),Z5582,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1469,Z7188,Z1469,Z1469⟩,(R u117 Z2789 117),(R Z4164 u112 112)⟩,⟨⟨Z713,Z5954,Z713,Z713⟩,⟨(R u106 Z1740 106),Z7522,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u57 Z3002 57),(R Z4732 u127 127)⟩,⟨⟨(R u68 Z1012 68),Z6470,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2053 u39 39),Z3413,(R (R Z5053 u79 79) u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5337,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1280 121),Z6906,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2671,Z3830⟩,⟨⟨(R u106 Z476 106),Z5695,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u14 Z1510 14),Z7252,(R u14 Z1510 14),(R u14 Z1510 14)⟩,(R Z2880 u64 64),(R Z4252 u127 127)⟩,⟨⟨(R u65 Z845 65),Z6034,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z7723 u110 110),Z1818,Z1818⟩,Z3086,(R Z4932 u79 79)⟩,⟨⟨Z1087,Z6713,Z1087,Z1087⟩,(R (R u106 (R Z2183 u105 105) 106) u110 110),Z3491,Z5086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5178,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1127,(R Z6760 u110 110),Z1127,Z1127⟩,(R u14 Z2368 14),Z3586⟩,⟨⟨Z270,(R Z5417 u127 127),Z270,Z270⟩,⟨(R u91 Z1372 91),Z7043,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u53 Z2736 53),Z3884⟩,⟨⟨(R u68 Z574 68),(R Z5838 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1573,Z7439,Z1573,Z1573⟩,(R u57 Z2922 57),Z4508⟩,⟨⟨Z917,(R Z6154 u110 110),Z917,Z917⟩,(R u68 Z1864 68),(R u128 Z3197 128),(R (R Z4993 u79 79) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5205,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1179,(R Z6802 u110 110),Z1179,Z1179⟩,Z2576,Z3690⟩,⟨⟨(R u4 Z339 4),(R Z5568 u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1420 u32 32),Z7108,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u53 Z2761 53),(R Z4103 u79 79)⟩,⟨⟨(R u14 Z665 14),(R Z5856 u127 127),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u96 Z1649 96),(R Z7470 u110 110),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u121 Z2974 121),(R Z4668 u112 112)⟩,⟨⟨(R u4 Z982 4),Z6326,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u111 (R u103 Z2008 103) 111),Z3337,(R (R Z5040 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5294 u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u96 Z1223 96),(R Z6865 u110 110),(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2639,Z3787⟩,⟨⟨(R u68 Z377 68),(R (R Z5673 u107 107) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1473 u13 13),Z7193,(R Z1473 u13 13),(R Z1473 u13 13)⟩,(R u53 Z2810 53),(R Z4188 u127 127)⟩,⟨⟨Z758,Z5974,Z758,Z758⟩,⟨(R u106 Z1749 106),Z7576,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u121 Z3027 121),(R Z4909 u79 79)⟩,⟨⟨Z1023,(R Z6518 u110 110),Z1023,Z1023⟩,(R u103 Z2059 103),Z3425,Z5057⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5360,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1302,Z6934,Z1302,Z1302⟩,Z2690,Z3859⟩,⟨⟨Z500,Z5702,Z500,Z500⟩,⟨(R u14 Z1520 14),Z7272,(R u14 Z1520 14),(R u14 Z1520 14)⟩,(R u128 Z2893 128),Z4304⟩,⟨⟨Z869,Z6054,Z869,Z869⟩,⟨(R u4 Z1828 4),Z7739,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z3092,(R Z4938 u79 79)⟩,⟨⟨Z1098,(R Z6727 u110 110),Z1098,Z1098⟩,(R (R u106 (R Z2187 u105 105) 106) u110 110),Z3527,Z5109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5182 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1135,Z6783,Z1135,Z1135⟩,Z2472,Z3606⟩,⟨⟨(R Z279 u78 78),Z5527,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u91 Z1381 91),Z7070,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u117 Z2742 117),(R Z4052 u79 79)⟩,⟨⟨(R u68 Z583 68),(R (R Z5842 u112 112) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z7447,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,(R u121 Z2934 121),(R Z4600 u107 107)⟩,⟨⟨(R Z941 u27 27),Z6194,(R Z941 u27 27),(R Z941 u27 27)⟩,Z1937,(R Z3233 u64 64),(R (R Z5001 u79 79) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5229,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1186,Z6823,Z1186,Z1186⟩,Z2598,Z3719⟩,⟨⟨(R u4 Z346 4),Z5572,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z7124 u110 110),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,(R u117 Z2781 117),(R Z4108 u79 79)⟩,⟨⟨(R u14 Z669 14),Z5863,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u96 Z1653 96),(R Z7479 u110 110),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u121 (R u106 Z2978 106) 121),Z4688⟩,⟨⟨(R u4 Z989 4),Z6354,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u111 (R u103 Z2012 103) 111),Z3353,(R Z5045 u79 79)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5300,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6884,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2649,Z3801⟩,⟨⟨(R u1 Z389 1),(R Z5677 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u77 Z1487 77),Z7217,(R u77 Z1487 77),(R u77 Z1487 77)⟩,(R u117 Z2833 117),Z4200⟩,⟨⟨(R u14 Z771 14),Z5990,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1765,Z7643,Z1765,Z1765⟩,Z3072,(R Z4916 u79 79)⟩,⟨⟨(R u117 Z1053 117),(R Z6614 u110 110),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2068,Z3451,Z5067⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z5399 u112 112),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1322,(R Z6942 u110 110),Z1322,Z1322⟩,Z2699,Z3868⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R (R Z5798 u107 107) u112 112),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1531,Z7405,Z1531,Z1531⟩,(R u128 Z2899 128),Z4376⟩,⟨⟨Z887,Z6078,Z887,Z887⟩,⟨(R u4 Z1836 4),(R Z7764 u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z3098,(R Z4949 u79 79)⟩,⟨⟨Z1108,Z6736,Z1108,Z1108⟩,(R Z2214 u47 47),Z3540,(R Z5114 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5189 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1160,Z6787,Z1160,Z1160⟩,(R (R Z2479 u47 47) u64 64),Z3633⟩,⟨⟨Z295,(R Z5531 u127 127),Z295,Z295⟩,⟨(R u91 Z1391 91),Z7075,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2753,(R Z4065 u79 79)⟩,⟨⟨(R u68 Z590 68),(R Z5847 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1637 96),Z7453,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z4650 u112 112)⟩,⟨⟨(R u91 Z958 91),Z6294,(R u91 Z958 91),(R u91 Z958 91)⟩,Z1962,(R u128 (R u96 Z3303 96) 128),(R (R Z5025 u79 79) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5234 u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1208 u32 32),Z6830,(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2608,Z3759⟩,⟨⟨(R u4 Z353 4),Z5578,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1433 96),(R Z7154 u110 110),(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u117 Z2785 117),(R Z4116 u79 79)⟩,⟨⟨(R u14 (R Z675 u13 13) 14),(R Z5868 u127 127),(R u14 (R Z675 u13 13) 14),(R u14 (R Z675 u13 13) 14)⟩,⟨(R (R Z1706 u101 101) u105 105),Z7507,(R (R Z1706 u101 101) u105 105),(R (R Z1706 u101 101) u105 105)⟩,(R u121 (R u106 Z2982 106) 121),Z4716⟩,⟨⟨(R u68 Z1004 68),Z6426,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2030,Z3373,(R Z5049 u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5309 u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6894,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2665,Z3826⟩,⟨⟨(R u65 Z427 65),(R Z5690 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u14 Z1506 14),(R Z7244 u110 110),(R u14 Z1506 14),(R u14 Z1506 14)⟩,(R u117 Z2845 117),Z4232⟩,⟨⟨Z811,Z6010,Z811,Z811⟩,⟨(R Z1788 u39 39),(R Z7678 u110 110),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z3077 u64 64),(R Z4921 u79 79)⟩,⟨⟨(R u117 Z1067 117),(R Z6658 u110 110),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u106 Z2176 106),Z3465,Z5076⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5405,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1331,Z6985,Z1331,Z1331⟩,Z2714,Z3876⟩,⟨⟨(R u4 Z554 4),(R Z5804 u107 107),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1539 96),Z7423,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u128 Z2903 128),Z4408⟩,⟨⟨Z899,Z6102,Z899,Z899⟩,⟨(R u68 Z1851 68),(R Z7787 u110 110),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4970 u79 79) u107 107)⟩,⟨⟨Z1116,Z6741,Z1116,Z1116⟩,(R Z2264 u42 42),Z3548,Z5135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5175 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1124,Z6749,Z1124,Z1124⟩,Z2362,Z3582⟩,⟨⟨(R u14 Z248 14),(R Z5414 u127 127),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1339,(R Z7027 u110 110),Z1339,Z1339⟩,(R u53 Z2721 53),Z3881⟩,⟨⟨(R u4 Z563 4),(R Z5812 u107 107),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1567,(R Z7430 u110 110),Z1567,Z1567⟩,(R u57 Z2917 57),Z4500⟩,⟨⟨Z914,Z6142,Z914,Z914⟩,⟨(R u68 Z1860 68),Z7835,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z3182 u64 64),(R Z4976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5199 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1176,Z6799,Z1176,Z1176⟩,(R u121 (R u117 Z2550 117) 121),Z3649⟩,⟨⟨(R Z328 u79 79),(R Z5557 u107 107),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1410,Z7085,Z1410,Z1410⟩,(R u53 Z2758 53),(R (R Z4096 u79 79) u112 112)⟩,⟨⟨(R (R (R u77 Z646 77) u78 78) u79 79),(R (R Z5852 u112 112) u127 127),(R (R (R u77 Z646 77) u78 78) u79 79),(R (R (R u77 Z646 77) u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z7459,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,(R u57 Z2951 57),(R Z4664 u112 112)⟩,⟨⟨(R u4 Z976 4),Z6314,(R u4 Z976 4),(R u4 Z976 4)⟩,(R Z1973 u101 101),Z3331,(R (R Z5037 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5256,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1217 96),Z6846,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2634,Z3778⟩,⟨⟨(R u68 Z371 68),(R Z5583 u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1470 u13 13),Z7190,(R Z1470 u13 13),(R Z1470 u13 13)⟩,Z2806,Z4172⟩,⟨⟨Z722,Z5958,Z722,Z722⟩,⟨(R u106 Z1743 106),(R Z7527 u110 110),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u57 Z3010 57),(R Z4904 u79 79)⟩,⟨⟨(R u68 Z1013 68),(R Z6478 u110 110),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2055 u39 39),Z3415,(R Z5054 u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5338,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1288,Z6907,Z1288,Z1288⟩,Z2677,Z3837⟩,⟨⟨(R u106 Z482 106),Z5696,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u14 Z1517 14),(R Z7253 u110 110),(R u14 Z1517 14),(R u14 Z1517 14)⟩,(R Z2881 u64 64),(R Z4288 u112 112)⟩,⟨⟨(R u65 Z849 65),Z6042,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1822 4),(R Z7728 u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z3087,(R Z4933 u79 79)⟩,⟨⟨Z1088,Z6716,Z1088,Z1088⟩,(R (R u106 (R Z2184 u105 105) 106) u110 110),Z3495,(R Z5087 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5179,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,Z6779,Z1128,Z1128⟩,Z2465,Z3589⟩,⟨⟨(R Z275 u78 78),(R Z5523 u107 107),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u91 Z1373 91),Z7044,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u117 Z2737 117),Z3885⟩,⟨⟨(R u68 Z577 68),(R Z5839 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z7440 u110 110),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,(R u57 Z2929 57),(R Z4512 u127 127)⟩,⟨⟨Z924,Z6162,Z924,Z924⟩,Z1924,(R u128 Z3199 128),(R (R Z4995 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5223,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1180,(R Z6814 u110 110),Z1180,Z1180⟩,Z2581,Z3691⟩,⟨⟨(R u4 Z340 4),(R Z5569 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z7114 u110 110),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,(R u53 Z2762 53),(R Z4104 u79 79)⟩,⟨⟨(R u14 Z666 14),Z5857,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z7474,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u121 (R u106 Z2975 106) 121),(R (R Z4672 u112 112) u127 127)⟩,⟨⟨(R u4 Z984 4),Z6330,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u103 Z2009 103),Z3341,(R (R (R Z5041 u79 79) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5295 u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1231,(R Z6870 u110 110),Z1231,Z1231⟩,Z2645,Z3789⟩,⟨⟨(R u68 Z378 68),(R Z5674 u107 107),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u77 Z1476 77),Z7195,(R u77 Z1476 77),(R u77 Z1476 77)⟩,(R u53 Z2817 53),Z4197⟩,⟨⟨(R u14 Z762 14),Z5978,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u106 Z1752 106),Z7586,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4912 u79 79) u107 107)⟩,⟨⟨(R u53 Z1027 53),Z6538,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u103 Z2060 103),Z3427,Z5059⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5361,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1305,Z6935,Z1305,Z1305⟩,Z2693,Z3860⟩,⟨⟨Z506,(R Z5704 u127 127),Z506,Z506⟩,⟨(R u96 Z1527 96),(R Z7274 u110 110),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u128 Z2894 128),Z4308⟩,⟨⟨Z875,Z6058,Z875,Z875⟩,⟨(R u4 Z1831 4),Z7754,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u128 Z3095 128),(R (R Z4943 u79 79) u107 107)⟩,⟨⟨Z1100,Z6731,Z1100,Z1100⟩,Z2191,Z3531,Z5111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5183,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1137,Z6784,Z1137,Z1137⟩,(R (R Z2475 u47 47) u64 64),Z3611⟩,⟨⟨(R Z280 u78 78),Z5528,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u91 Z1388 91),Z7071,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u117 Z2745 117),(R Z4053 u79 79)⟩,⟨⟨(R u68 Z586 68),(R Z5843 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1590 91),Z7448,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2936 121),(R Z4604 u107 107)⟩,⟨⟨(R u91 Z948 91),Z6206,(R u91 Z948 91),(R u91 Z948 91)⟩,Z1939,(R (R Z3234 u47 47) u64 64),(R (R (R Z5022 u79 79) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5231,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1203 u32 32),Z6824,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2602,Z3729⟩,⟨⟨(R u4 Z347 4),Z5573,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z7128,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,(R u117 Z2782 117),(R Z4112 u79 79)⟩,⟨⟨(R u14 Z670 14),Z5864,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u1 Z1663 1),Z7481,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2979 121),Z4694⟩,⟨⟨(R u4 Z990 4),Z6378,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u111 (R u103 Z2020 103) 111),Z3355,(R (R Z5046 u79 79) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5303,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1268 121),Z6886,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2659,Z3803⟩,⟨⟨(R u65 Z415 65),(R Z5678 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1495 u125 125),Z7228,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u117 (R u103 Z2835 103) 117),(R Z4226 u112 112)⟩,⟨⟨(R u14 Z773 14),Z5998,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1773,(R Z7648 u110 110),Z1773,Z1773⟩,(R Z3073 u64 64),(R Z4917 u79 79)⟩,⟨⟨(R u117 Z1058 117),Z6630,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2072,Z3456,Z5070⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z5400 u112 112),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1325,Z6952,Z1325,Z1325⟩,Z2706,Z3873⟩,⟨⟨Z546,(R (R Z5799 u107 107) u112 112),Z546,Z546⟩,⟨Z1533,(R Z7407 u110 110),Z1533,Z1533⟩,(R u128 Z2900 128),(R Z4396 u112 112)⟩,⟨⟨Z888,Z6082,Z888,Z888⟩,⟨(R u4 Z1837 4),(R Z7778 u110 110),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z3102,(R Z4950 u79 79)⟩,⟨⟨Z1110,Z6737,Z1110,Z1110⟩,Z2242,Z3545,(R Z5129 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5190,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1161,Z6788,Z1161,Z1161⟩,(R u57 (R u53 Z2512 53) 57),Z3639⟩,⟨⟨Z302,(R (R Z5552 u107 107) u112 112),Z302,Z302⟩,⟨(R u91 Z1392 91),Z7076,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u53 Z2754 53),(R Z4067 u79 79)⟩,⟨⟨(R u68 Z592 68),(R Z5848 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z7454,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,Z2946,(R Z4652 u112 112)⟩,⟨⟨(R u91 Z961 91),Z6298,(R u91 Z961 91),(R u91 Z961 91)⟩,Z1963,(R u128 (R u96 Z3305 96) 128),(R (R Z5026 u79 79) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5249 u107 107),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1210 96),(R Z6835 u110 110),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2610,Z3760⟩,⟨⟨(R u68 Z361 68),Z5579,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1438 96),(R Z7159 u110 110),(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R u117 Z2786 117),(R (R Z4118 u79 79) u127 127)⟩,⟨⟨(R u14 (R Z676 u13 13) 14),Z5869,(R u14 (R Z676 u13 13) 14),(R u14 (R Z676 u13 13) 14)⟩,⟨Z1712,Z7510,Z1712,Z1712⟩,Z2999,(R Z4720 u127 127)⟩,⟨⟨(R u68 Z1006 68),(R Z6434 u110 110),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2041,Z3375,(R (R Z5050 u79 79) u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5328,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6897 u110 110),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2666,Z3827⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z5691 u112 112),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1507,Z7249,Z1507,Z1507⟩,(R u117 (R u103 Z2848 103) 117),Z4236⟩,⟨⟨(R u1 Z814 1),(R Z6014 u110 110),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R Z7693 u110 110),Z1789,Z1789⟩,(R Z3078 u64 64),(R (R Z4928 u79 79) u107 107)⟩,⟨⟨(R u117 Z1069 117),Z6666,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u106 Z2177 106),Z3475,(R Z5081 u112 112)⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),Z5408,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1335,Z6995,Z1335,Z1335⟩,Z2715,Z3877⟩,⟨⟨(R u4 Z555 4),(R Z5807 u107 107),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1541 96),Z7424,(R u96 Z1541 96),(R u96 Z1541 96)⟩,Z2904,(R Z4480 u107 107)⟩,⟨⟨Z901,Z6110,Z901,Z901⟩,⟨(R u68 Z1853 68),(R Z7792 u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z3158,(R (R Z4972 u79 79) u112 112)⟩,⟨⟨Z1119,Z6742,Z1119,Z1119⟩,(R Z2268 u42 42),Z3550,Z5136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5176 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1125,Z6750,Z1125,Z1125⟩,(R u14 Z2363 14),Z3583⟩,⟨⟨Z251,Z5415,Z251,Z251⟩,⟨Z1340,Z7038,Z1340,Z1340⟩,(R u53 Z2725 53),Z3882⟩,⟨⟨(R u4 Z564 4),(R (R Z5813 u107 107) u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1568,Z7432,Z1568,Z1568⟩,(R u57 Z2918 57),Z4505⟩,⟨⟨Z915,Z6146,Z915,Z915⟩,⟨(R u68 Z1862 68),(R Z7838 u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z3183,(R Z4977 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5201 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1177,Z6800,Z1177,Z1177⟩,(R u121 (R u117 Z2551 117) 121),Z3651⟩,⟨⟨Z334,(R Z5566 u112 112),Z334,Z334⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z7091 u110 110),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R u53 Z2759 53),(R Z4097 u79 79)⟩,⟨⟨(R u14 Z663 14),Z5853,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z7462,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,(R u57 Z2953 57),(R Z4665 u112 112)⟩,⟨⟨(R u4 Z978 4),Z6318,(R u4 Z978 4),(R u4 Z978 4)⟩,(R (R Z1974 u101 101) u110 110),Z3333,(R (R Z5038 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5281 u107 107),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1219 96),Z6850,(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2635,Z3780⟩,⟨⟨(R u68 Z372 68),Z5584,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1471 u13 13),Z7191,(R Z1471 u13 13),(R Z1471 u13 13)⟩,(R u53 Z2807 53),Z4175⟩,⟨⟨(R (R Z727 u13 13) u47 47),Z5962,(R (R Z727 u13 13) u47 47),(R (R Z727 u13 13) u47 47)⟩,⟨Z1744,(R Z7562 u110 110),Z1744,Z1744⟩,(R u57 Z3011 57),(R Z4905 u79 79)⟩,⟨⟨(R u68 Z1015 68),Z6486,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2056,Z3417,(R (R Z5055 u79 79) u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5339 u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1299,(R Z6913 u110 110),Z1299,Z1299⟩,Z2680,Z3854⟩,⟨⟨(R Z487 u78 78),Z5698,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1518,Z7255,Z1518,Z1518⟩,(R Z2883 u64 64),Z4300⟩,⟨⟨(R u65 Z854 65),Z6046,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1825 4),Z7735,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u128 Z3089 128),(R Z4935 u79 79)⟩,⟨⟨Z1090,Z6719,Z1090,Z1090⟩,(R (R u106 (R Z2185 u105 105) 106) u110 110),Z3498,Z5103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5180,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,Z6781,Z1129,Z1129⟩,Z2467,Z3591⟩,⟨⟨(R Z276 u78 78),(R Z5525 u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u91 Z1377 91),(R Z7049 u110 110),(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R u117 Z2738 117),Z3886⟩,⟨⟨(R u68 Z580 68),(R Z5840 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z7442,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,(R u121 Z2930 121),(R (R Z4593 u107 107) u112 112)⟩,⟨⟨Z930,Z6174,Z930,Z930⟩,Z1926,(R (R Z3209 u110 110) u125 125),(R Z4997 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5226 u107 107),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1181,Z6819,Z1181,Z1181⟩,Z2582,Z3694⟩,⟨⟨(R u4 Z341 4),(R Z5570 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1424 91),Z7118,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u53 Z2763 53),(R Z4105 u79 79)⟩,⟨⟨(R u14 Z667 14),Z5858,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z7475 u110 110),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R u121 Z2976 121),Z4676⟩,⟨⟨(R u4 Z986 4),(R Z6334 u110 110),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u103 Z2010 103),Z3351,(R Z5042 u79 79)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5296 u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1235,(R Z6874 u110 110),Z1235,Z1235⟩,Z2646,Z3793⟩,⟨⟨(R u68 Z379 68),(R Z5675 u107 107),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u77 Z1481 77),(R Z7198 u110 110),(R u77 Z1481 77),(R u77 Z1481 77)⟩,(R u53 Z2819 53),Z4198⟩,⟨⟨Z765,Z5982,Z765,Z765⟩,⟨(R u106 Z1755 106),(R Z7619 u110 110),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4914 u79 79) u112 112)⟩,⟨⟨(R u53 Z1032 53),Z6546,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u103 Z2062 103),Z3428,Z5061⟩⟩,⟨⟨⟨Z175,(R Z5387 u107 107),Z175,Z175⟩,⟨Z1313,Z6937,Z1313,Z1313⟩,Z2694,Z3861⟩,⟨⟨(R Z514 u27 27),Z5705,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u96 Z1528 96),(R Z7279 u110 110),(R u96 Z1528 96),(R u96 Z1528 96)⟩,Z2895,Z4373⟩,⟨⟨Z882,Z6066,Z882,Z882⟩,⟨(R u4 Z1833 4),(R Z7755 u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u128 Z3096 128),(R (R Z4945 u79 79) u112 112)⟩,⟨⟨Z1101,Z6733,Z1101,Z1101⟩,Z2198,Z3534,Z5112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5187,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1151,Z6785,Z1151,Z1151⟩,(R (R Z2477 u47 47) u64 64),Z3613⟩,⟨⟨Z281,Z5529,Z281,Z281⟩,⟨(R u91 Z1389 91),Z7072,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u117 Z2748 117),(R Z4056 u79 79)⟩,⟨⟨(R u68 Z587 68),(R Z5844 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1635 96),(R Z7449 u110 110),(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R u121 Z2938 121),(R Z4616 u107 107)⟩,⟨⟨(R u91 Z952 91),Z6210,(R u91 Z952 91),(R u91 Z952 91)⟩,Z1942,(R (R Z3235 u47 47) u64 64),(R (R Z5023 u79 79) u107 107)⟩⟩,⟨⟨⟨Z88,Z5232,Z88,Z88⟩,⟨(R Z1206 u32 32),(R Z6825 u110 110),(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2605,Z3756⟩,⟨⟨(R u4 Z351 4),Z5575,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1429 91),(R Z7133 u110 110),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u117 Z2783 117),(R Z4113 u79 79)⟩,⟨⟨(R u14 Z671 14),(R Z5865 u127 127),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u1 Z1666 1),(R Z7484 u110 110),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 (R u106 Z2980 106) 121),Z4704⟩,⟨⟨(R u68 Z999 68),(R Z6386 u110 110),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u111 (R u103 Z2021 103) 111),Z3357,(R Z5047 u79 79)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5307,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1270 121),Z6891,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2660,Z3806⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z5679 u107 107) u127 127),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1500,Z7229,Z1500,Z1500⟩,(R u117 Z2836 117),(R Z4228 u112 112)⟩,⟨⟨(R Z783 u32 32),Z6002,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1779,Z7673,Z1779,Z1779⟩,(R Z3074 u64 64),(R Z4919 u79 79)⟩,⟨⟨(R u117 Z1059 117),(R Z6638 u110 110),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R Z2082 u112 112),Z3458,Z5071⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5401 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1326,Z6973,Z1326,Z1326⟩,Z2707,Z3874⟩,⟨⟨(R u4 Z548 4),(R (R Z5800 u107 107) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1535,Z7414,Z1535,Z1535⟩,Z2901,Z4401⟩,⟨⟨Z890,(R Z6086 u110 110),Z890,Z890⟩,⟨(R u4 Z1838 4),Z7782,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4951 u79 79) u127 127)⟩,⟨⟨Z1113,Z6738,Z1113,Z1113⟩,Z2248,Z3546,Z5132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5192 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1162,(R Z6789 u110 110),Z1162,Z1162⟩,(R u57 (R u53 Z2518 53) 57),Z3641⟩,⟨⟨(R Z303 u39 39),(R Z5554 u107 107),(R Z303 u39 39),(R Z303 u39 39)⟩,⟨(R u91 Z1393 91),Z7077,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u53 Z2755 53),(R Z4068 u79 79)⟩,⟨⟨Z595,(R (R Z5849 u112 112) u127 127),Z595,Z595⟩,⟨(R u128 (R u96 Z1641 96) 128),Z7455,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R u57 Z2947 57),(R Z4656 u112 112)⟩,⟨⟨Z966,Z6302,Z966,Z966⟩,Z1966,(R u128 (R u96 Z3308 96) 128),(R (R Z5027 u79 79) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5251 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1212,Z6839,Z1212,Z1212⟩,Z2611,Z3762⟩,⟨⟨(R u68 Z365 68),(R Z5580 u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1439 96),(R Z7163 u110 110),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R u117 Z2787 117),(R (R Z4119 u79 79) u127 127)⟩,⟨⟨Z710,(R Z5870 u127 127),Z710,Z710⟩,⟨(R Z1734 u42 42),(R Z7518 u110 110),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u57 Z3000 57),Z4724⟩,⟨⟨(R u68 Z1008 68),Z6442,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2044,Z3382,(R Z5051 u79 79)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5333 u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6902,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2667,Z3828⟩,⟨⟨Z440,(R (R Z5692 u112 112) u127 127),Z440,Z440⟩,⟨(R u14 Z1508 14),Z7250,(R u14 Z1508 14),(R u14 Z1508 14)⟩,Z2859,Z4240⟩,⟨⟨(R u65 Z840 65),Z6022,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1803 103),Z7695,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u128 Z3083 128),(R (R Z4930 u79 79) u112 112)⟩,⟨⟨Z1070,(R Z6674 u110 110),Z1070,Z1070⟩,(R u106 Z2178 106),Z3488,Z5082⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5409,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1336,Z6999,Z1336,Z1336⟩,Z2716,Z3878⟩,⟨⟨(R u4 Z557 4),(R Z5808 u107 107),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1544,Z7425,Z1544,Z1544⟩,(R u128 Z2905 128),(R Z4487 u112 112)⟩,⟨⟨Z908,Z6122,Z908,Z908⟩,⟨(R u68 Z1854 68),(R Z7819 u110 110),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z3179 u64 64),(R Z4973 u79 79)⟩,⟨⟨Z1120,Z6743,Z1120,Z1120⟩,(R u106 Z2282 106),Z3551,(R Z5159 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19084 ok19084)
