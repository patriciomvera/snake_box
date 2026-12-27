import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s24820 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260711) (lf 155653) (lf 155653)) (node (lf 12148056227) (lf 1144050653250650140) (lf 12148056227) (lf 12148056227)) (node (lf 56630687948871) (lf 6493947545257412608012) (lf 56630687948871) (lf 56630687948871)) (lf 57731273252903)) (node (node (lf 1646745) (lf 3244383) (lf 1646745) (lf 1646745)) (node (lf 97318390292621) (lf 102266661453876) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 6493974571253223391252) (lf 114912724033677) (lf 114912724033677)) (lf 16175177901)) (node (node (lf 1812111379) (lf 11678048302) (lf 1812111379) (lf 1812111379)) (node (lf 3959840803) (lf 131955220676686) (lf 3959840803) (lf 3959840803)) (node (lf 1728707) (lf 1153043561135718432) (lf 1728707) (lf 1728707)) (lf 8121131061)) (node (node (lf 15944730714125) (lf 131950321729626) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559987) (lf 9372062999808240975958) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725718605901) (lf 1153043565162250332) (lf 68725718605901) (lf 68725718605901)) (lf 9445881521099197104318))) (node (node (node (lf 1335435) (lf 3359035) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 138550008840236) (lf 15503515811) (lf 15503515811)) (node (lf 5436416071) (lf 8191147079233580695564) (lf 5436416071) (lf 5436416071)) (lf 66527500755017)) (node (node (lf 1155085) (lf 3539307) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 9150548929844295155764) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232104501263) (lf 7674728321559367811092) (lf 52232104501263) (lf 52232104501263)) (lf 8523735087)) (node (node (lf 10182836929063844724740) (lf 13825515598) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025196665124454420) (lf 138553901154406) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118761350267028) (lf 8191201142220318539824) (lf 118761350267028) (lf 118761350267028)) (lf 2023655)) (node (node (lf 85837127663781805736280084) (lf 1144052852877934716) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 792710506875322380) (lf 68723570860061) (lf 68723570860061)) (lf 1576329145188302926) (lf 3383707))) (node (node (node (lf 319495) (lf 3260743) (lf 319495) (lf 319495)) (node (lf 12416524455) (lf 810743596478529582) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 5903624714399380570126) (lf 14564335817) (lf 14564335817)) (lf 136905372803273)) (node (node (lf 9961593089371192508422) (lf 3449251) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 131403519221927) (lf 918836584605384762) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125297862) (lf 6936696432321592819738) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13577312605488510992464)) (node (node (lf 3825410071) (lf 16643981319) (lf 3825410071) (lf 3825410071)) (node (lf 12819308711) (lf 9371909871923351961676) (lf 12819308711) (lf 12819308711)) (node (lf 122610110881943) (lf 1153024871048380472) (lf 122610110881943) (lf 122610110881943)) (lf 1024123)) (node (node (lf 12819062927) (lf 16912449564) (lf 12819062927) (lf 12819062927)) (node (lf 174826577149998) (lf 999895880944042032) (lf 174826577149998) (lf 174826577149998)) (lf 17248805081) (lf 3293455))) (node (node (node (lf 335897) (lf 3211609) (lf 335897) (lf 335897)) (node (lf 11745468587) (lf 9371864819434403758126) (lf 11745468587) (lf 11745468587)) (node (lf 927853687049044106) (lf 8191210130727875624974) (lf 927853687049044106) (lf 927853687049044106)) (lf 2056431)) (node (node (lf 3288604689) (lf 3539327) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672337) (lf 1144016568389943354) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595529) (lf 8191147090228696973344) (lf 132505178595529) (lf 132505178595529)) (lf 958563)) (node (node (lf 14563942553) (lf 113258758094926) (lf 14563942553) (lf 14563942553)) (node (lf 1107989973884518550) (lf 1117005965339344974) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1777879) (lf 8191291221909447508030) (lf 1777879) (lf 1777879)) (lf 1153060609606910140)) (node (node (lf 158331889221648) (lf 117653784674332) (lf 158331889221648) (lf 158331889221648)) (node (lf 14161600707) (lf 140750105632828) (lf 14161600707) (lf 14161600707)) (lf 999920078052524192) (lf 3244315)))) (node (node (node (node (lf 548875) (lf 3391789) (lf 548875) (lf 548875)) (node (lf 12148121765) (lf 9371729710346070769708) (lf 12148121765) (lf 12148121765)) (node (lf 118211393167559) (lf 6493974566855176880140) (lf 118211393167559) (lf 118211393167559)) (lf 131407277777095)) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 113261777895476) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 8117288049742616723476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16980484301)) (node (node (lf 10403094675) (lf 12080021509) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 14362034262) (lf 12148170915) (lf 12148170915)) (node (lf 14832836819) (lf 7674728330355460833316) (lf 14832836819) (lf 14832836819)) (lf 8121147479)) (node (node (lf 51129237069837) (lf 139647037456474) (lf 51129237069837) (lf 51129237069837)) (node (lf 105015911211163) (lf 1144040757645852762) (lf 105015911211163) (lf 105015911211163)) (lf 1567303803656044572) (lf 17249067249))) (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 927836087278747692) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 8191201122429109239820) (lf 5973286981) (lf 5973286981)) (lf 13282196222757367775272)) (node (node (lf 81000833945388945089052676) (lf 3441009) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941189349391) (lf 9372026952319524274228) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644899552838074382) (lf 8560226080294565445652) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16175194319)) (node (node (lf 810731505810817156) (lf 14362386518) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995733) (lf 139654083887216) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232775721043) (lf 7674728336952530599984) (lf 52232775721043) (lf 52232775721043)) (lf 13872496543863466164312)) (node (node (lf 10805797007) (lf 1080959575597105180) (lf 10805797007) (lf 10805797007)) (node (lf 68723570745373) (lf 140754333843470) (lf 68723570745373) (lf 68723570745373)) (lf 17114587343) (lf 3260681))) (node (node (node (lf 1368199) (lf 3457357) (lf 1368199) (lf 1368199)) (node (lf 15637749925) (lf 7896044228741662457902) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 8191029986742780477454) (lf 5302231115) (lf 5302231115)) (lf 893003)) (node (node (lf 11745222795) (lf 3391869) (lf 11745222795) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 927843783860142138) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092016033906830) (lf 8117360110635189665818) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141303419347153)) (node (node (lf 5972893717) (lf 17046741118) (lf 5972893717) (lf 5972893717)) (node (lf 16577405095) (lf 9298194953222417596492) (lf 16577405095) (lf 16577405095)) (node (lf 135804116066455) (lf 8117450201319434911804) (lf 135804116066455) (lf 135804116066455)) (lf 2072827)) (node (node (lf 14966513807) (lf 112156226453532) (lf 14966513807) (lf 14966513807)) (node (lf 12819325103) (lf 936849884207251512) (lf 12819325103) (lf 12819325103)) (lf 17248805025) (lf 3227925))) (node (node (node (lf 1187975) (lf 3342681) (lf 1187975) (lf 1187975)) (node (lf 11745452195) (lf 9298086850338686091310) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 1153035863346249742) (lf 44535388872717) (lf 44535388872717)) (lf 1663147)) (node (node (lf 10805715087) (lf 1105948) (lf 10805715087) (lf 10805715087)) (node (lf 132503030849705) (lf 9372080998813587701818) (lf 132503030849705) (lf 132503030849705)) (node (lf 14027432137) (lf 8191201133424225517600) (lf 14027432137) (lf 14027432137)) (lf 974931)) (node (node (lf 50031738724379) (lf 1144027563506122759) (lf 50031738724379) (lf 50031738724379)) (node (lf 1405189058262794264) (lf 9298239990318203011150) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 2040025) (lf 8191291225207982391364) (lf 2040025) (lf 2040025)) (lf 14093884496544902529118)) (node (node (lf 1319057) (lf 1135024762163740700) (lf 1319057) (lf 1319057)) (node (lf 1459205866317692932) (lf 5903597691702104670220) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1153042465383121056) (lf 3178785)))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 7896044227642150830124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 8191075021639542636556) (lf 127008023109831) (lf 127008023109831)) (lf 135805189808295)) (node (node (lf 10403029131) (lf 3457383) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577741) (lf 136351522422836) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 7674638249566820237332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584211047)) (node (node (lf 14161207443) (lf 1035926879268028468) (lf 14161207443) (lf 14161207443)) (node (lf 1466515) (lf 138552827412566) (lf 1466515) (lf 1466515)) (node (lf 14832787605) (lf 1153022670817132582) (lf 14832787605) (lf 14832787605)) (lf 17114800375)) (node (node (lf 51129505521685) (lf 1144046255673950320) (lf 51129505521685) (lf 51129505521685)) (node (lf 9224218816401005428890) (lf 1144050653250650202) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 16980353229) (lf 17249018097))) (node (node (node (lf 303109) (lf 3178821) (lf 303109) (lf 303109)) (node (lf 3288670245) (lf 9150548925446248644652) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 8191237151226128269324) (lf 7047159881) (lf 7047159881)) (lf 15638257833)) (node (node (lf 112711552868493) (lf 3359091) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637770743847) (lf 117660227125306) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405666967751) (lf 8560289130689348747284) (lf 131405666967751) (lf 131405666967751)) (lf 16040911023)) (node (node (lf 1252047977019793414) (lf 1089626) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 101716973625493) (lf 927853679464792140) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 8117504237917893689392) (lf 48934106488855) (lf 48934106488855)) (lf 141303956185273)) (node (node (lf 12819112087) (lf 927843783054671900) (lf 12819112087) (lf 12819112087)) (node (lf 139100905971885) (lf 846761398985261082) (lf 139100905971885) (lf 139100905971885)) (lf 14967038159) (lf 3195149))) (node (node (node (lf 598023) (lf 3490127) (lf 598023) (lf 598023)) (node (lf 1400875) (lf 11677679662) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 7674593210272011567118) (lf 6107553867) (lf 6107553867)) (lf 909355)) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 9371873833230728282170) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434513) (lf 8191210137324945391642) (lf 62127843434513) (lf 62127843434513)) (lf 141303419117745)) (node (node (lf 10268893333) (lf 112159112249420) (lf 10268893333) (lf 10268893333)) (node (lf 12819161239) (lf 9372081008709192351820) (lf 12819161239) (lf 12819161239)) (node (lf 9076798002144061472918) (lf 8560226102284798001212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14020088513050675347548)) (node (node (lf 999903581619568790) (lf 1135019264605519900) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 17114325167) (lf 1130512370738184252) (lf 17114325167) (lf 17114325167)) (lf 17248788689) (lf 3162391))) (node (node (node (lf 1187973) (lf 3473755) (lf 1187973) (lf 1187973)) (node (lf 12550758539) (lf 9150548926545760272430) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947140) (lf 1153043559927758862) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7584194637)) (node (node (lf 11879456909) (lf 11543085061) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026328744) (lf 126457528238156) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16174948553) (lf 8191246169420499304480) (lf 16174948553) (lf 16174948553)) (lf 679987)) (node (node (lf 10404369013426299748362) (lf 1035945570965700694) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 16711622825) (lf 1080981565830021206) (lf 16711622825) (lf 16711622825)) (node (lf 52233044189211) (lf 1153042464174211142) (lf 52233044189211) (lf 52233044189211)) (lf 115457101795695841518534718)) (node (node (lf 11476983971) (lf 138546787336220) (lf 11476983971) (lf 11476983971)) (node (lf 1614019) (lf 6493920523659648335884) (lf 1614019) (lf 1614019)) (lf 15906709701) (lf 3178789)))) (node (node (node (node (lf 1138823) (lf 3227961) (lf 1138823) (lf 1138823)) (node (lf 11745435815) (lf 117659287601196) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489772093574) (lf 6936768482219049484300) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1908841)) (node (node (lf 11476787339) (lf 3359083) (lf 11476787339) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 927840485325258804) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523139599) (lf 8117414150532183326740) (lf 44535523139599) (lf 44535523139599)) (lf 8523735143)) (node (node (lf 1220629) (lf 13690830853) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 16643981402) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564237461) (lf 1153043561538371622) (lf 14564237461) (lf 14564237461)) (lf 17114783975)) (node (node (lf 33537050976269) (lf 1144050653250650117) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504349) (lf 9372081023002843512934) (lf 33539064504349) (lf 33539064504349)) (lf 69825364451415) (lf 3260675))) (node (node (node (lf 1351813) (lf 3293509) (lf 1351813) (lf 1351813)) (node (lf 7046832169) (lf 9372026947921477763116) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 8191345237617185357836) (lf 15638012103) (lf 15638012103)) (lf 136904835915977)) (node (node (lf 918828891447050372) (lf 3252619) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943850287122169870) (lf 136351925076026) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609439695047) (lf 8191246163922941165590) (lf 122609439695047) (lf 122609439695047)) (lf 1974385)) (node (node (lf 1761431) (lf 16107217008) (lf 1761431) (lf 1761431)) (node (lf 828761849185206420) (lf 963882476483821644) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103367511432038389123694614) (lf 1153042462697816112) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1153058410315186360)) (node (node (lf 14966841505) (lf 737308) (lf 14966841505) (lf 14966841505)) (node (lf 138551150198956) (lf 846767996055027750) (lf 138551150198956) (lf 138551150198956)) (lf 14967087313) (lf 3162383))) (node (node (node (lf 598021) (lf 3342673) (lf 598021) (lf 598021)) (node (lf 3959808043) (lf 139649654702126) (lf 3959808043) (lf 3959808043)) (node (lf 13758980291) (lf 1153018271159943182) (lf 13758980291) (lf 13758980291)) (lf 1958125)) (node (node (lf 5435957263) (lf 3408255) (lf 5435957263) (lf 5435957263)) (node (lf 62125695688749) (lf 9298122885732774887482) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027448525) (lf 7674593220167616217120) (lf 14027448525) (lf 14027448525)) (lf 9445818464107209818288)) (node (node (lf 10805780629) (lf 1135019265209892940) (lf 10805780629) (lf 10805780629)) (node (lf 1107989974287270054) (lf 9298122896727891165262) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526426882073) (lf 1153042463503122492) (lf 66526426882073) (lf 66526426882073)) (lf 114852565098911132447113276)) (node (node (lf 1318945) (lf 1080977167783411740) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 990895278759051324) (lf 4765294659) (lf 4765294659)) (lf 14564335777) (lf 3293463))) (node (node (node (lf 1253521) (lf 3244381) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 1135002771931217966) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082885) (lf 6936669407425293664276) (lf 114912724082885) (lf 114912724082885)) (lf 7315497005)) (node (node (lf 14027202705) (lf 1035922481221517356) (lf 14027202705) (lf 14027202705)) (node (lf 1080961228892078224) (lf 139651667968076) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107619411) (lf 8191345248612301635616) (lf 6107619411) (lf 6107619411)) (lf 2023603)) (node (node (lf 18143888236565) (lf 1144031962022789206) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178124558541550665770) (lf 9298194958719975735382) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357895706) (lf 8560280156475442823248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 141304358887615)) (node (node (lf 10773096719422698307588) (lf 1135033558256893980) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1630279) (lf 8191020978444014092300) (lf 1630279) (lf 1630279)) (lf 129757942939812) (lf 3326245))))) (node (node (node (node (node (lf 155655) (lf 3309863) (lf 155655) (lf 155655)) (node (lf 99517413531813) (lf 1144052852273938460) (lf 99517413531813) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 6936669403027247153164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 108203214782563847118798918)) (node (node (lf 1646761) (lf 3277151) (lf 1646761) (lf 1646761)) (node (lf 103915460059301) (lf 7600896326860307644468) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301325) (lf 6936696429023057936404) (lf 121510062301325) (lf 121510062301325)) (lf 2072813)) (node (node (lf 5570207763) (lf 963865983540641797) (lf 5570207763) (lf 5570207763)) (node (lf 3959840787) (lf 136353267253326) (lf 3959840787) (lf 3959840787)) (node (lf 1728659) (lf 1153018272636338212) (lf 1728659) (lf 1728659)) (lf 8389566517)) (node (node (lf 33537051025429) (lf 131950455947354) (lf 33537051025429) (lf 33537051025429)) (node (lf 105016045559963) (lf 9372081014206750490710) (lf 105016045559963) (lf 105016045559963)) (lf 51133398229021) (lf 9408965512754617893054))) (node (node (node (lf 1597579) (lf 3391803) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 139649520484396) (lf 15503581351) (lf 15503581351)) (node (lf 5973286983) (lf 1153018271025725452) (lf 5973286983) (lf 5973286983)) (lf 66528037642313)) (node (node (lf 42333143965709) (lf 3285391) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488437388) (lf 1080962874132348980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465414) (lf 8117450179329202356244) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7449731119)) (node (node (lf 10182836931263069331460) (lf 13825064967) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 103916265447603) (lf 139653412798566) (lf 103916265447603) (lf 103916265447603)) (node (lf 120960373522580) (lf 1153024870511509552) (lf 120960373522580) (lf 120960373522580)) (lf 2023639)) (node (node (lf 85837127663781805736280076) (lf 11543085084) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33538661785629) (lf 846753702403866636) (lf 33538661785629) (lf 33538661785629)) (lf 14967038159) (lf 3178761))) (node (node (node (lf 581639) (lf 3342663) (lf 581639) (lf 581639)) (node (lf 15637749927) (lf 9371756733043346669614) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 7969660050658608447502) (lf 15638077641) (lf 15638077641)) (lf 136905372803241)) (node (node (lf 9961593105863866925062) (lf 3187075) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131403519221903) (lf 9298077849736501100602) (lf 131403519221903) (lf 131403519221903)) (node (lf 8191291231262545068174) (lf 8117288053041151606810) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13577312605488510992432)) (node (node (lf 5972893719) (lf 16912449541) (lf 5972893719) (lf 5972893719)) (node (lf 12819308695) (lf 1035940071327088716) (lf 12819308695) (lf 12819308695)) (node (lf 119311441649815) (lf 8191291218610912624696) (lf 119311441649815) (lf 119311441649815)) (lf 1040507)) (node (node (lf 14966546575) (lf 17046683676) (lf 14966546575) (lf 14966546575)) (node (lf 12819325103) (lf 140749300326448) (lf 12819325103) (lf 12819325103)) (lf 14967054497) (lf 3326223))) (node (node (node (lf 598041) (lf 3227993) (lf 598041) (lf 598041)) (node (lf 11611234467) (lf 7896134300734210031662) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 1153025967741452302) (lf 1679437) (lf 1679437)) (lf 1958091)) (node (node (lf 5436088337) (lf 229381) (lf 5436088337) (lf 5436088337)) (node (lf 97318524526761) (lf 9298239979323086733370) (lf 97318524526761) (lf 97318524526761)) (node (lf 16174948559) (lf 1153018272367902752) (lf 16174948559) (lf 16174948559)) (lf 958547)) (node (node (lf 14564139161) (lf 1035941172919189582) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 1135020364117262414) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 8191327250706466537534) (lf 16711885015) (lf 16711885015)) (lf 1153060609606779068)) (node (node (lf 158331889188880) (lf 1035945568885194780) (lf 158331889188880) (lf 158331889188880)) (node (lf 945866985711370435) (lf 140750105829436) (lf 945866985711370435) (lf 945866985711370435)) (lf 1153043565163249824) (lf 3277083)))) (node (node (node (node (lf 286739) (lf 3457325) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 98967589650476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007486189767) (lf 6936696424625011425292) (lf 127007486189767) (lf 127007486189767)) (lf 135805324288199)) (node (node (lf 1812045835) (lf 3359079) (lf 1812045835) (lf 1812045835)) (node (lf 130304007577765) (lf 117659824472116) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 8191075026037589147668) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16980484269)) (node (node (lf 12013707411) (lf 12080685108) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 126458199326806) (lf 12148170899) (lf 12148170899)) (node (lf 14564352197) (lf 1153043561404153892) (lf 14564352197) (lf 14564352197)) (lf 8523800679)) (node (node (lf 51131384569883) (lf 1080990363332509798) (lf 51131384569883) (lf 51131384569883)) (node (lf 9224227824150620029098) (lf 1135039055815114842) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1567320846287601692) (lf 141304224751857))) (node (node (node (lf 7158066364012550996100) (lf 3277119) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 9298086849239174463532) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 1153024868095590412) (lf 7047028805) (lf 7047028805)) (lf 13282196226605859799080)) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637904994343) (lf 9372080995515052818484) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300615) (lf 8191345242015231868948) (lf 114912858300615) (lf 114912858300615)) (lf 16175194287)) (node (node (lf 1237015) (lf 14362001415) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 138555109113976) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587207) (lf 8117450194722365145136) (lf 48934106587207) (lf 48934106587207)) (lf 13872496543863466164280)) (node (node (lf 12819112091) (lf 12080021532) (lf 12819112091) (lf 12819112091)) (node (lf 103916399665325) (lf 846758100450377748) (lf 103916399665325) (lf 103916399665325)) (lf 1827023) (lf 3293449))) (node (node (node (lf 1630343) (lf 3539277) (lf 1630343) (lf 1630343)) (node (lf 12416589993) (lf 112161863598126) (lf 12416589993) (lf 12416589993)) (node (lf 5167996995) (lf 1153003977508569102) (lf 5167996995) (lf 5167996995)) (lf 892971)) (node (node (lf 13892706443) (lf 3416479) (lf 13892706443) (lf 13892706443)) (node (lf 8781505959783715651750) (lf 8855364999165921312826) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 1153018271965249562) (lf 1712209) (lf 1712209)) (lf 141303419314385)) (node (node (lf 3825475609) (lf 17046757502) (lf 3825475609) (lf 3825475609)) (node (lf 16577405079) (lf 9371981929517390020684) (lf 16577405079) (lf 16577405079)) (node (lf 9076798002144061571270) (lf 1153029269363392572) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2089211)) (node (node (lf 14966841495) (lf 1035940071326973980) (lf 14966841495) (lf 14966841495)) (node (lf 140200551866543) (lf 855787289937690684) (lf 140200551866543) (lf 140200551866543)) (lf 14832836817) (lf 3277077))) (node (node (node (lf 1253511) (lf 3359067) (lf 1253511) (lf 1253511)) (node (lf 12550791339) (lf 9371873826633658515502) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140365) (lf 8191327224318187470862) (lf 51132727140365) (lf 51132727140365)) (lf 1126030764565676202)) (node (node (lf 11879456911) (lf 117656804573212) (lf 11879456911) (lf 11879456911)) (node (lf 132503030849681) (lf 113263388508236) (lf 132503030849681) (lf 132503030849681)) (node (lf 16174948557) (lf 1153024869437767712) (lf 16174948557) (lf 16174948557)) (lf 974899)) (node (node (lf 10404368996933625331722) (lf 1144027564110495822) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12416622761) (lf 9372026966613175435342) (lf 12416622761) (lf 12416622761)) (node (lf 1777817) (lf 8191345268403510935620) (lf 1777817) (lf 1777817)) (lf 14093884496544902529086)) (node (node (lf 1335331) (lf 1144031961552699420) (lf 1335331) (lf 1335331)) (node (lf 1459208065542299652) (lf 7674485122781442850828) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 843875) (lf 3211553)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 10847144904496058220550) (lf 9371783753541599313964) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7896134315035445444742) (lf 8560009903114404757516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1108016365787996358)) (node (node (lf 11476770955) (lf 3211625) (lf 11476770955) (lf 11476770955)) (node (lf 103915460010125) (lf 138550545711156) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 8117360107336654782484) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523751535)) (node (node (lf 12013756563) (lf 12482723845) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 139652339056726) (lf 12550824099) (lf 12550824099)) (node (lf 14161584277) (lf 1153024869840420902) (lf 14161584277) (lf 14161584277)) (lf 16712130791)) (node (node (lf 33537319477261) (lf 1144046255204073479) (lf 33537319477261) (lf 33537319477261)) (node (lf 9224227823600260169882) (lf 1144052852273938522) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16980353229) (lf 1157564759124410608))) (node (node (node (lf 565253) (lf 3195205) (lf 565253) (lf 565253)) (node (lf 3825541157) (lf 9371909854331165917228) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 8191246158425383026700) (lf 13490512069) (lf 13490512069)) (lf 136905372803303)) (node (node (lf 774698310208405636) (lf 3391859) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770711055) (lf 12482986042) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 1153043560330412052) (lf 114912858267791) (lf 114912858267791)) (lf 17114718415)) (node (node (lf 1252047976952643590) (lf 737287) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 103915996881045) (lf 8855365009061525962828) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641372183) (lf 1153035865627951152) (lf 52232641372183) (lf 52232641372183)) (lf 141303956054201)) (node (node (lf 14966595735) (lf 13690830876) (lf 14966595735) (lf 14966595735)) (node (lf 103916332548268) (lf 846764697520144416) (lf 103916332548268) (lf 103916332548268)) (lf 17114587351) (lf 3244301))) (node (node (node (lf 139269) (lf 3178833) (lf 139269) (lf 139269)) (node (lf 3154485291) (lf 131953073193006) (lf 3154485291) (lf 3154485291)) (node (lf 6107521091) (lf 8191102044336818536462) (lf 6107521091) (lf 6107521091)) (lf 811051)) (node (node (lf 1140973581) (lf 3539325) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 963872580879171642) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 8191345245313766752282) (lf 62127843418129) (lf 62127843418129)) (lf 9445818464107210014928)) (node (node (lf 10805780631) (lf 1035940073407561804) (lf 10805780631) (lf 10805780631)) (node (lf 16577454231) (lf 8486466157483194499150) (lf 16577454231) (lf 16577454231)) (node (lf 9076798001593970114710) (lf 1153035866433257532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050675347516)) (node (node (lf 999903581619568782) (lf 1144026463994478620) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 2089151) (lf 936852083230507068) (lf 2089151) (lf 2089151)) (lf 14832771233) (lf 3211543))) (node (node (node (lf 1253509) (lf 3490139) (lf 1253509) (lf 1253509)) (node (lf 1417261) (lf 9371909855430677545006) (lf 1417261) (lf 1417261)) (node (lf 100344827885064449117683724) (lf 1153049057485979662) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7584194605)) (node (node (lf 14026940557) (lf 11543814188) (lf 14026940557) (lf 14026940557)) (node (lf 8855234388183685070992) (lf 131955086458956) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948497) (lf 8117504229121800667168) (lf 16174948497) (lf 16174948497)) (lf 111830139851395718072385586)) (node (node (lf 12550627475) (lf 1080981567373705302) (lf 12550627475) (lf 12550627475)) (node (lf 16711622809) (lf 1117010363385856086) (lf 16711622809) (lf 16711622809)) (node (lf 51133398212635) (lf 1153043563685855302) (lf 51133398212635) (lf 51133398212635)) (lf 141304358953199)) (node (node (lf 801734203301724323) (lf 139646433181724) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13758963909) (lf 6936642381429482881036) (lf 13758963909) (lf 13758963909)) (lf 15637979301) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 11543461932) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489704943750) (lf 7231916387398939181068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 66528037642343)) (node (node (lf 13624270987) (lf 3391851) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 8855364995867386429492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784583) (lf 8191201126827155750932) (lf 52232238784583) (lf 52232238784583)) (lf 7449927759)) (node (node (lf 29139004497941) (lf 13691297868) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538930286613) (lf 16912449626) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832672917) (lf 8191183127821809025072) (lf 14832672917) (lf 14832672917)) (lf 17114783959)) (node (node (lf 51129237020685) (lf 1144050653720461432) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860085) (lf 9372081028500401651824) (lf 68723570860085) (lf 68723570860085)) (lf 69825364451407) (lf 3293443))) (node (node (node (lf 1613957) (lf 3342661) (lf 1613957) (lf 1613957)) (node (lf 7046897705) (lf 9372062976718496792620) (lf 7046897705) (lf 7046897705)) (node (lf 14027399365) (lf 8560280119092047478796) (lf 14027399365) (lf 14027399365)) (lf 16712081641)) (node (node (lf 918828891648401540) (lf 3375481) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524510375) (lf 138550948364346) (lf 97318524510375) (lf 97318524510375)) (node (lf 113813078204559) (lf 8191291199919214952470) (lf 113813078204559) (lf 113813078204559)) (lf 62129856716849)) (node (node (lf 1253401) (lf 16107233392) (lf 1253401) (lf 1253401)) (node (lf 846776247694688404) (lf 8486466156383682871372) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122610110882003) (lf 1153043562209460272) (lf 122610110882003) (lf 122610110882003)) (lf 1153058410315055288)) (node (node (lf 10403111055) (lf 15435874332) (lf 10403111055) (lf 10403111055)) (node (lf 138551150149804) (lf 1130506871703568422) (lf 138551150149804) (lf 138551150149804)) (lf 17248805085) (lf 3211535))) (node (node (node (lf 204817) (lf 3424599) (lf 204817) (lf 204817)) (node (lf 3154468875) (lf 918829987535618094) (lf 3154468875) (lf 3154468875)) (node (lf 13758980235) (lf 1153022669206519822) (lf 13758980235) (lf 13758980235)) (lf 2056429)) (node (node (lf 2214731789) (lf 3441023) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688745) (lf 9371909862027747311674) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178595533) (lf 6936768493214165762080) (lf 132505178595533) (lf 132505178595533)) (lf 9445818464106941382832)) (node (node (lf 12416393365) (lf 963883578881130574) (lf 12416393365) (lf 12416393365)) (node (lf 1107989974287270038) (lf 9371909873022863589454) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1549287205854838808) (lf 8560289152679581302844) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 141304224653501)) (node (node (lf 1297054836503805968) (lf 1117005965339246620) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13356277955) (lf 999902478013808700) (lf 13356277955) (lf 13356277955)) (lf 17248755873) (lf 3326231))) (node (node (node (lf 1384593) (lf 3277149) (lf 1384593) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 1144009971320176686) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 8117261028144852451348) (lf 114912724082829) (lf 114912724082829)) (lf 1974509)) (node (node (lf 7674638256168252850316) (lf 1080958477495304236) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1466419) (lf 117661569302606) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 8560280130087163756576) (lf 6107586627) (lf 6107586627)) (lf 1728691)) (node (node (lf 18143888236557) (lf 1144031961552699399) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124558541550665754) (lf 9371981935014948159574) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584816600607743361050) (lf 1153043564356943952) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 9445881521099734106334)) (node (node (lf 10773132748219717271556) (lf 1135039055815114780) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 56630151028807) (lf 8559955859918876213260) (lf 56630151028807) (lf 56630151028807)) (lf 15570862244) (lf 3162407))))) (node (node (node (node (node (lf 155659) (lf 3326247) (lf 155659) (lf 155659)) (node (lf 11611218085) (lf 95669054717996) (lf 11611218085) (lf 11611218085)) (node (lf 98531217785703672605851654) (lf 8117261023746805940236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 108203214782563847118798886)) (node (node (lf 7379454317793767374980) (lf 3318163) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460059277) (lf 7896044232040197341236) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323533) (lf 7305631310497920057364) (lf 130306155323533) (lf 130306155323533)) (lf 1941709)) (node (node (lf 1812127763) (lf 963865983540641799) (lf 1812127763) (lf 1812127763)) (node (lf 1482931) (lf 138552290541646) (lf 1482931) (lf 1482931)) (node (lf 14430134467) (lf 6936804524210208047140) (lf 14430134467) (lf 14430134467)) (lf 8523817079)) (node (node (lf 51129237069845) (lf 136348368306266) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399648923) (lf 1080990361923141722) (lf 103916399648923) (lf 103916399648923)) (lf 68725718605853) (lf 17249067261))) (node (node (node (lf 1335443) (lf 3473723) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 8855355984270085161004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 7674692288364302270476) (lf 7047028807) (lf 7047028807)) (lf 66528037642281)) (node (node (lf 42334217805837) (lf 3375473) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 1116991671688183860) (lf 1433647) (lf 1433647)) (node (lf 100949364581849158054887438) (lf 8117504222524730900500) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 16175194343)) (node (node (lf 12147925139) (lf 13825531982) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740181) (lf 136355548954736) (lf 101716973740181) (lf 101716973740181)) (node (lf 120960776175764) (lf 8191210149419573297200) (lf 120960776175764) (lf 120960776175764)) (lf 2039929)) (node (node (lf 85837127663780156267462668) (lf 1080958476085461020) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570810925) (lf 846754801915494414) (lf 68723570810925) (lf 68723570810925)) (lf 17114587351) (lf 3211529))) (node (node (node (lf 1171591) (lf 3375437) (lf 1171591) (lf 1171591)) (node (lf 11879653541) (lf 102266258800686) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 8559955861018387841038) (lf 15638143177) (lf 15638143177)) (lf 9150666052579047833768)) (node (node (lf 11745239183) (lf 3219847) (lf 11745239183) (lf 11745239183)) (node (lf 105015105904783) (lf 9371864826031473524794) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125297806) (lf 8191075029336124031002) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13577312605488510795824)) (node (node (lf 2214797333) (lf 16912523388) (lf 2214797333) (lf 2214797333)) (node (lf 16577454265) (lf 1080976068271882316) (lf 16577454265) (lf 16577454265)) (node (lf 135804250415255) (lf 8560289150480558047288) (lf 135804250415255) (lf 135804250415255)) (lf 1007707)) (node (node (lf 14966841499) (lf 927853678659469340) (lf 14966841499) (lf 14966841499)) (node (lf 1564859) (lf 140754334122032) (lf 1564859) (lf 1564859)) (lf 17248805073) (lf 3178773))) (node (node (node (lf 598057) (lf 3277145) (lf 598057) (lf 598057)) (node (lf 12550774955) (lf 8486430111093989425198) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140427) (lf 8191246159524894654478) (lf 51132727140427) (lf 51132727140427)) (lf 1958059)) (node (node (lf 5436219409) (lf 1089564) (lf 5436219409) (lf 5436219409)) (node (lf 97318524526737) (lf 9372026955618059157562) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027448465) (lf 7674692299359418548256) (lf 14027448465) (lf 14027448465)) (lf 958515)) (node (node (lf 7969822190145161576596) (lf 1144027563506122757) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1405154423310975000) (lf 1144027563506221134) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 16711885015) (lf 8191345265104976052286) (lf 16711885015) (lf 16711885015)) (lf 1139548160517701820)) (node (node (lf 1297054836503805968) (lf 1080981565829988380) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1613893) (lf 140754334220348) (lf 1613893) (lf 1613893)) (lf 1153043565163184288) (lf 3490077)))) (node (node (node (node (lf 548883) (lf 3522861) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 810742496966901804) (lf 1368103) (lf 1368103)) (node (lf 118211393151171) (lf 7674566187574735667212) (lf 118211393151171) (lf 118211393151171)) (lf 128108608413863)) (node (node (lf 1812062219) (lf 3408231) (lf 1812062219) (lf 1812062219)) (node (lf 103915728511117) (lf 12080332852) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707800064226900869260) (lf 8560009907512451268628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906480301)) (node (node (lf 14161191059) (lf 12080701492) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 131955757547606) (lf 1532083) (lf 1532083)) (node (lf 14564352149) (lf 8191147093527231856678) (lf 14564352149) (lf 14564352149)) (lf 8523800663)) (node (node (lf 18143888187405) (lf 1135039056553410672) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029082) (lf 1144046255204073562) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1810637) (lf 17249050873))) (node (node (node (lf 106501) (lf 3350935) (lf 106501) (lf 106501)) (node (lf 3825541159) (lf 963864884297777196) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 8191210129628363997196) (lf 5973352521) (lf 5973352521)) (lf 16175145191)) (node (node (lf 81000834017453136398098436) (lf 3482023) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941189316623) (lf 112162668904506) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 8560280123490093989908) (lf 114912858300559) (lf 114912858300559)) (lf 17114718439)) (node (node (lf 1252013892092182534) (lf 14362402902) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 103916265447589) (lf 139654620758136) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775721031) (lf 1153029268558086192) (lf 52232775721031) (lf 52232775721031)) (lf 136905775456441)) (node (node (lf 14966595739) (lf 927840484519739420) (lf 14966595739) (lf 14966595739)) (node (lf 139100906021045) (lf 936830092997951508) (lf 139100906021045) (lf 139100906021045)) (lf 2089183) (lf 3326217))) (node (node (node (lf 204807) (lf 3440975) (lf 204807) (lf 204807)) (node (lf 15637815465) (lf 113261375242286) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 7674566188674247294990) (lf 6107537483) (lf 6107537483)) (lf 909411)) (node (node (lf 13892968591) (lf 3441021) (lf 13892968591) (lf 13892968591)) (node (lf 8781505959783715651726) (lf 9150512904345811009594) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434573) (lf 8191201130125690634266) (lf 62127843434573) (lf 62127843434573)) (lf 141303419314353)) (node (node (lf 5972959257) (lf 927853682350473292) (lf 5972959257) (lf 5972959257)) (node (lf 12819259543) (lf 9372026965513663807564) (lf 12819259543) (lf 12819259543)) (node (lf 8191327264458147414166) (lf 1153030368875036732) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056379)) (node (node (lf 855771900466610318) (lf 1080976068271767580) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 17114325179) (lf 882808887701962812) (lf 17114325179) (lf 17114325179)) (lf 17248788697) (lf 3293461))) (node (node (node (lf 1384583) (lf 3391835) (lf 1384583) (lf 1384583)) (node (lf 11745452171) (lf 963865983809404974) (lf 11745452171) (lf 11745452171)) (node (lf 51132458639373) (lf 1153040261392826382) (lf 51132458639373) (lf 51132458639373)) (lf 1941613)) (node (node (lf 14026940559) (lf 6040027141) (lf 14026940559) (lf 14026940559)) (node (lf 132503030833297) (lf 117661435084876) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027432081) (lf 7674701306558673305632) (lf 14027432081) (lf 14027432081)) (lf 811091)) (node (node (lf 10404369013426366930962) (lf 117656670388310) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12416622745) (lf 9372062995410194464846) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 1153035867104346182) (lf 16711885001) (lf 16711885001)) (lf 14093884496544902398014)) (node (node (lf 2617548835) (lf 131948912263196) (lf 2617548835) (lf 2617548835)) (node (lf 13758931139) (lf 5682263784414951669772) (lf 13758931139) (lf 13758931139)) (lf 811075) (lf 3244321)))) (node (node (node (node (lf 1335429) (lf 3178809) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 112161729380396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486430125394151096454) (lf 1153009474932572172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1108016365787996326)) (node (node (lf 13624254603) (lf 3309929) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 139650057355316) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 8191147083631627206676) (lf 1695823) (lf 1695823)) (lf 7584211023)) (node (node (lf 14161240211) (lf 12483338298) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 15435874394) (lf 12550824083) (lf 12550824083)) (node (lf 14832836805) (lf 8191210143922015158310) (lf 14832836805) (lf 14832836805)) (lf 16712130775)) (node (node (lf 51129505521677) (lf 1144046255808168048) (lf 51129505521677) (lf 51129505521677)) (node (lf 1548349) (lf 9372026979807314968678) (lf 1548349) (lf 1548349)) (lf 1826911) (lf 3162371))) (node (node (node (lf 1155205) (lf 3227973) (lf 1155205) (lf 1155205)) (node (lf 7046766629) (lf 1035922479141044268) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 8117504218126684389388) (lf 14027399367) (lf 14027399367)) (lf 132506789404873)) (node (node (lf 918813498284261508) (lf 3424627) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943850287122169894) (lf 126456320278586) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609573945487) (lf 1153018271696814102) (lf 122609573945487) (lf 122609573945487)) (lf 17114718383)) (node (node (lf 1253527) (lf 1106010) (lf 1253527) (lf 1253527)) (node (lf 846777897163571364) (lf 9298086866831360507980) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 103367511432038939215151174) (lf 1153040263674527792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136904835801273)) (node (node (lf 12819112079) (lf 13825064988) (lf 12819112079) (lf 12819112079)) (node (lf 1135011022429913260) (lf 846766896543399972) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 17114587343) (lf 3260685))) (node (node (node (lf 204805) (lf 3244369) (lf 204805) (lf 204805)) (node (lf 3959791659) (lf 136351119769646) (lf 3959791659) (lf 3959791659)) (node (lf 6107521035) (lf 1153012773601722382) (lf 6107521035) (lf 6107521035)) (lf 614443)) (node (node (lf 2214731791) (lf 3359103) (lf 2214731791) (lf 2214731791)) (node (lf 26941189365801) (lf 8855401027962940342330) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396576851988690042896) (lf 1153042461221421082) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 9445818464107210014896)) (node (node (lf 12416393367) (lf 1080976069681348684) (lf 12416393367) (lf 12416393367)) (node (lf 16577257623) (lf 8855401038958056620110) (lf 16577257623) (lf 16577257623)) (node (lf 1777753) (lf 1153040264479834172) (lf 1777753) (lf 1777753)) (lf 14020088513050675216444)) (node (node (lf 999903581619536014) (lf 963883575726948380) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 17114325167) (lf 972880880249536572) (lf 17114325167) (lf 17114325167)) (lf 17248788641) (lf 3227927))) (node (node (node (lf 1384581) (lf 3539291) (lf 1384581) (lf 1384581)) (node (lf 26941055082509) (lf 1035923578652672046) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 7969669061156398088212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8389501005)) (node (node (lf 11879587985) (lf 11543830572) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 136353133035596) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8855378520966094717072) (lf 8191291205416773091360) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2056439)) (node (node (lf 12550627467) (lf 1117010364258517078) (lf 12550627467) (lf 12550627467)) (node (lf 1116994424494424216) (lf 1135024762163773526) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 104576584825608357357961290) (lf 8191327260602071187536) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 141304358953183)) (node (node (lf 1351717) (lf 1080990361923141660) (lf 1351717) (lf 1351717)) (node (lf 13758963909) (lf 7674512144379207122956) (lf 13758963909) (lf 13758963909)) (lf 15839592644) (lf 3260709)))) (node (node (node (node (lf 1597575) (lf 3309881) (lf 1597575) (lf 1597575)) (node (lf 15503532199) (lf 131952938975276) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 7674638245168773726220) (lf 1646665) (lf 1646665)) (lf 62129454243913)) (node (node (lf 11476885643) (lf 3457387) (lf 11476885643) (lf 11476885643)) (node (lf 8707655931444491223180) (lf 9371873829932193398836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523106831) (lf 1153024868632461332) (lf 44535523106831) (lf 44535523106831)) (lf 7449927727)) (node (node (lf 83417800140907063963435012) (lf 13691314252) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 17046683738) (lf 31339638464533) (lf 31339638464533)) (node (lf 120960776290500) (lf 1153022671488221232) (lf 120960776290500) (lf 120960776290500)) (lf 2089207)) (node (node (lf 51131384569877) (lf 1144052852273938437) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064438813) (lf 9372081032898448162936) (lf 33539064438813) (lf 33539064438813)) (lf 69825364418639) (lf 3416479))) (node (node (node (lf 122887) (lf 3162439) (lf 122887) (lf 122887)) (node (lf 11342766245) (lf 9372080991117006307372) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 1153042460281896972) (lf 14564270277) (lf 14564270277)) (lf 16712016073)) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 97318524510351) (lf 139650460008506) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439662223) (lf 1153042460952985622) (lf 122609439662223) (lf 122609439662223)) (lf 62129722695761)) (node (node (lf 1677910037) (lf 16643981317) (lf 1677910037) (lf 1677910037)) (node (lf 12819308723) (lf 9150548943038434689100) (lf 12819308723) (lf 12819308723)) (node (lf 119311441748119) (lf 1153049059767681072) (lf 119311441748119) (lf 119311441748119)) (lf 1121531562716496056)) (node (node (lf 12819062935) (lf 16107044892) (lf 12819062935) (lf 12819062935)) (node (lf 1564735) (lf 936839988602601510) (lf 1564735) (lf 1564735)) (lf 14967087265) (lf 3244303))) (node (node (node (lf 335889) (lf 3473751) (lf 335889) (lf 335889)) (node (lf 3959775267) (lf 9150503890549486485550) (lf 3959775267) (lf 3959775267)) (node (lf 13893198019) (lf 8560136005003482988558) (lf 13893198019) (lf 13893198019)) (lf 1941707)) (node (node (lf 3288473613) (lf 3473791) (lf 3288473613) (lf 3288473613)) (node (lf 62125695688721) (lf 1080966172667232314) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912858316945) (lf 7674638256163890004000) (lf 114912858316945) (lf 114912858316945)) (lf 9445818463007429755056)) (node (node (lf 14563877013) (lf 963883579015348302) (lf 14563877013) (lf 14563877013)) (node (lf 1107986675349635222) (lf 1035941170838716494) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12691900403601495359512) (lf 1153043563014766652) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 141304224522429)) (node (node (lf 1297054836503805968) (lf 1135020364117164060) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13624713411) (lf 1044938474623098940) (lf 13624713411) (lf 13624713411)) (lf 17248690337) (lf 3162395))) (node (node (node (lf 1646737) (lf 3342685) (lf 1646737) (lf 1646737)) (node (lf 97318390292645) (lf 8855473078959908634670) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 8191048004439824875540) (lf 112713566560397) (lf 112713566560397)) (lf 16980517101)) (node (node (lf 1204243) (lf 11677319173) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 13825163342) (lf 3959857203) (lf 3959857203)) (node (lf 6107586579) (lf 1153042461624074272) (lf 6107586579) (lf 6107586579)) (lf 137455463973042)) (node (node (lf 33537319477275) (lf 1144031962157006934) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550600218) (lf 9372026971011221946454) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825607806998102042) (lf 1153042465382170712) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 9445881521099734106302)) (node (node (lf 99517413499043) (lf 1144046255204073500) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 1153002877862707212) (lf 56630687899719) (lf 56630687899719)) (lf 15839297700) (lf 3211559))))) (node (node (node (node (node (lf 286731) (lf 3375405) (lf 286731) (lf 286731)) (node (lf 12148088997) (lf 783720899202629676) (lf 12148088997) (lf 12148088997)) (node (lf 98531217821732469624815622) (lf 8191048000041778364428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 108203214782563297027211302)) (node (node (lf 1138699) (lf 3342687) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 112162266251316) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886822541) (lf 7674566191972782178324) (lf 130305886822541) (lf 130305886822541)) (lf 1941677)) (node (node (lf 10134659219) (lf 95666572050478) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 139651802185806) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 1153024869706203172) (lf 14430134419) (lf 14430134419)) (lf 8121147495)) (node (node (lf 33537051025421) (lf 139646903238746) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399583387) (lf 1117019159478976602) (lf 103916399583387) (lf 103916399583387)) (lf 68725718491165) (lf 17249067257))) (node (node (node (lf 1597587) (lf 3506491) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 9150503889449974857772) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 8117414146134136815628) (lf 5436416069) (lf 5436416069)) (lf 13282160193960348811304)) (node (node (lf 80999653353768227677749252) (lf 3408241) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189349415) (lf 9371981916323250487348) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 8191291198819703324692) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114734831)) (node (node (lf 12147957909) (lf 14362001413) (lf 12147957909) (lf 12147957909)) (node (lf 103915996995749) (lf 138554572243056) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 1153025970023153712) (lf 1761367) (lf 1761367)) (lf 66527500640313)) (node (node (lf 10805797015) (lf 11677319196) (lf 10805797015) (lf 10805797015)) (node (lf 68723570810909) (lf 936826794463068174) (lf 68723570810909) (lf 68723570810909)) (lf 1827031) (lf 3227913))) (node (node (node (lf 1237127) (lf 3391821) (lf 1237127) (lf 1237127)) (node (lf 12416524453) (lf 7600896323561772761134) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 1153002877996924942) (lf 1663051) (lf 1663051)) (lf 909421)) (node (node (lf 13892722831) (lf 3375485) (lf 13892722831) (lf 13892722831)) (node (lf 131404458745999) (lf 7896134307331279798330) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125265038) (lf 1153009475872096282) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303419363505)) (node (node (lf 3825410069) (lf 16912539772) (lf 3825410069) (lf 3825410069)) (node (lf 12416508055) (lf 1117004865827717196) (lf 12416508055) (lf 12416508055)) (node (lf 118211661586583) (lf 1153025970828460092) (lf 118211661586583) (lf 118211661586583)) (lf 1007675)) (node (node (lf 12819030159) (lf 963882476215304220) (lf 12819030159) (lf 12819030159)) (node (lf 17114325179) (lf 846777891659677752) (lf 17114325179) (lf 17114325179)) (lf 14966988961) (lf 3195157))) (node (node (node (lf 79791760605869320014184452) (lf 3293529) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 9150512897748741242926) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140421) (lf 1153030365788028942) (lf 51132727140421) (lf 51132727140421)) (lf 2056395)) (node (node (lf 9731956877) (lf 229383) (lf 9731956877) (lf 9731956877)) (node (lf 132503030849709) (lf 9372062984415078187066) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595473) (lf 8117414157129253093408) (lf 132505178595473) (lf 132505178595473)) (lf 974947)) (node (node (lf 1269787) (lf 1144027563976278094) (lf 1269787) (lf 1269787)) (node (lf 11511308765289616048152) (lf 9371981930616901648462) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1777865) (lf 1153043563148984382) (lf 1777865) (lf 1777865)) (lf 2089087)) (node (node (lf 1319065) (lf 1117010363385823260) (lf 1319065) (lf 1319065)) (node (lf 11953832472922519257092) (lf 936853182742134846) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1153043564894748832) (lf 3522845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846892702916925472774) (lf 102266124582956) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127007486173379) (lf 8117288045344570212364) (lf 127007486173379) (lf 127007486173379)) (lf 131407143297191)) (node (node (lf 9597722763) (lf 3424615) (lf 9597722763) (lf 9597722763)) (node (lf 130304812916909) (lf 131953475846196) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898132620) (lf 1153009475469443092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1957999)) (node (node (lf 10403111059) (lf 98965106933812) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 136353804124246) (lf 1466531) (lf 1466531)) (node (lf 14832787653) (lf 1153018272770555942) (lf 14832787653) (lf 14832787653)) (lf 7986798679)) (node (node (lf 33537319477269) (lf 1144046255204073477) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227824150619963546) (lf 1135043453861691482) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 2072797) (lf 17249050865))) (node (node (node (lf 172037) (lf 3547567) (lf 172037) (lf 172037)) (node (lf 7046766631) (lf 8486466138791496826924) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 8117450174931155845132) (lf 7047094345) (lf 7047094345)) (lf 16712016103)) (node (node (lf 112711552835723) (lf 3539313) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637904994319) (lf 113262180548666) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609573945543) (lf 1153042460818767892) (lf 122609573945543) (lf 122609573945543)) (lf 16040911055)) (node (node (lf 10256777027746147745798) (lf 737285) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916265447573) (lf 139654889193596) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775720983) (lf 1153030368069730352) (lf 52232775720983) (lf 52232775720983)) (lf 141303956185305)) (node (node (lf 10805764239) (lf 12482723868) (lf 10805764239) (lf 10805764239)) (node (lf 139100906021037) (lf 846759199962005526) (lf 139100906021037) (lf 139100906021037)) (lf 140202699579599) (lf 3178765))) (node (node (node (lf 335879) (lf 3457359) (lf 335879) (lf 335879)) (node (lf 15637881001) (lf 117659421818926) (lf 15637881001) (lf 15637881001)) (node (lf 5167996939) (lf 8560009904213916385294) (lf 5167996939) (lf 5167996939)) (lf 909387)) (node (node (lf 7600842263877932630150) (lf 3473789) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715618958) (lf 9298086856935755857978) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434569) (lf 1153024869035114522) (lf 62127843434569) (lf 62127843434569)) (lf 132506789224625)) (node (node (lf 5973155865) (lf 963882479369502796) (lf 5973155865) (lf 5973155865)) (node (lf 12013854871) (lf 9298276018015710412876) (lf 12013854871) (lf 12013854871)) (node (lf 9076798002144061571222) (lf 8117504244514963456060) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2072701)) (node (node (lf 999887088542466190) (lf 1117004865827602460) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1564847) (lf 891816086956720188) (lf 1564847) (lf 1564847)) (lf 14832836769) (lf 3326229))) (node (node (node (lf 1646727) (lf 3440987) (lf 1646727) (lf 1646727)) (node (lf 12550758563) (lf 8486466139891008454702) (lf 12550758563) (lf 12550758563)) (node (lf 59929625468941) (lf 8560280120191559106574) (lf 59929625468941) (lf 59929625468941)) (lf 8389533805)) (node (node (lf 10805715085) (lf 139646903238684) (lf 10805715085) (lf 10805715085)) (node (lf 797232803100295312) (lf 13690945612) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178579089) (lf 8191237162221244547104) (lf 132505178579089) (lf 132505178579089)) (lf 811059)) (node (node (lf 10404369013426366930954) (lf 117656804606038) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16711622837) (lf 9372081009808703979598) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 8191327255104513048646) (lf 16711884953) (lf 16711884953)) (lf 14093884496544365527102)) (node (node (lf 11208532131) (lf 136347495645212) (lf 11208532131) (lf 11208532131)) (node (lf 13758931139) (lf 5903624713299868942348) (lf 13758931139) (lf 13758931139)) (lf 811043) (lf 3277089)))) (node (node (node (node (lf 1597573) (lf 3211577) (lf 1597573) (lf 1597573)) (node (lf 11342766243) (lf 113261241024556) (lf 11342766243) (lf 11342766243)) (node (lf 8486466154191170060422) (lf 7674584201973245181964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1108016365720617126)) (node (node (lf 10403045515) (lf 3342697) (lf 10403045515) (lf 10403045515)) (node (lf 130304812884109) (lf 918833286070501428) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523139655) (lf 1153018271562596372) (lf 44535523139655) (lf 44535523139655)) (lf 7584210991)) (node (node (lf 7748434236364146507923) (lf 12483354682) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 16107044954) (lf 1482805) (lf 1482805)) (node (lf 14832836757) (lf 1153025969352065062) (lf 14832836757) (lf 14832836757)) (lf 2040055)) (node (node (lf 51131384602653) (lf 1135043454465704056) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064504365) (lf 9372063008604333998182) (lf 33539064504365) (lf 33539064504365)) (lf 52232909938767) (lf 3195139))) (node (node (node (lf 1220741) (lf 3260741) (lf 1220741) (lf 1220741)) (node (lf 3825606697) (lf 1080958476085837868) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 8191291194421656813580) (lf 14564270279) (lf 14564270279)) (lf 132506789404841)) (node (node (lf 7527046280383705464964) (lf 3473779) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957880799342247591950) (lf 131953878499386) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 131405666967695) (lf 1153024868766679062) (lf 131405666967695) (lf 131405666967695)) (lf 16040714415)) (node (node (lf 1237139) (lf 15436144742) (lf 1237139) (lf 1237139)) (node (lf 846777897163571348) (lf 9371873843126332932172) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 103367511432038939215151126) (lf 8191345257408394657840) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153058410315186392)) (node (node (lf 14966595727) (lf 14362001436) (lf 14966595727) (lf 14966595727)) (node (lf 138551150198964) (lf 936838889090973732) (lf 138551150198964) (lf 138551150198964)) (lf 14967087321) (lf 3326221))) (node (node (node (lf 335877) (lf 3260753) (lf 335877) (lf 335877)) (node (lf 3154468899) (lf 138550143057966) (lf 3154468899) (lf 3154468899)) (node (lf 13893214411) (lf 8191147080333092323342) (lf 13893214411) (lf 13893214411)) (lf 109412288176133264657432618)) (node (node (lf 3288473615) (lf 3383707) (lf 3288473615) (lf 3288473615)) (node (lf 26941189365777) (lf 9150548933142830039098) (lf 26941189365777) (lf 26941189365777)) (node (lf 12396716465226405969936) (lf 1153043560733065242) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 8892402629997261095088)) (node (node (lf 14563877015) (lf 1117004866700378188) (lf 14563877015) (lf 14563877015)) (node (lf 855785096216887446) (lf 9150548944137946316878) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 66526426882121) (lf 8191345264005464424508) (lf 66526426882121) (lf 66526426882121)) (lf 14020088513050138345532)) (node (node (lf 999903581216882830) (lf 113255738097692) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1597507) (lf 1130522266342981692) (lf 1597507) (lf 1597507)) (lf 17248755921) (lf 3277079))) (node (node (node (lf 1646725) (lf 3178845) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 1116988373153300526) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939107644646129676) (lf 5903651739295679725588) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8389500973)) (node (node (lf 14027071633) (lf 963864887183458348) (lf 14027071633) (lf 14027071633)) (node (lf 1080961229026295952) (lf 138552156323916) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1728595) (lf 8191327234213792120864) (lf 1728595) (lf 1728595)) (lf 2023635)) (node (node (lf 102264984453258) (lf 1144031961552699397) (lf 102264984453258) (lf 102264984453258)) (node (lf 1531963) (lf 1144031961552732246) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 8191345275000580702288) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141304358953151)) (node (node (lf 88253503491431971867082756) (lf 1117019159478976540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679557) (lf 8117234002149041668108) (lf 1679557) (lf 1679557)) (lf 15839592612) (lf 3309861)))) (node (node (node (node (lf 1204363) (lf 3326265) (lf 1204363) (lf 1204363)) (node (lf 11745419427) (lf 136350985551916) (lf 11745419427) (lf 11745419427)) (node (lf 4899528773) (lf 8117360102938608271372) (lf 4899528773) (lf 4899528773)) (lf 62129454243881)) (node (node (lf 13624369291) (lf 3506539) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488486540) (lf 963869282344288308) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232238784527) (lf 8191210134026410508308) (lf 52232238784527) (lf 52232238784527)) (lf 8523735119)) (node (node (lf 10182728842672787832836) (lf 13825064965) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33538661720085) (lf 131956831289446) (lf 33538661720085) (lf 33538661720085)) (node (lf 120960776290452) (lf 8117414165925346115632) (lf 120960776290452) (lf 120960776290452)) (lf 16577781975)) (node (node (lf 51131384569869) (lf 1144052852743716988) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860077) (lf 138001326563388) (lf 68723570860077) (lf 68723570860077)) (lf 1576312102422495310) (lf 3514795))) (node (node (node (lf 188423) (lf 3211591) (lf 188423) (lf 188423)) (node (lf 11879653543) (lf 98967723868206) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 1153043559793541132) (lf 15638012101) (lf 15638012101)) (lf 16712016041)) (node (node (lf 9961448974183116652550) (lf 3424633) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015240155303) (lf 7896125300132025040954) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405532684431) (lf 6493974574551758274586) (lf 131405532684431) (lf 131405532684431)) (lf 62129454063665)) (node (node (lf 2214797335) (lf 16644087928) (lf 2214797335) (lf 2214797335)) (node (lf 12416606359) (lf 9298122895628379537484) (lf 12416606359) (lf 12416606359)) (node (lf 135804653084887) (lf 8560136028093227171896) (lf 135804653084887) (lf 135804653084887)) (lf 1153058409375531192)) (node (node (lf 14966546583) (lf 16643981340) (lf 14966546583) (lf 14966546583)) (node (lf 69823216705583) (lf 846773493613166640) (lf 69823216705583) (lf 69823216705583)) (lf 14967054545) (lf 3260687))) (node (node (node (lf 598033) (lf 3178841) (lf 598033) (lf 598033)) (node (lf 3959775243) (lf 9298077843139431333934) (lf 3959775243) (lf 3959775243)) (node (lf 13893197963) (lf 1153024868229808142) (lf 13893197963) (lf 13893197963)) (lf 1941675)) (node (node (lf 5435957261) (lf 3506559) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672361) (lf 1135009369000984634) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027448521) (lf 8117360113933724549152) (lf 14027448521) (lf 14027448521)) (lf 974965)) (node (node (lf 12416458905) (lf 113258623877198) (lf 12416458905) (lf 12416458905)) (node (lf 1107989974287171734) (lf 1080977167783510094) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1549304248486395928) (lf 1153049060572987452) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 1153060609606910172)) (node (node (lf 158331889221656) (lf 1144027563506122780) (lf 158331889221656) (lf 158331889221656)) (node (lf 13624729795) (lf 1130531062436134972) (lf 13624729795) (lf 13624729795)) (lf 1153043565163249872) (lf 3195163))) (node (node (node (lf 1384601) (lf 3162463) (lf 1384601) (lf 1384601)) (node (lf 103915728511147) (lf 9298194936729743179822) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323589) (lf 1153006176934510612) (lf 130306155323589) (lf 130306155323589)) (lf 16175177933)) (node (node (lf 1543675923) (lf 11678031918) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 126457662455886) (lf 3557187603) (lf 3557187603)) (node (lf 1761491) (lf 8560289137286418513952) (lf 1761491) (lf 1761491)) (lf 8389599349)) (node (node (lf 51129505521691) (lf 126452763508826) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178115550791936065562) (lf 9298276023513268551766) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810525) (lf 8560289170271767347292) (lf 1810525) (lf 1810525)) (lf 9445881521099733975230)) (node (node (lf 11611185315) (lf 1135043453861691420) (lf 11611185315) (lf 11611185315)) (node (lf 56630687883331) (lf 5903651734897633214476) (lf 56630687883331) (lf 56630687883331)) (lf 1892455) (lf 3227943))))))
set_option maxRecDepth 524288 in
private def p24820 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aa427186d89beb13e42cc85768ed71d4c6fa876a909f22b44274e5f8b321da2660cc03181606046604c0382f2063460148219cbe208275dc03500720b9c130829c9d73199436c4eb7876e0a8275ac03700720c1475a480f91ae203a75ac36f06711df613583c305a11a9e353877c9d67199414e4eb18d4a1852757c6a909c61b4a447c5690e6d213644788c110993ab618683588f7318ec2fa40c1807a230c3dc80c09d5700f40604ea98d32180a3d3c8b90f4e019a753c7e903c53a960aa80849d47217c3e8c8c30fa13a8644888708cc3057c33048b3919622cc3794e9f9d3e283c1cd8a0a9d3f0e7c1d28a80977707745dd87d49d3b21843e3c8c50f8d2f465e881e48f6303fc097416f82de1ec274dc56f1d293a66023804906c122d646088b50de53a56279808490c722e44314e8f8fd22f7e46187b897a3218c5ddc8b90fd924de49b8e8f16e924de2cc859d16c5243646287b08deb0584330c0f501090ed674c86f50cc21d341da8e950c761b5436985f50e7217dc12580f9007602146ec804b0c2a251c48b893717760e7c1cd88f5041224325ddcbdf177618045e84e998dea198432086d308821cda74bc0f701093a5631d86f50e6e058c39c4e938ad21cea3d4c0670f522192746c863117221521dac6610e9a18ec74686d50bee0a1c1da4e918ac6153a747c59b16b13a3637a863b0e720cb42fb4e8b85ce1aac1664e8987c20f6c28e4829905220bc43a4e878e961c64356877c9bf71d246fd485b9182216a428c88910a1363634985990e1a3632742c16304963a0e07c80849b871d1c0b485831b8523564178828912322b4448476b91aa2084375c7430ed61bac1bc4e819b7a231a73fc6c305a60b2a73ec65b0cb20f4c6c24e038bd6380a73dc70b0d321da273cc4010c0538967268e249cef360c73ac24b06e939ce22b84889ce310fc0424e6f8fd21f7646187dc9cdb1fbc735c7a900cd39a63f6881991722062733c2490c892076442881c8a6f13e429b4e518ac23942732c13501091e863d087689cc71a4c3b4489d913a195a464c71b0ef51e763ce88c89bfb133436247a18b0a1d1446a88d90f421e74463886d1bfa19243ab4e6182ce392270ac745089a19d470a4e5f8f42231c3a94e5d84d619aa72dce290cd539663a6826b07961ad43c186f90725395e06684c49cab0fdc2444e5384ca37fa728c4ff0a9d21ae46b886a9c4b1d142bc85770c9e38923b7c7430edd393e34f876e9c9b1d0446a88d90f421e74463886d1c9936563a68d949c9b15e42bb86490dc61d42725c27102ea388e1e28e229bff1d341868dfe9c931d3418683c50719391e28085030055391609c81d085eb031c17742f185ea01ec1784e438e9a0f1c6c24e418e9a0f1c3c14e3f8e4604e41b04e3d8e460d822a8c1390a9b154437b854c88bf117c22e802a9c771d0c38586990ed5181e2f586069c73115c70b4e3787a21df271ac243047a17da6c6cd8d0ed122663d088990cad21ce3ac8657118e235c44c479f8f3e21ca719c5851c5d38c633a85811c5f166c3a18e2d0ea2231c3d0886b11aa36a2716c59b08a21a7c3a186df0dc61da46dd85749c57232c4364e2988b611640154dbb9b7621b224cc4990d890afe15f82f69c4f381446d4e258dd21da2711c74d061a0e4a710c70d0b3a1da2424c8ad1091387e33984cd0892029423a4e1d8d86386e46488cb114d38666c488a49c2f1a346ee4e1591b21e7443688d50f42231c2c087510dc615d2709c6931c231d0c3b54e0f8d0617da706c0cd04d60f241664e0b8e4604e41ad4e099bea2352703c6fb0aa53816460888e9137226c32b4e038802181a700c65710e222b444e4dff878a0e2a6dacdb50ee137f63a285850aea1b8c3aa47698e861da26fdc58f0ebd21162ba8475108a21aa6fcc8d5108b235c4224df790d637d646b88c6902322b440847a991461ea2088c3110dfa04441ad4df387b610526f8c7c702df23143f5416d82de00140b64def81b6076a6f6c10d02161bf26f5c307071537a6182835a9bcf00dc18283110251361e3908d868a7f10d425884f48a7714ec29f86fc9bcb00dc0ad80849bc7183c3354de180960f7c22b8412897312e41ef84129bbf10cc21a84889bbb1d34132866a9bb71abc22b866a9bb3012412080849baf04240944dd5846e0d926e9c10902b604a26e8c04b087202126e7c0351b9137363a587190df9372e14980b29b93042419881289b8f1a3414d40b3806a02ca3f9c8c50fe520f6461883c9b8b13a40424dc386fe1bc42bd4dc1888602126dfc6b7099136f646b88209b771e7446c4db98272075a6dbc743077e1a8412c876f1b6b36741be4db38272153a6d8c307067536be3ea88b90f7936b639186fc9b5707d416982769b531d0c34f84510ed21ba42ba4da7887a1cda6d2c30d0df9368e1f7802a9b4308246cfc3f70bf936663818677074a1d4a411c74d061a0e2a325c7431b321e84463864b10461e7446c876d0ede1b7c32387528c970dec372864a9b3b23646cdc8cb104536663a1882111aa0dec375876c9b2f0bf41bc4d95861a09ac1c5464b86fa192c3a94d93887e19126c8c74310d621b43d0879d118e23643a886470ed1363e3dc88c310a5363632b88d91137232c44d4d8b8dfe19d43a94d8991ae23526c3c6b10446185a6c2c71d0f05360e03c807f05f1) (q (ReplayFast.packedGroup 6 0x3dce37f87549ee31ed43e54f6f80f20bda7b6c3c304d60e4a7b5ce6b10ca15727b4c68b075e1d827b3c22306c13d9633a87569ec719941c94f618d322c7a7adc7171eb53d7e1cd88a0915b1c7435a88ac9ebb1c1c45a4f5b86de1cea7acc26105993d5e130866a9e9b19d47a6488f8e22223a7aac4510d4612a27a9c45f0cd53cfe3bf87810df23cfa7a8c7110efd3c4e33b875094fb1a8453e4ef18e063c4a712c6751de136463818d911c493d3e10485f69e9b19dc5124f4b860e0e323b6ce4d0ed9235e35188d69e9309c41c74f478c321852599c451089a2cca7a2c2090bf93d0e1d387030ea93d063d688c69cdb39b40ed4f3f8cca0e2a79ec40f005533de2ee85d719ed3cee1048f398d0e17f279bc3ad0ec93cd617e837e9e6709941c54f31860e1bf2797c7050dfe3c8a796c2651bd53cae13782711c8d3ca604980b29e4f07f414d4f258c5e39e23bdc7190d5a1dea791cd910aea192432787511c121da2790cd890aea193c3b44f1f8aaa0fe429a4f1d8aaa1ca278dce090ea518e61ed84128adb15b431c87369e3313fc28e4f179bda0c940944f159c5615d2789c3a70eb13c461f3883b00cd3c3e341875e9e1b22fc3948f0b90ae22ea6d3c63d1b4d0fd634283f50be93c2645988d89e0f1e7445e4873889221ca782c58d0bbd3c0e27285e69e03093c3224eff8b1e147a77ec53510b621ba77dc15b02513be6135838a9def37b40944ef584120cd2779c58d0bd13bc66fb87589ddf08ec11688b69ddb1e5c3dd4e5589b2115c342858d1ca93b863428e549d53136422b84c09d3719d43a84e798d0a0fdc2fa4e379bee1d526fac6831bf5372637f8dc38cea160468b8df70ea136a6740837c9b2f213c4384d8d8d12164c3af4d1789f21604226857490e71d0412c83a110e5301622885749807093432248d784a62272261c6630985232e1ed8416918b1d0c6c648458e8a2112461c4f11d3523062268dc2917f1c3c73c48b98b3636a245bc5eb1dc122c63918d16915b1d2c71b48ab83223012451c18f180522863a38d968f6300fc3d8489f8bd63aa2330c24b0cc1222e3a18df49113056c6e4437d8e8e0df208ec02f0239180e2f5860283f300c40fc41fb806207ea0fbc03103ed0f9e01983e687d300cc1f440ab805a02aa053c02d014d02a601680a8815b00b4056412f807e04ba099c03f026504c601f8130825b00fc0964121805e048205fc03d017d030e01e80c28423010410842138082084a107c041041d08560208214824700bc09143eb80660faa08fc02f023d10160218404880f010c20344038086100a3b6c7430ed918162f586049013232c40448479196211a3d6c8d70f59215e46b888a801f228c0074837914620da400c8a310011fd645187f48f6b228c3da47bf91461efa420c8a310ad20d64518840905f22e441a47ff91721ffa3eac8b90fa91f2645c87c8901b20bc40647e7905e1f9a3f2c8890fc92276456889c912f22b44554887918222fa409c8c1102520b6416888690fb20b443e483b905a20ea44ac82d112d21a6416886890b320b442c4843905a210a442c8851129200e44288028fef22143fb4797918a1e5a419c8c510651f7e46287de8f2b230c3ca487f918621fa3fdc8c30ff51bce45b86f28f5b22c437946579142195a3d5c89f0cad019e3d680668f4b1eac03347a38f4a019a3ccc7a300cd003e3cc800e8f371e6c00747978f2e003a6dac3bf0d421d0c0b482591b693bae46c886d919621b42be4e4f8e86393a1bcc74706f10dee3a3837a86ff1d1c1bf47518e821d423acc7410eb11d5e3a087569b171d046c547718e861dc22bcc7450af115f63a2857c8aeb1d142ba45778e8a15da2bdc7450af53b7e0258ede9d971a0476546a78e961a9a768c4db1da13b0e33f8ec2876b1d241da4e8b84c23a2a464c74b119137ce0258df29c1b1adc7064e218d3e38826f5c74d1bd512e602584b89ba700dc6e94dd7806e375a6e7c15b1b9d3ba60488dca844b012411244178096105a20dc04b0835105602584148827012c2094419809610623bfc74b0efd1e063a587808ef71d2c3bd47838e961e0a6c2c74b1b090e4e3a683928ec71d243b140b9806a02e205ac035016904a601b8128819f011406740b7806a02da05dc0350175082e01c820a87171d341c5438d8e9a0e321c7c74d071d0e463a683909b331d046cc47658e921d923b0c7490ec11d7e3a4875e9dbb1d0476e4ed98e823b623dcc67b0f713aee3408eba8f2b1e540074ee7964e295c16c8a209dcb105c1f086fc9dc71414283802a9dc31a643024edf87be105275fc2231d7d3b763a2874715bd3b6e31d87369db31d143a18b929daf012c2a64ecb85da3b2a6d9c70b0e1a2de268bc5a71b65318e63182ad1a2d0dc61b983709b4f369c2fa4ed58e2a158c39d4a7f8d421a6453f4ed389fe1482602c179031a30122b7c56f0bcd3b46354845709890dc61b880849d9f2c842008b10990b32140c8819517f13216655818d187131066438c41093a3212766c5e9035a177a765c6a909ce1b62764c71706e604d41ad44e18d52190427086d290431d044104ec78afe3b123b5c7410ed53b1601b803b1d891d4e3a08752901722b44054ec58ad21492761c035007613ac2494ec18d52138c26347558e821d526cbc2591b2d3afe31987131d6109fe13f866a9d7b) (ReplayFast.packedGroup 6 0x3e0408f507b832241e60ee8df1023d12f621984bd0c71370607c8dc0a0ef00cc2148e6aa0eb023405f48a391462fb40be8bf285370a6c15080f1016941ce022806905a20bda838c13d20df03fc09641f7801607da836ce6b20d71f2c08f4c7398e6076a834c039006a0a82833c4830169418e00c80690169418604780cea0bf1f5c097500180f601e41ba40818102020c1ba47a981c21ea27e6c14306a13a8e0978ea30ab53b560698e6a8a8705442a1416f82de0772639d0010fd131b63458dfa98b7186c4dd4c4b816a311e00f81289753031c262494184920a7240fc06710760faa3d4c7a720c1184617386d48c1f1acc2da8d848abb1a4c3828e10809f00fc0278c4a86a31ea42ad40518cb2197c166404f9752010462a804318ce183c308860d06a2013c636834f043a3f742ae404f808231541a38c5b0086319c307860d18e617fc0268051009e1c9c3148895103e0da2307c351008231540218c67008e2ea41aa834f0a8e010c63388cb008231545d48ee5010610e42aec5fb20b6152634385f48a87041c0944351808231540218c6717523f340208c550086319c5d4854306a205540ab905f18b631b4306872718e50d462a18549008231540218c67008e2ea41a88355069e0d1c0888ee50dfa316c306860f043a08842808c7308261c9c636850d067216ac01c808508be139426245439282152418b804118aa010c6338003009a2ea43928ed5188e04843e7886920c6010c633804d00a2149c2a1855d18d93b568318547064a3b522a4c04118aa15240218c67087231cc21b8c6d062e0134028804f0e4e0d9c40f88690abd419641b8864a0c7011c1aa834f068e1ce43068ee48a930d1c62d45478a8e152437e4fcd8a8e15247e650618fda078a82fc081082e0f8482ec3551f99416e0f7820aa0b303c40595057861a1c841ad5055862609bc1c5505382b204a2828c5fd049217d2827c15d1bad4136023804503ad412e27c857c9ff7093c0af8ffaa0931a9431986d28fc71efc3f150479df61482822c67d20870eb43b050418e2e0d6a81fc1670afa40f63cf88df1c41389668b85811c4940ee78d87688dbb0a4c24546db8dba196436d50398cfe13ac36948bf8bd622fa81bcdf70af540d63a88df7180940ae38c902a9e0f1d4478387289c831acc2d48e409e1b1a542f5861b1e1940ce42b88c6a063233c44b86c08823104438f854a9cbf1c3472f502f8e2e3692816c6890b261d92815c3c71fed3e2627f8f889b4b1d346d25029848a0bba2a8c5b10aa1409e1858ded0675409639588871151408e33e8dfaa04318b435286d2a03f22644034f0383d23c0a80ec4ff1161406e3a5871d1fa5406630c8e789e8b11344624e738f0a37ea6d0c4d91ce529063468da0940b0fb41f1463f8c7e28141d08a44947f1be419a4a058cde1d5c2c28a508c7f19bc31f83950eae1d4c2bf85850b0e1bfc3818a051481281e1fb86850bfa0ccc2914a0594b629dc1fb86850ad217f4483c3330a4918fe3378a050afe16142c38a070ea61bfc3818a4114b60fdc34285fd007208044838a770ad214742928503024e38a431f4a078b0e16141d483a71482292c1fb86851e8a281a502c66f0eae1d447a183a90dbe28fc502866f0d2609946f583bd1c22237444b8f4f0c321b0c169901784121a1c14d50159f5a236a457c80d115d18fe3428489092217d4079863f0c7a0212809c71706de37a2808c70307361d4a807ce190ed140361fb85229e9f1a1c7a7500b8566083a7bfc417082637847bf500988ae1adc7f55007801a001424e8eab0806210c3e150058d620b2a249c0ff0241122e249865d09151f361b2881d0f993fa620f83d9023e3fa41f350038d0e17da800c7d102593ffe01680df0f313ff632f8669091d3fee39883749ff304040bc811e97a32f442ad44c790861f6a261c4c3098d3fde35687829feb1c741e9877e9edf01fc7b74ff3825a002c1074ff1887210627f7c6f70a3d3fb632c8663091d3fae3468f569fd320ec3e747358e6a1912060c08d01813ec63378fb09fcf0c147d74e078e4604e47038e3e9fcb1c8435882230c293f8e34587649fc311ec242866a86bf08cc018803f028239aa1abc35f0df20d5a7efc531025d3f7628586fc9fb712cc067411382261bf27ecc5610c713f5e07f811e9fab047c7c087b09fa70c1437e4fd1865604a27e7c34b067e1bf27e6c34f0df93f2e7b8811e9f9304040c0811e9f8f1efc4414fc5812202d27e1c0891d5602a47e0c90d0f753efe08e8f81025d3ef6188802a9f473e8c3de47e1820a05ac09787d50fc136f60b587dd0f5d1bae6c48dbd0dd53eee3a38fb9113a209446e86ea9f731b9c3778fb79c223ed66ce83789f67024c07980b49f6338743a84faf8e2e0d62738c03b1ce13eb6443872a9e5f16647974fab9c8e14827d4c10502593e9e0ad832f06e93e960468eaa9f471f540964fa18e42185a7cfc1ed042518ae3d288850c553e762c685e09dc73b8c2a74f9b8df23e6637d854e9f2f096415c48cb8866232a7cac88711b53e4e1ce89aa9f233e441cb839913453e4650783a3135d3e3e1d389a29f1b0ea47c5c6770ead3e263a6830d1b593e1e1868f6c9f0b03bc05d4f83823a3e063e387d29eff1abc3354f7d81ce02ea7bdc6a10ee13de61d683070ec2197c1c84f77861a0d6a7bac2351cd5))) (q (q (ReplayFast.packedGroup 6 0x463e10f8fe6a31b0f3c7b34e65879e382a062c1d303a203147324e458b4e39128c5c02907de45228c4c57b0caa0df28c1c6952305461e0488176a30b1c84111835c915f22bc3625183899a1b02847c70f11693d1e4088897056a1b0c1068f468f371fdc3cd45a98b52423a8b7c45722dd460601c803505310f4635a83d11b0945fe26c917d88ae123a8bdc6ef113936561dd8d9499cf029433c8278993301fc03c82ee984f3264613818d19cd45e612582eea2ef06640cd8ce688c30f74230517584ca0c1c1d583909e5b0eac796517388a215f26fec6951bf945c630d86c2a2df1364262516d878e0e4c3328e42a2d711f4243866aa2d311342bd5167812602d214dc29b01220a828b2c3af1ca5458e22b8e56a2c31a246d050f3a1e60e428afc6970d85368e34285f51b4617da8aec3c31b29456e1e4913a84830904112515981e643aa42bc8571149455e11190049ecf1c847b35155808e01140ea515397222db42cb8b80a2a3414432285f49047208c8a7c6651b0938d671a8d938bee364c2fe514d8d0e0a1c2fb85fd087e300a8a5c5ab019a074a6d1c2011b4545262fe90510415451e4488606a28b0b9c7064e578d6e395a8a1c4570cfe3b44848848e8caf113432b889d11aa21c44604f159cbe13e42cc8f1511b1450604880b89e4f098c793513f84461c847f283590c320d8c395513d8c321b0a89dc26b1bd544e606384c2a26f09a410f81f2a26b103c2605133844207ca6e2c4ed1b8939fe3588fe50446186473f513184ca208a897cd871fca44b621c8412a03f0b64129901f04f1409681286c2a20b0084131829a9e373c6c7084e9589e23a52740d0111d023d7a832c42920c941e60a2907886cf05041b3507380da41ca83dc14520f53c363878f0c9dcb012c7724845889a21121b4c14f06d143160699104a15304148625087827e421a7e3c08d1f8d35be3828d6ea12f036c8545007811a425a7ecc0d9200d3ee621d8fd88c9b19347dc4e97808e3a5a84cc0d92131427606c909c9fbf050c7ef509581b242527e1c0d31f851cd612787349e0716ac7814f93872e3e4a7c7c3a51f1d15b6389856c99ef171467b488f8f0e223a890c0f12241445621c9114896310e425850f5875a43d2009c12500253f9e1b78fe6917f1a6c45f50218cf64082777c70b1ddd3d363378f4c916f1c2c45b47b1827a1ec244fc70b113d222601b8888a2571e346c650238f1e408a848c08f2121013e01e804ea0c3039c8304ff787a6183a32dc7191fed18e62198638876b196c1da4df3886637ca894c6b7019a0b42185c3c710450c261858308a24f0ec43b051258b3615e2891cdbb0ee14486122828905f1447e21680e50f31447607980baa23710d425784188a27144c37e43698e4e0da288cc03f02861e9a88bc1ed03f144563068414a2271aa436b91118cba1312887c101029244360c2811ea217053c3d3510981e243aa6c7c0d30112127c84e8d8f09a9441e33286690991120e07984831f8944162368fc2a2071f2c090507d81da033a6e0c0f320f918261268dc0813f027c04e866a8963182425884149f5703cc7d54309861200aa238c675089a16042384e9782a63a5a832d06507cd3cc63a68f30a2030c24185845ea1ff112423850fd9c361b127d1cfa5020a3e8a167cbdf0fa23aac002812c85930b3c33282c8a1f717ac3488898a1f318bc7f250f78d061d9287acdeb21e7197c3b250e9a1d21222878c1ff03e543be2988d4ca1db03bc875c091016535d633790109adf1bfc81d4c6b98d635d424e8d6ea1d31a34059848aa1cf05ac3ee87c4a0df03fc8374345884e0f6424d8344a1cb04f47eb507d890202da1b3c36720fa04b2089c1150225438e235819b21c302248704d9f8d0a367a870c0d30151437e34285f6a1bb15c42cf50db83da083a0b7c16f0151436621b8084a133023484c50d7886a12cc209506788c61352421c84300cd3eae24080b4854703cc83342998532197c1514013803e006c00980251f5543560b084b6a0cb41942ad50ab82c642aa869c8690ab543460c090c6a19f10e420b50cd81de02d26f8cdf103b5432e07780b29f8f036424f85711d563f1c2d050c981be11a405450c7811602a285ac145216916be38d85af211d431609f8bbb025d430e1278084a0fb20743ec506f827a41f483750c181a611a424f8fc2a17f022485ec0d31d5542ee31d867b0da90d361a683530df942e621b8412a16f1fac0f250b581fe41ea859c08f01ce02d21a2c53308050cf61a2833d0df942c61248dd0a153243441990a890ab135442a8853105e2f7c1f380091d5542be2868fcea15b1acc3c050ab849e0dd2854c46d032a0f9c00480a8a14f004c00d8084a14b004400c8084a147001405450a18d5e18527fcc1451ff1427e08a8176865f0cbc6e9409381260254335509d893e3aaa84dc2b3017d416e11e905aa13312747555097855a02fa836c02f20d9425604484690155424e2c78762a123039c05944b7806a03bc04244ad895a12dc335508f8d661e0a846c6ff0ea512fe1d88fe2858712ec25f866a857b0af4161866aa1171e9440e8364a113200c1094f758062050c01f84311ee931ce09f810518e53a760a4811f1d3a156a843c23306c9421620c841b00fa008c0675083849e091c2fb508189fe158c290507f827a03fc0c28fd4a0fb) (ReplayFast.packedGroup 6 0x38443728fb49c23384436f876aa4ef19bc3a95275873e19dc12a882711a216140b4875924e71b941bf46158c2e18541ef912c86270c4c13783928c9f362443584f90b32193c72f4e038d36380a791c4f90b321c34791512588a244925d4c1d1012e075226ec4dd1751136e22b84da9b8f09941d58dc68d4f1e2435352718b5a4722937c69d0c0549b61d089c2a4d719a42444f2190d63c82523c69f0d42291a0f2c14b03ca39a67348364a4d31c344f344bb8cd212ec16851a984b246a28eac78923a9499e13283ab1bfd206e2d584c28feb1fd440d485d8256083442e85388edf1a4c3b7526582ce15f2439c58710e5469e8d386c09e7b1abc11084c50982032c79e52638d5a4742783c7070cde186c78352618cde466c8198750a4bf1a7c2cd8768a2471664891888aa4b3114492c477f879a16b43bf50158e0a405490550bb8d2a1a5c5354e85886e105a6d3c67b0c7642ec76d8da70da63a1439c525d8cea161c3ab50c38886430a422c5831089496e2c18f14a4b31a7c78a51fd8d263c52422c679014a2112771c70d1cc538fe2c2924c9b7316b47fa45b18b2e370a2a8c0cd1cae36fc26f8416881b16646e144098e0a1da204ec1390e4616c435b80cd079e36e40ea91fd081a087c10c8e3f1dc615442a7809d08121bec166866106b538fe0b08085086e1104261440d879e16c47038e3f225210341368fbca3fb033435b80f701ea47f280ec56120393a4627f8e90a4af008401281769f2b3e5472f4ff38faa1ffc7f95255811202fa146c28d2211494e1d78fe2a4a305646eb46d78cfe13ac36b524f81724504138839080f301e40944103820641ea8f1c79f23c5493627c85971809241e6cf83f7120d492e08c8522a4933a8c00083509c4b165c71248b58cfe22d2836c0ff20d9491e226889c9cbb1d3472e5177831a45da8c5c68523150da611d8368a00f035c8034fd988423f62208c5a308214876386921ca3e71c2c8f9448d8cfe12322d9c7490b6544ce18791328e6b111439a52459ba2021402284c2a48718b473c51dba3b603ac0ea4c85990a33e4645819b1821449e1cc839d152a2cbc8938a229193196446446138e32184a45ac4eb0db1194e4378875116a2354329837e89b7136c26052418f1226f291fc7850f122c9a8cbc0e1232d48f63c48b0c8d071a0c8e5523b873a288a91cc0cd1b7d48de04687e09f7f03fc7df4dfd8ce237f2308c6810d561842063c0c701f515ce2b9922ea46b1a4c3604f1d9cf20fdc30c8f1d0a393d4e3548f529d47050c751523389a2128a8d5c675235548c63318490a45f1d1c12a8673113948563a49214a45b138c2d585e48f371e6c0fc51278d16449a470c9c102d22c6a165c2610d560b9c165477191aa2384413879f09f216643b8864f8c9e15f2915c54f24531c7c6f9522789fe15842a6854f0e3e48966f98520946f186c45f441189fe158420849a5946e05a44d2522382d245a62c19168a44316745844a9b8d3e2a6a90fc69f0b361dc290ec69f0b3a1dc2145c6a1243909f613e828b0cd5487634f8a68a43713ac2f243ef8d0a38a401583ef0911486612982d919cd485e13282eea42b1adc2d951fb8d4a47ea909c66f0ea1451e1258de483c3011c02281cc83bf077c02d81e090bb451c42e52119d36483e7048e20a3f719ec8fd501784c2405a821c3ad1bd6197c821520d8c36180a905c7051cc548264458dbb9b76397a903c6931cbd481604f8176a2f70e7412a867322f5480e6ce855ca36f1c848db50cd81224332900c2fd0e0a3ede1df86a104b23eda8ffc0cd0d6e47f672b8669059947ee31686d491331a8c2248898a35311448d4429f8cca0a7a253c4cb094d47e633d85f4a3ef1a0414e51f58cee35ba8f9c6990c0d47c68ae9055044947be4688f429b5336a43aa501184b20dfa7a0c2fd1e8240427dec30f1f7947b66aa8d5f0e4e35028f5c0a5184547a638d86fc864f0c9c37e51e78d3e11247dd51e5817245041388e22a3c7234474d4db9879e36e28f0c6a11c213ac63908eb0a3bf08f411251dd8d2619bc78d464d8ca619328edc1d503a2025c0674e5b80921d3433f86ab1f0e09ac10f81731cb539763558e5c8157022406980aaa3b3153c2a685050829475e3a586b51cb947561e986a6a37746ec1c951d3870e19aa8a1c4db2285123626d8457091947461e98d84a39f0ebc8984f8381fe04f47c151cd83322ffa7abcff713b1184e35686128b671a2c7ab43d58e361ad42d983d4a39700ec01c85fc8a971c6c2a551c98d6a0f561ea8782a38f07bc14e51c58bd61a6c228889ca3871c841ac51c18c5a3f927aec5eb1eb936ae33d86d71b5617da8dfc0a1034546f60aa8e749ed710c47b551bb84ca0eea8dcc3cf1cfd45ee8bd837ea2c716ac8b151b78d5e184a8dac6530dde0de28d9c71706de1cf21c7c393071e0c1c1dd51b1885e1e9a8d7c181181d458e26c9162a35b0c1c7b651ab88922272439c6750d4621ca8d4c6a31139469e24d8602a34b01240258616a347083c40087d6a2e31a448b851a1810608928cfc3f90c0d46760f78224a3371a4430d87070c0946661e38f2ca32f134c06d86c50c9e11d28cace8f03b905be04580db02f605ba7c1cf830259464e30d87070e5517e634285f8a323059c8b6c30d22d9208e1e38822a11f17ac8475137861e44da87fc4cd21fd)) (q (ReplayFast.packedGroup 6 0x213c44b86c50d82186415484a5174e0fe444c8613054e089462842a9899a19c401b8039055e0aa41568899177a2f9c5d68bb706820c745e448ef915a183c4b3890b11de2334463888710d61a0c456899f0e0625842bf8987249a40744bc4961915a00dc01d8ec512c214944cd89790aaa42f4384872891df22b470389910d06267c48587030db223ba307c8ad0c1e25224c2ce071271183e703893912aa183c485801711fe19bc1de8e81078e24524c0c71d1c8125fe1db918092eb13e42bd49718e3a0f1c75649638ebe1a2c1d94957861a0d8232bc7450cad22b634188ac92a7225c01c803b239617ec336913c925311ac694491185fa3eda456c8ad128917e601c803b0bf123ee00b8071006a00e403a868d04ca0bdc14e476b877e1daa47cc395053122b601c8d9f007623ec47c8ec5115a1a4c01c89570dfe3f047ca48fb91f2163448d48ad915a23e600b88ff0d424074494894d12611dae12c876a91ef005c47f48ad92723b0c48d478b877e3d7a33ec6930d85104633e878a80e709ac1e19156802f25d44a2803b082200dc840891111f619bc00b8eb500e60e548ae8e9f04c21a1c83440739d8e1d5a00bc07500e601c403b8017115a233c46388971b1239ec47c89530d263b8c3b788f7077a098473f495388223afc49c48f9915a23e44b88ebb1dc6262a488c411007600dc8408eb500ea01cc0388077002e22b401a8981130a39ec4b889110e1a388477187030ed2258c4c5848d12a6370c4bf498588223ad446c879d1b32242a4c0d0f9082125fe20888ad0d261a644c08ebf12fd25d6208858f1d8923ee208803900761ee42fe868711f5214e01f885292b305ec0bc8bf692a315a43c88736929f1a4c337903a882322b44a7841112a2255449885811e0e24a24aac6831289254601b803b12a9253e20888ad006e00ec4a7858f130a265c4a8897512ab13fc2b0852092a325343498e071649253e20888ad12c225d43418e07132e2c943498985129b11342c08f14882300e42088d9f12ad10464568039007601d403b91a10d0617ec70389590c3219146f189550dfe1a4c7ca857f12a23c1c717894f082225327cac705006e00ec29289610aaa253c3948f9512a1468601c8d9ea20f09ac1119128915b22b44a450bd807200ec7e0c6190bf53b0e2c68ec29c0f00e401d867b0bf9378e33691ca98f319bc3ab48ad98f20f442dd88ac98f331e41e84cc38df6148a63cc037007614942e088ac93131bdc291497d991246bc661496f97e6320c0bd8c7892db0334883912892b7111c90a409b8112034c7e09254802f026c042895b203a165400b495f8bae149200bc3cf007200ec00b85fd0446197c894495b8136021401b859512b604e4913495b92da026c042859507a2256c4af496d813602142ca83d1203a256c4c3478b8f161d7a4b5c7230272153c8ec86fb2319257e4b6859d12bd256e4ad85990b2e259a4adc95b12f1005e00b85510cba472a4adc59b12b5258601b803b0ac2149204dc59507a20114025809b12c225ac6df83cf0aa52586025859507a2026c02483cf1c0e25f42cb898892bb012402386fb0dee0d822a9c049008a19a433182d08137026c2a9896f12ba16644b0496f8b3a166c4b745538096012402385950e46154c37d83cf06c1026e0258049008a165435b9107079e0b4204cc0cf0046008404c809b1bc6468420a4ed582e60c547b64c47805a00f476a49b180f601fc62380b2935b143437e4397811226b44d890bd072e3f0295bc05f2559422629792ac83db07b402e9088a347468c0964f7181b63fe47b892b6a577040483c4df19be24392212c4251cd54ae66f88122a56f05ec86352b5849e39c2746c42d09aa3a342ad52b388d64382958d19520e94abe4e38b3f0b0a2ce2956c1051d454aae1278de4a0db12cc6f94fbf827a3efa429c13d20d91f0640187c081831354060885296c72d8c59a858516612d8e2c1858716c53f067e080a6a5531f8c0b552a78ab6217c3e88130a54b10b475152a3832a04fc0ee4e699cd2078a45ec8bd0e510d960a38233063a0d92056c46b01594a8607181dca53f20541b2529d8526424294dc04500920b4270dc6c31c3649da947d28f165149b655e926d165d4a660e28390a52f090c1125295907a100a949c70f0c094a46348869516cd4a3e52c82d91445045e09b8116894f1aac253528d89fe158477f46d58cbe199436a528b81b605140c681da9f5b3eb446652899cf6389c8f952878f26179a942ca5105b2286a941c3bb1bfd46ee8dd838ca22319648885281888e226a882c6870c5e17da86fc61921bd3cbe3c68dfa9b5b3ef46d64f0789f23cba745c6750dfe186c8188e9a8c87190432180849adb13642614c6998d212846b64d7b8dfe3c1a6b9cd7b1ae6127463844098d3e102230ac4511e290bd672b82f48b671ac411186150b651b661d39276894f1a041738e8b0db202f425350b1807242c2005c121001607ea7e1c68703fe4412776ceed1d55114e229857c8fc311ac24f8fc28a7f050c3f044ab886a14fc27a84ab0cd5436602590d8a4ff0e7c12a83bf0ed71a843b547718e1a1dc293ec5811d3549ee33b83a90eb149e61ac81bd06b9365e228924d1b2e12a28b9c4f922e522be338869705b222bc6734fb58dca1d4a701c70f1c0538461108fa0904320841bf476b8ed6) (ReplayFast.packedGroup 6 0x3f6e0bf817919553f060d782c89a6344e46984fbd81d602125d4cba902ed2a6e3498a9a9f433e8461c8bf9030a301a7d0cfa119a6066c63e4fa1830206246554f95808e01241ab4ce7a09a075c0e880e901091aee43888751092202c46a847519ce1aec49f4f8f8092090c0424a658d2e1a543488a649ef706640c98c8a9ebf139426f80848993197432c8045009613227aec5990b36275264dcc29193606346744e918e2a3a42779c39d1de53d4e32f865925353cfe0b492089e7b05a48924f2ba14a429c0bb4ef384aa19e432b4ef189d63bca765c307075a43ca763c39912213b1638b836f1d253b0e46c859909f211444364ebb8b0a3c8a39cc36f0e713ad612c83bf06f93ac63c790448a571c2470288871eba180c2958728862b0c540b9838c915f094c4574ead8492093c19c4ea588520fa274fc551079e19a474bc45f043e44a274acf21118d3a0e10688b68c5b18b48fc4269844609a253ec6990d2629f272dc26321e1391e39187211195390606f90d09c5304140b54e2795e60b645254e07a03a1c343858b0a9bef305c7114de390e221d46ecc8d5127d37461828334800f08ac7f987bd017e001400391a29b8b0f3479f426d81a646544a442698d5e3e8420780cd079e0b4413682691a5200ac09b918c9a930efc7bd4961889a160c2ba493d848a0cd21bdc6f106f5246648c893d0b2e4074585493d9fee2bfc48cc59524c5244e0a7908a91e705a42c288f29213113493e8581206d23f611e919c8c6f087431b8eb091e325843e0820e90970b648af480d8e8a491a3f3c45907c50a6e014827b97920f8a0d2c44d1e2901e649e892f005a00c401788e30b0a0a6c03c89190cea11dc42588490fce203446781a51de2059c0b4890912260c1c8ba8f6d11e223f4129827a80f3238c14d858500f111de33a84768537238c1ca83a707420ea4484891311e2082452082650d0e0a6c8ba40798b1a01e239dc5690f0e1c4439d407980661a141fb80791a9124f64a1893d1b631e346fa4dad8d021e4476580111d5d1cfe39f91790db536a60f381e90109328e45f8e271c4111de0168033089a160423b4c2f8b1e12fa03cc02d006600bc1fb8d9f185e328c14983332292008401280791b95190e2c287571bee4932008c0110c85369e00890d89b4700446d64d9780223cf26c2c0111b4d34c600892449a5700447a943ef80220fba694c0111f7934260088e5a997700446d140c58022031265cc0111b8932860088e9498a3004474b4c1b80224402184c011061118260088608982f0044795437180220dc2330c0110cc1230e00888c288bf004422f4be7802238a25e4c0111c8d2ef60088dd8976f00446e8402b802200aa042c0110109261e350898692532edc4948d3108d234aa494c46d12512ede60f8c1d08ce306a5d6c58113712e9e1c183b6971f1d2c8f4409d802202722b7c1e70add2d3e35a86ad0449267e00884411d05266e2d58550932f19c48cb49398d2e24e214ac6770529264606d92a29317165c6cb45b38e4216ca4c3c70d224526163a291a892ff0e8489345f9899a17e236cc7030db1137622b84dc89771adc25d49798dfe498247fc13d11fd0f0e1e1910692cf08a486d40158e2200524b0c0d520e9114e27d845292ab16448b049538d2642ea4a4c0d324a925160ad815d0e7d24fe3a3917a927319cc80f49318d2a48ca490c7412355246e0249072922b19c487f46f58022111412686f49217465484e48ff81fe047247dc60d1dc90a26144910891ef04f407f8533104e417a41ac83507520e9c50548f3874236a2190c68707ee367c0fa81ff0642492c057c01107ee140c7238e29015e1242477cde71359158e27f85630a3d23961d690f6858732e424e8cba852b09541cf92730ea50a0e14a82830585234e1dc83bb070a0ce2456c14d02fe077244cc0112185213606a92b0807300e44ff8b8f0b062d3a01cc0390b0e16044f748359f1e26aa413c7bf106a3aac00484028523447405a829101251df639087230dee232c20c84370a391a9e03e807b0c891a0e38486950802186c301884d0945184e06686b70ef9183e27c85970b0a40d22fcc4490d2a128a252c0e506a109de339825305b209da1efcc9d031a30aa1d2c023004e05da1a0c0ed1fb50c7e3468267015e0a72154c143025d030e41388d50f3e234c2bd86490ead01de1ef90ce80eb0acc8058007018500ee00880471d4900e64e78585168d005e32c86650541004600b8915002200ec79d8039007617f44798de300223ad44aa839f11ee255449f867b0dfe24e43a9869705b2254c46740718b5a196a01bc71d23a9005e4568949126225540088eb5127e1bfc00b88ff006e00e46d883ab11e6094c33b88e500e20e542c28759119e202c67391a1123501c61e380110e3a00dc01c8db10756005c47f88f305b21a9c49c40158f0e1dfa008c0111236005430c85f8806b0f342d68d84802b381c49c88f70022242c3418697128a246c381866f002a23cc1d282d91c35005600b807100ea381c17b868311f625fa008c60f124223dc4c28955099a19c403880771c0e183c23184f5121600dc01c803b0e821c0c00887530ea200542368d09063e328200ac037006a00e45fa831f182d004626686710d46112403880771c0e183c23184f511de004400b80cf1216005403a88cf118e)))) (q (q (ReplayFast.packedGroup 6 0x22f2193c7850b82042c00b86b907720f3432d8327065a1cd42fb41138226302c0ca819117e117de73e85f6864f1ae42e080170f0a0ee41e6865b02160c1c19c8ced0bb645543a582010e3a0ee4183833913120c9c0ba8bc882171d2c609815d0252042c38e89ac98270f4c2e685db002e1e141dd81030b8215a42aa88bd8cb627044df89b5136e22f44dd4c0b983e06346494c0397ce40d413d4bfba0aa0c5468d4bf799e6353c0c98c3497eb064c60f4bf387060ee25f4c2d913452e9e182833693130ee41dd8307071e3f7432f85f492df1bfc30748bd8dfe3c32459cc1d031a3242451c1ef169d09fe147827e8fc322ac63d817b17ed005e2e68016830f228c4b78187239a31da101c20313591e0e343915084070ca410140178b82005c35991d08eef09346df4775981a066c679429f97ea065465240178ad2005a0fec399074e2aea089ccdf22f2320200bc5c10bb60a7c0fe80171fc614340ae80e70e961ae408987770eea0a6438e877982ba37b47e889ac8eef375c04b86b504ca37ac3bb8f308d6b04240bb429f8ace176c00b850d02ba039c0898dbf05c60f4c8ed4113802e143414f80e7a036150a04dd0e90169005e00b80e70136176c08940e78e9642cc07390610ee6262423e8fea822747443bc81d2802f07f4089801723a10e5e2358d8e861726243c140178bb607f404d85670ad61de400b82451b7e074a04dc1fd0bb6026c13ec27d23a10a7e2ed90ba84fb024433287730ef2039c0ea810f061605da04dc1fd0136044e8e88659053d026e93181fd0ace09cc3a586b918063d3c34391511cf217dc1f88fc3048a026c13e809f08c1040e5f98ba718162fbc0cf8c888137175c2ed85670ad62fa46df8e7506461ae460187850e9615543b986b50ef22d3c7ee811305ee0bec034802b184e026c04381751dba26fc62d8c13137617ac383810318de30ec6bf8d79093e0e5a081c10319622fec62287e11951040e86781030e0222cc45e4c139a7e31746a891011ab5026e04d89bb137e186c67f8c1319f61f846274c2798822fce5f98193031e065c5fb4bf3984e06440ca8bf298832e9c6058c4116c63222605c19d22ee303a5d3cc0b22ee320a1c0c3cd03a907f62e081fc864710dc20c420382ba3bda0fec78503fa080c14bc50d2035080e2b581291bae0edc08583cd237507f62b386b903fa0a5c149820307020c8c8938f390a1637321c0c5d70e960edc800871d1c8645b418686631f8a0dd67ee8488840707f41498ba703fa0a4c14b874b076e080c38c865b07023f7479c42038d7238d44b841fd8e961ae40fe820321561cd419187191fba3cea101c1fd0ad6453c101832d06e93ace346848e86eb474473e8eb284070edc1ba82651c86091c101514f83fa15ac7a78e74998706440ca8bfa974f0c1419c41fd87a607f2101c659053907f60fe850b20362e9c8b683b683fb2e9c66189890f0619941c983b7067207f41018b4f06b12e9e34385670d7245846618989174e196c8bd8ced229d2e9e3a58ba70ef20e0c19c8327013e427a8bdd1610a91453e32d8c03229e0a728b0c50b0e9645841c2871d1fb945e60cd8c08a2c3406c1db50318336304a6a1cd430f8924064808a1e9eef1a4c9484e67878e3dda13dc27b005533b63978e6699b319bc8188c4d8e0649da04dccd9181a33b404d8c4c9ccf1114733515f9c4e28528aec65f24d5429604690a4a1770f4c0ea40e781ce023c85d477581ce023c067877524e144f62a4905aa273130c22e8416a24f0a4c14b85f6806300c4215881ea24b012411f8084840f081c8685123837e332a883c46921921ecc41783ea81370acc04d4fbd884e0fa26dfc0451f792fa60688be9008a02121b3c10506cd2fae22f8dbe97d32fac88380df01b22fa2883cc0d01a631325f5c0db01c603545f545898ae216223bac7930eee1dd40e851018296242a39cc7170e7143fe09f826ca1e70f4c0e94dc188763702756cab5155e22fc5584e1b8cde1bfc70d4dc181e637026e6cead1b9a1912480c2d914a923d648082d911e943c635891a4a1b71bfc48450d9a1b228542668a16a1b31ae416c8e27099a2932868c04b08660212867c1452571430e31c8413217b0f8429150bba392033a852d1951d5531d609f814d18e937068528dc0884b010c21250a7811a05aa7a4c71d060a0d623e6c1470f9a048a788c7b11d1f3e048724d4580663c426a1c7d120e10cae19586fc9a2334441158d1c902b076c74780be83ef08ec8d8412d8466421c40a88170fa21fcc0fb812c9a373d240154cc19a36350c35f8d44914725bc0c988a2854f0a9c8b841878306061c5f7496f998225ba003c2ad000d23de210849b11ed3e8e0a18fa2a13b316424e8d2e98cf35cc24f849b18cd420611982371a0540d61f6802a9e2719dc129874108a21a8c81a889d10e2233c60286e31e2540d637686e120690c961928dd29f6b33f40cf8c149dfb13e477e924c86f30e7c12a86771f6a0de2839c7211fa5385e5f38e16a0d3178c2ef889982be03dc44c4bad975a26ca43bc67724fd0c6e0a080ff06360482004c58910f221dc41787dd07ce00240b550638df61472005c147063a002a82fc48101e610ec0ac911d20c608140424bd1829a2f4280fc0ed008a058c44c4f418e823d02805c4cd10893fce12181f2905305a41bf88291115) (q (ReplayFast.packedGroup 6 0x59c8dd4f938d0a3e4a410c753118e21ac0b485850af215dc32a86f110413f368cd82ab22e13f0e2bf8f3897ef0efc5fb4fb58f3e47ba7d7c79f11a23d9261fc4511c024932614cc3f18721d746144f9f91b238ac2be81671c453e4e1fb914881830364060424184820d827bdc3c5061a36fc38b8e989edf16143818f229ec7355465b852f1ab93d761348e9e905304247f7465182d220a432892089e8f0bf438086538e8e194a7a0c16922e53ce63908d871fca43c413484391e133a242094e9789f2488a6b5c77f0ec51cc61e782611d2e485236ecd9f07ee1b72290c3cf0e2e3f946c3822321e21cc47d782691ad61bec31c852087c70fc41f191f907f2186444f4eeb841a380a6cbc1371b2d3b9630d8e1a9dbb19bc37f869324ee40ec46788cd1122221c7454eb7877e480c75a44a5829e108c2524e8b8c36227c29687288a43150c2904e758e063d026fbc1691bed393620591b69b3b0c141b04d7d84d6485a464cc9d19d605e4667430b877e2324450418786161d740c34cfd8b060692172c0cd05c9086e10d90048fc31f8490e42e58d6e0b947ac4c9b8b0a3932608cc2b1afa35625fccc850eba2fe464d4bf7a3c21f866ce8eb484072fdc10187e09313262467e8d5897f33dec608818f17f139be6678ceb117a05fc64e85171ab1343615782b31a19399e0f78bc89c530c348204e1d979240ba6fbc585241137b674288cb2179373611682371a1d36fe817830d0657305c1c9429986560a626d7cc2721a125764ae837098cb31946d7911298cb1aa426291130c6644e201ec043007a319221fc43f1f1d1cb639686fc823b052408e47e398ee1f8c7d24daf8872130a6c7c0ff1d45304e3438c129afb06546754d7181e644747948fe0997b35f465e85311ae132962988ca49af31bdc28e4d779f6a064c0cb8c3c99fb262467e818f195d35ce0798fc49ad7088c1ab4d69859e1fa26adc44d0b0647f26a8c6931b7615f25f8c6932411282e7c88f93141520d641a89c114420e8c549439f873e2fc450783a915750e7e4d789a3073e27026a7c6f70e6d34fe00887369a63098c0154d2981aa429268fceeb243d346e8ba81c51e5933fe7728d30863f0c7c6014095a12202e488e8095098933ee55b8169162d13be33f866904e2457424884ef016533e61e7835699e70c34679835a99eb058c73a4cf382c640040408bbd12ad33b6022804b09850bae110802a85d30ba4175808499d307541c181ce99cb1d0c3858f091cf522e67168755118e21ac6c488b899bb2adc1df8a52919336746a4475f91921d7a66dc66f0ed5330e3378e1d18f132c66c192151edd32b62ec81d4995719bc87e8c7898c71bfc5524c5598c60aac1578c54995336bc4a4490b811a242a653c3d9083e101a4bec97d192d32963d888270fad324e3f487eb0fa22434851812e992303540ee490b81c6242a056c0df01591be62d686f8857f08fc15f4c8d8e8a4712425c673109508a61148f9e892704f42494c898e3a399a63ac14518e9321e114911689b71aa426d48a3847a228a641c6971e8d320601f8fcc98fb050c9244c7b84c23ada062c3cf018922ae3488e8a8127024c4554c77811a38a2637c0e320f131a66808195187d22ae45580b298cf19a40f9845e98bb32cc0cd8c3e986f30dc6bb8c3908d235aa028c3cf00a1277e4ef8f5d13ae16744f049df93d627cc2cb89de98b7454c62d859b0b322d5a62dcb610b3a2dca33ece131c3219f2318c631119530de62d8c3108ce30da62dc46b08da35a2627ccff19c21afc67a4c459a52470a620c145023d301e3378d6e8bef17dc620817f032a301a620ccc50312304261ac9c317ff26e42cc89b6928303ec4a042e585ca0b8c0424bf797ee2ffc662819719a52ffe0be818b19f12fde6748ccd02fe355a5f7cc9519621afc65347e18fc22fbc662818519152fbe7ed819118f91f866698cab02f233e22fbcc3919a605ec67c419f97ee17dc0cf430b86161f845f78bff033631da5f7c189030a2fba3bacdf71b490a7e14f8775190d0a7e14f818d032230d2613c2052005309680786c4983b07d413b46b581221ad2085c10b19c52fb66338c691ae526264c48bed191d26260c88988982707fc2fe4c0d81b2039462c4c0b9f8a073a5fec58d0bc90a5e14b8cfb206232324b1c0dd01be34ca1efc3df19d51dfe4b183b68df30f343bf87810df23d8a5fac193031e2ff25f9c4cd136922ce4598cdc9283250404240178b5a005c7fa4bf1873a0e845104bed832e32724c4c19d19d525f60c68c22917b05e40c78cce91571a34142866a8fc322ac185817f032a2fb23b9c6592461001e06b80068e6b274426689dc833f30340cf8ce486eb39bc0b5430b8fc225f213ec38f0771042e64b81791995005e7fb801681cf039c085819717e9042e604819f19bd039e68f8cdb032a3062003c141000d005e00b810b212209f428685c101ce0dd4876809102120e040bb427d8b820dd4085830b0bb609f21bac5db0b82005c085909121e50c9e183924e861717343c285c10216175c00b874b07720eec18383270e6a2fcc1c3837522d60c2a1bac74b0cb2198c3b983748e6b1e1400b83b90b8245b2193c785002e0ee42e0810b228245b214bccc3195a063461d410b82160a5c19345f7832e0654612432787a615a42e685db0f0a0c9c2aa81030b82) (ReplayFast.packedGroup 6 0x1aac49a8d8489a30e843c885210b0e2bbc8e083fb95a62c52185c30b15760c2c59783fb126e2c443868b05214a1e7c46f8d4914ad0fee49b8b7514f21c3454d8d488617134418583fb15c22b6c5688ae724da18aa1fdcab30b0a18cc5638a4915ae166c1fd8e311e260e9c55f8a1114822a12319c585148e3c1c30a8acc8a57380c1598f5486170c2c29585391625152637686e70dde194c2bd45398b0a0e84583924d0f3e49d459687090dfe42347128a951446290457c452b963a0c2e1d0830b1e7214ac5ab8a630dfe09641df88f28a5716141d0870d0b323c1c6da8a6686170e8457e869f061629b45b98259077e1dac43b86ff0e0a1bac33a8a2d1d8e22ec59c858d148214aa185ca5107421a7c2ce870d1a92237412c83bf11b2366c8da892110ee1c342ce830a8a572a5c4878aa5141a367c78e81ff20690c2e18584a91482286a290c59d07f62c62268c3b504b90c2e1858db515190ed638b83738f2215a476d41b98f221c5c749837312a219042b48f5b076a16342758ef10bbe07a40dc8ef712ba147a254caef1b6a292a24bc7910c6e18cc8248ca111860dcc09a81e7128a05921fdc4091c123dca1bcc70523c1097e1df87e084bb097c12e8abb06f216b491f8ff486f316b4588894324c62c6c59080bf1609097612f83fb15620de412e923d1b7109762d683a124c62c2c3488b0b15f62c3c493892b04b90fee12f83fb06f22adc3378ab3157225bc55743fb84be0de41fd8b2516022c5c1d085850a5642921fdc5ad07f60f44931849707421bfc93b88cf112219bc32184a5946e2c5224bca6507421bfc93b88cf11221c243378afd15fe161441083fd8c3635ec296860287f719bc1d08b030c862c621bcc7871b71097e1bc825f07fa2df45c18adb12ee25ec5ad8b7b1eee0e8412e8b8116ee16140b485690cde11442f58c79119e231c4248897245e21ac519857b09ee0fec5a0858d09490fee26689150d820f9430c854884bb17ac3a0866f0dfe186c38392771c36233c4668891112e221c8cd86030d82464c394822b07f6134424b814f0f4a2274401825904ba083a1fec25f06f20ff45ac8ad916f236cc5ba893702d211442548b7f0812236c46c88871c563cf42be857f0b0613dc3718f1d255d12a656c8e7b16ea11440b488d91c563cf42be857f0b0613dc9578569094b0fdc28e43fd84be22e21bdd235094a464a12fc3790a420dec5cc8b6f133a2ba45cd8b93017f100434d870f0bd613e42cb8451214a21c4437884f1122216c25484a3126222fc29a85390d7a133c30f9119130a32343de825f017d0dee290837906f62dac57283a107fa38dc592462b8b0a38fc295c79f11a23dca1fecb6b172a100434d870f131e264c3928b8d09f216142cb84511c7e262c77e887110de213c448885b094622fc7018539085e036411781430c550dee1bd8ad1156a2b8420085971c7e21c442788910bf222fc80c8ac486f70e841bd83fd0a5619bc3219031172114ae337864317110ff63378f770e822d9c4b4896516da1c3c37f861b1c361d4c46788cd1122225c443852b2336180c36091930e520bf411683fd01ca15662ac908a86f70e843378d91074219bc7bb8b6716ca17ac38784f90b0a05a473a8c7901862a7446788c7112221ac911837b166e0ef47f3820d20321812290c52110ba2da434f8ae3171626966dd90a490bb0de42908f7710ba2b3c56f8451156a328c78a86190b0639e4561485d9eee24dc3868ac88a430de4290885d164a1bfc75d8add16be2e141d0869f0b3a328c6b786190cea39e45a2485d9eee269433783a11bee21742ce8e211ade23745c3884f0802328c2fc86191cf22d1a42ec70d16c23b745ae452186f2217455a86990a422b7456585850c29148634c852111ba23644278e2b155e16742008ca31c7e17e430c8e79158121761bc885c95a74064651485d90ba2c041d08f39162d21767bb83a10cde1dac6fb870d15a61674710903b11b21b8c381879d0c7e0f3c58a885d15192b4e6fb8afc90bb100442e437986f22c4c58888b995a62dc456a8b550b0a0e8445c4ad38cde3f0c5698e33158d3f0e1d08afb16123ce62c288b886f30de4597926d16522c1c3378d918c862c721bcc3791b222aea78fcd871e3e3ce26c8c70d164e2c14349859d15931da454dc8d91c562c148528b1a86f30de44d2cab70d26148446c8e2b155e38fc55945219cbe3884564437986f214845928b170c971bfc75d4521874219bc3498df715fa364458c43798a420e841bc83bd077e192c328c5851d761b94328464b94a2088c7f343798ad20e84386876d15fa1674710864b11b2366c3ce837915362692792cf2515dd26964d2820922092a6e1d08e131f8631e23b6c70d0b0a05a42cc876c8a431c3454d903314a215a43898521225e361c749802707c218e482350a58b2e3d02851c67123cd384e1d0866f1c261dac46c879d0c7d423627c81690b2e3d1c7a0430b87320c2a81ac68d015d38de37f8b8d0b0a38dc71f503387423b1c3b5866f154536462ce8d6e95371c342c281691bee16646c88a9a95070e9c1d08a82a06328dc819908c90bb1c3c7f3885d2025215e42b9170a01f4154802c3cd0e3a0c347258da51d322f222c9c593097d3a867508a36891b123446584da9fb70c3474c877486f70dec8c44fb589f2165c7da8c049fa3))) (q (q (ReplayFast.packedGroup 6 0x13865838a23099a22ba26ec259077e3eea134c58f0f1a15a47ad8d6a84bb1b842a440c381862aec12e8ff704d10df67f6848b11963aa2134c25d018609a217cc1ab034e4102134c5ab06fa03348b186b704d20f3c25382d103d2079c17c84df0ba6176426d8669059a12ee892912885f3129c1e786b7019a33b472b9111098647fc333845d227201dc46584bb1d0a459c74f808300260be489e8c7a89b716ac91c8e8913350b461e780cd22aa074c16881d486fb39544708b2f1622295c58d8af7077e160c4c340c384ba3fdc061437b8dfe362c3aa858515dd0ba637f8b0d1616148493b40c385d22af412e80c305d2004458984db165a2be42c386750dfe0e843ac88c710d63a5c58e42e984ba030c1be82e884d3138c2d58e5708ba03348888ec119da0f3c134807711961372174c37b00231e44174801086fb0df406142e989c616ac066911119da1e442b78c6509c20ba2008c5ab09c633b42b785691b5a3c0c008873e86fb09742d584e319da136c1be80cd079e09a472b8ec12222232c22e807709bb3a7c7428eaf026e140c0ea85d50a39136e2d584e319da1aa433f84db08ae163426e8ddf1b42232c31b8da9010a15ac2f0437d8c220df41d08a4f0ed619d457646118b56138c67687910e2e15bc2b48f031a7d0df61be85850b0e2bba1bec3a106fa19d43b58a551e0e2942303c6351c9915b637f872886fb0df452e8f0714b50df612c83bf06fa2bba29cc99703c50c2e382870d15ad030e061825d06162af41bdc37b1561129e39084a686f72acc3258ab886172af455b869306161b641bd8395073e2a04182836f1de90dee63c85850b0e3954560430b918e3624172cab11cbe2aca061c2e5018609741bd830a8a5313645fe430b96520c2c5894521919e2244238430b874216ac59686ff0e1249dc46788c7112221ac1859163079e11c45c48b4b0b0a05a4226897488e31a4430d919b0c0608341fc896c8617296412c83a10dfe49dc467889711221c243378b231f9a0c2a1bdc2e501860dec59286ff161a3aec58b437b84ba0e842d5869308e20dec8b183cf15da2c2c58785871156186c2658e1b05a647fa238c69307421c346fb8b191dba2c52172c25d08e2030c1728b130a421bfc59645218d5e16ac58e858502d213e44848af909b216348b785e503523352172c721094e14841728b0c8a430e84337876b05ca293a238c0c30f250dee1d0866f0ed629c4481890514de29b431f86ff0c36161446788cd1c3625e46bd8891112e221c115837b113d0b461d2810f1d3d030e12e82d101850c3e2b48f048187030c238894b061d11c6238892d061d11c623886931ec111c66fb8935061f1c5c2b48e931e061cdc31e837081871c5c1d084a701862c4c5868cdb149d0bee38b86af234a15a4749856d1e060dc2061c717094e1abc1d085ab05ca2ca452c8b1d04b2161427c816906fa31e406183bd118e404443582fb05fa488c7648a9515f21ce47f384dd0ada3e3a172c3a105ca294c67d8b1719ba1dc475a42e5874219bc349876b08e10b4612e82d10e2e0e845898b0d125a19bc349876b149e458c1e784a7061e2bb45848b0b1d92161c7b285eb0e16233c779889105ca2862168c2d104b90b9606685ab05ca098426f9129098608348cf42d18e2e0e841689163094e13442908b1d15f2161427c8faf244514861d086510e2e129c1e79163019a0e842d58b17126a2c54577866f0d26161c7b288cf118e22446c48ee3061e14848098fe7026e083410f860707f22faa290c5eb076e2a3473a84f70a5215a45eb86fc861f0f3c2d58311061e3a7c22f83a51cae17748a544a7a1e209a2168c4a705a213441d0825906160efc5948b1d164619bc34b858509f217ac3ab8e750cae233c54a8af911220ef4065c4d91296404c7f38137041a181c30283f90c32206c0658cba86170df418544d18e1a1c3c59142d185a2129e5298a590d2611c66fb8a5085a30e8412c82d1077a0df458b8cdb16390df61d0858509f205a4061837c86172c5c7098b1c85a30e84168876b077e19d43b68f2485a3096438b86af234a0e842d58b29163a19bc2c284f902d21d5c06188c7202221ac17e88c112ea2a5457c844720263f9c26c8d9684bb097401b825d061611c41688b8316de2e4c57485971e8221d446a8871112205a427c83cf24da129c5ce87091e8e2aac18284d1147a09541bf86e50dde1c242cb8f4110de221c4388891227e2e6434d88bf1de6186473c8b5089a3098417382cb22ae08347018b98894f268435587910e2e3612168c4a71575094620085eb09f230144c58c3f10e202f412888911dd60b42253cb1b162224dc582903d1e8111c635584a709a22b8456d8ad11c7e21c4424926d0c562b9c33d863b0f721e4481c86d307ca2b14265847089a32acc55885851e0e2ae42c287911d7e3b1455a86990c2a16643868a830f41129e29084d116260f3c2c283a10a722c1c2288e3f0b2e21c43cf884f11a249d41da8b2d14461bfc25386470eb114e63c885388a432c74268c4d10742148479c8afa8a4305a42c283a11e0e222c3cf92751e722c0c50b87910c761842268cb0915fa0e84355863309a23b14290858715de40e430c91c119462c52320c7171d2518ce57e83a10d56134431985211c42161c46c8aef0f3a2a3445a8d9905ce286a319c4d10e2e) (ReplayFast.packedGroup 6 0xe7412e407785ca39542c780510b3205a42d5807715e6138450e8583014a334c8a08c2880ef166427c870502d216ac349920b1e7e23642c18e2b142a15f41ce84470952395c2ee80768643163c02885990e0a05a42d583b314161d946ab8ccd17ee19742c183a51496129c4cd42e580a20b94382805102d2163c7f1839517ee163c2d5892d149e01dc25380cd242a1cc42ed85dd2272130c28184330a390b9672a859909f21c140b4858f1fc612fc1ca8db505ca2a3c1908af285cb166427c81690d26482c79f88d90b0638ac525895b0af9083e06180bf00a20b941bf80c3017e0144172820f0f1a0dfe5928693161e05a43868f3f0b062bd450f9163073a2fdc52a42e580a21a2c6fd878d164a1a4c2c784bf05ca458c587870d15223b1c52a42e5961e3cfc2c18af480a301448118b1685a31a2c797426985b2293a028c051161101de25382d080a316ac2c780771b1a37ec32c868b012a09a432e86b90b5648e472b843509ca033432f865d00a20f3c65884ba84d31ae494282f11a7234ec6118189032a332c67181ab034e06a465a91110a5e32b469a40778b1e1e3472a807704d212fc58c8709163a1a4c58c87470b562bbc50d867104aa0b9452884a7079e2c5416885eb08e2176c446928109b50b961ce86710d26137423288ae84d31e341348b1d0de21ba427b858f0b560dfc17280cd094e0ecc16887650bba44421bfca8d1d8e294203bc78d0b1e01dc25f826909ee1ba43788b1d05cb163c7f183951f6e163c2d58749126a294439883cf019a129c09b831105a2075c37e85db105101de58c8709163a16ac17285ff1632186c5778a1b0ce202941bf80cd0d6e0b4404a85db0bba30ec26d807709850dfe5289285077e19f2172c6b915de2c5450d84a70d5e02941789285012a307a134c26916322c74546870f0bd61d1c17e87010de61eb4672889111763a2a134c2690e122c745468ec7162a129c528426997222a945c3870d1d8e129c53b40bf81860dfc05f80c320462adc06180bf155e2acc134839905ca2af405f8ab1017e0c2c2cd86950ed2236c42d88dd1122030c2c784f908aa2ae2101ca07120e1bdc2e085db04050b962c78abd0d2a0c2c17288dd11b623644058ab11c56166c816839508a21a5427c8f150afa062455c83b1141e2914290c67305b2094c13c43b1a05a1a241d880af910e245c54087011b3e3c740ff80ae88ab28dc78f8ab48733114434a8ab107322af2229c8d9031621b21cccf150b062ab2107c5691eb6083a05fc0c3017e0dfe3c28db886030f3c8c7425f8bd6339205fc0c304be1d242c79023017e0dfc5b58b7d073212fc6d88a39164a0c043848b950bd6100434d8b8d214a3bcc4388b4d112240643014399a0460dfc5be8b6b1552083c1cc8b250e1242345c6437f9bea408c3c68b250e0a2c0458b925f11b22c3471590a486433d1c74b420f8b1e1e346b540bf8186083c05f8db10b1e12fc91d8b0706421a5429043218d2a2e445c08a3b02d211446f190a4817f163c6b5825f0b1e1e3405f83b321ed02fe7f1839516262c1c58e90a510e2224405f8709146e42342d98aa6817f266405f85b3172d0c0e7859192841f030c190825f1bea163c25f87490f1a083c57d8b0902d211442cd8693161e286490588dd11b2366c49f420f841e167471088dd11b222447158f41163228dc58a83019b0e44bc1f09072841f1c3434982a515fa05a427c85990c9e397c45d88dd11b62364448885b1c56366c2be8453123e248c5818a170caa11541ce837f0dca0c041818f1f0f2e2bfc3fe861b23264a4c777820e8643030c2c78d6b0186097c349858f0f1a0c842ca85c10c660ecc3b2902d0c5618445848afb0ed205a422888dd11b2366c49f8a188c6718cc57d8b0f1612482c0b4845111b238ac2be857909ee160c28e83f715d918ce7f183950d261c34319876911ba23644488e2b1e8218f458c432181861e3412f858f06420ecc3b2902d141618ac57d8b090b36355c2c18aec8c571a4c315859d1c42237446c8891112e38ac7a08b19146e19b432f91b9162918ae3498afd02d218aa190cfe3072a18d457d8b0f0e0a2c240b484510b36497c46d88d9151624b44098e2b05fa1c042bc858306422bb231acfe3072a18cc2ce8e2111ba23644488e2b1e8218d431eca370b662c5231ac59d1c4223647158f41163118ce3498afd02d213e42cc8e5f11b238ac6cd857d1512195479a462b95fa48242c18aea8c231b9c3828b73167a3bcc51845499ace36040d58c6889334864576425f8b1e408c24c8b2914a6097c270c395073a3f8c50e425f96022c3467d825e8933163c4a984e12256126481683952256163c5968521960e2c4c58e862b02d2114485284bf10e221d46ec8a228933254c24c8a51149a26945274499a05a0e544a98259077e193437588a50a421c1475b855d1d8e05a446e88110a924a147cb8a1b15fa19cc24c922e8a9312fc54644e18b1e09a43088549165a13845358a7314c229ec266870909f2165c8468845148612fc50444e18b1e2be431984bf09c118ce583862b96262c7454a8709211918461ca90f68a93254c2a48a4b149a1124528925b149d152612c83bf0a92148475b81690dd6201c577867123ce48645144549877e09642c784bf0a421c1475b8ec702d22a648518a968a43316c6db81691631)) (q (ReplayFast.packedGroup 6 0x45c6dc8077022e09442d683cd0cb6005412e82a7a47a16145878afb0dfe484c46788970cde293c5858979054e323212ec7890b0a09741728e3f0f3e23447a18a8e85cb1e24580425d8b0a16b41e6865b0cde299412e86ff0ea20b4646788c7112221ac38484f922da059c2bb83fd12310976337801504ba183c145c7031521097600a8b0284a32c241288db90f122c5c1e68f2d15fa16b432d8015002e09742d6858d120e208a12ed2850d2a180c58c86ff24ee386c467861b10162d0c51a921914e9094657e8db90b5a0f3432d80150f120c8458b866f04a2233c3a986d918c5094644884a51631080e30c900282d328dc5a1411784a22cbc1288b1104a20b4403b811709f224dc5828451207e3e1a08bc25105a205a403b825d165e0dfc1728b110afe160c49b832b160a045c52f820308a9045e49b85830656045c582420389d619941388ffd20b222d208bc45109f215fc49b894715ee080c90e828b022e21c49324203928e114427c88d91c56080a195c70d09f215fc7968d1b22ea0cac0d5921b16c50dfe49b8b1114ae13e43868b0506560bc47738451164e2884339825317862312195c4511e5a45d41de81671a3d0b961728b1084bb0944597825116220944168816900ee09741958a57126e13e4582845106fe0eec1d8828b10e2136a1d8c3bb09f22c1422884e124390dfe49b8583160a2bdc275867f0afe0994228870d09f20f1471181671d9a15f42aa886f10b614dc29a812b1d9e251c24b872119e50a2e448884f128e0a2c31b902123f63264650428b96423b3c295425d85a20944145893702d201dc1bf8b0508a23b9c1788b2707760974691437f89f224dc132845316090cae168825105cb0a2c30a8b0484a30b440b4807706560dfc1d88b13060e3db40ba83c91e5a16145838e3f0f3e23441fd86ab08c2288c33b927b04a21bfc5cb867b0c5a490c17244618d5619ec31d87b91cba40e423043fba2b60e542c283c91e5a31e47c58a38876312ec03b432b85a201dc1bf84bb07622c4c52c8b071c7e1e7c4688597144611442c287450cee49ec19586e310e230121bfc2d106fe2c4c54a85851f6a2c1a1ccc65f0d024a0a1bfc2d106fe0e6479c839d874e2a2a1ccc39d05a10dfe2c292591d761c0c544432ba4f61b8446b42d196360b4458e42e588c23972168c07705ca0b4457e869f08c62c242ce926714360ea41fd854885a301dc1728afd24ce0b44185caef1436161c7c642e5963a01dc1e28b0905ca2bf41cc8265064244c471181730616243c2c683f71b3e304c14987731c2d0c2e71088d90f3a31341bf8b1685cb0c84172416980ee0c2c254862b02d22cba128c5970e8a1a6c12842038afa059c08bc307078a392c7ed877d06260cac6018125022d05a649b83070e9a2c44582816909f23884228869f11ba236492d8f15101638ac57b857f0afa059c0c491751eda288452b8521164e0fdc10184ef1bfd18ae2548077061618ac2c28b07162638fc3cf88d124ce3e34511462b895201dc18584bb8b0a18ac3198a1715f60ea425d46338b0a114479c869f07523c5450c462b8b0a3cb48ba83bd0792059c315859b1936393a315cafb130e2932254c4a9163515462b48f9c89532c7425485508c233e2c7b98f65144d154657e8b090aa2180e1d48a1a8aa31a7c2ce85491c4223643ce8a1b1f16161c57783fb9e4a0fea2a4ca1b23ea2c62254c30b0763499c03b430b80ee0c2c25483b1165e24dc1dd8b11160a13e4710845109c3236471584db9cc215f225dcf8b09f21c342cc8e94895301dc1d884a882d324dc5888b0509f23884228869f02d112a61858265165e2c44582893708ab13e4229ce2108a23e7a1d8c30b0b0a0ec41d38a89152a2a2c7168eba87630c2c2c283b1160e2a547da8b1287633ce41ceca891ede2bea185c30b16360e665468b09163a2bf450d920f1b310c2e1858b1b06430e9c546430b96360c2c57e8b1d06421e4c1bfcb0924860fea190c79105a20c842bf837f0db22a321bfc9831b3e0fdc2b481ff206a1472190cf4318f22a8a185cb1d05cb2bf45848e2111b21e7492e8aee85a3231c6c48e2116110b363868f1a84bb13e4903816988a63c52061c6b1059902be2cb868280ef02fc7fb805180a202fc06180af00ee01440b48ab080ef2b8403b8a130b56163c6c68dfb158a19640528583012a30f2107c5991a7505a605780c3017e014403b8d8d155a283c05285ab0b1e37ec55986590b32160c1cc40af80a22ac40288abd0186014403b80c30f1e014405f85ab06fe2adc5598d5b155901de558868b1bf60b44559878f157a13e42cc830b0d16163c25f8ab71572482c46d88d91c5602bc4b08aac80a302fc7fb80c3204601dc5898077018602fc107897f00a231b46c68b29144605a457c420f818602fc028807704ba48ec5948a23041e05a6339825502d23a5c2c1844d014a1aea12ec0510f1a13e40b48b2d0e12163c7f184bf072a2a547a38e97041f395457c40778186408c06180bf00a2083c03b82e51b1a0c8412e4399812a30e2190c2e500ee01440b485ab0b32335c8a083a50e0a163c6fd9093064236042a4865d072a160c62e8c69077a12a419481a71ece1542172cc6d00ef01442d582e500ee09741bfc6890b2225548bf90911ada45bc35788ca84bb05a45868aed14321a4c2c1844d1de6) (ReplayFast.packedGroup 6 0x36fa051ca7d14a22c5c50d8603162a028c4678e550615028e12982d9101620444489219056e47cc0518aee84071c5c2d587391eb60bec12184451ebe33fa0ffc0cd1d3e0c041f08bea81970f147258f2d205e0b947f3820d09ee2c4c5948a2316462c74268866f07521a442c28757119e231c448886b0c0a032c30c8af9017246cc05291690b9a176c2868959181d068e2c285991e0e1e841d48a1e8343161481b861080f30b6434b86730e021c2481286c31152229c8478809063209da008c079022e01dc0088203061a0f148dd817302ce16ac5888947163613e42cc81a303fe138c35483991d5e3af430c824d0342111c334845f0afa37fc43883bb050e22448998c671d062c820ffcb1b03fe2c9a0d1cb1b162216ac3c9828307fe0bfc53f81a315ed080e03c8b2e802301e408b820300222c9a101c077022e01e41018b2e834711340d1420396220f1418691bb02ce2c6c0ffcbf10b06395457b41a39636496c57b411b8052105a051c0bd07f235b203cc0790146045c2d5849500ee046c0d1858503fe138c3548ced06fe0ec41ce8755118e21ac1ff83c5061a0e648dd8eaf1d7a059c0b9824d0342111c334845708be15ec6ff86e907760a1c899820283ff01dc08b81a30b0a07fc1d8839d0eaa233c46688c7078a0c344488897110e36248dd81731c960f142d58b0d161e24b4337855d0e0a095c1b1821d1616466c8b882ab05d2293a10ec1731c960c341e28721054e415c1ac860d026a06ec10e8f5f1035095e496872b232618641538b0a83ff16141958f071649068e2d581a309c61aa467681ff0c6e181c1e2830d1c960e646d491bb1d7a06842f3817308ba117c67a8221844231120d1c3c5061a46ec5848a8d162e0c8436c88cd110e1a4c386870302e60f1472585ab163224d476e8b15054e186466c87290e56132c2aa83630bce069c82b41a1898a377417a411b80ee01e408b8b1d1caa0df203cc1170022095c051807903460ac408b832b0b5601dc1e2830d2376059c08d407984ae096c0d1811700ee0b340d08079153d06862d5874d03410b3658486d9119e225c38186930cde01dc19081170b560b341de807904d63b5470686b705a6246c362830d09963be472b83bb050e44dc22f42b185f6045a12bc25b022e16ac03b874d0022068403b81170146096c1758011163a16ac12b826505622aa45be870309f2388c0b38909169a136418742b1952a01dc13285ab1c46059c58987030b0a0bac63c88d10fca13e448483fc84b7045c05182fa84af0eec178928f1a45028e1fd81170b56125403b80a30f260ffc1d381ff078a0c3470382ff2376059c101c585040616143818f431d76233c4638927161e293c585892b15da22446c4869d06f217ac33a8909101a13ec27e825b04ae0ac43cb860523e620fc310840284072a447838a8a83ff0c841ff85ab09c633b43548b0908160f141868e4b073246ec5288b1516320dec0b9869d119e22440ff83bb1bfe4154334802b09820f841f141ff8e9a099469581ff1cb608341019292881716ac17f43ff879245146ca43a780ee045c2d583fb01461e4c17f8b1d06fb2cb45898af90dfe13e41e2830d1fa2242217fc6a91da2123471c909081470fec08b85ab00ee1d343c880a3034309ac76a83c91c1a1adc48d830d1df20eec13f845d1d3d028e3c8811700ee068405181a3962e2c347b78a8e81471e442d582eb15522df44ca8703171a161427c8755118e234443587e5078a392c38b8e1d1fb641540b383bb121225d40518b4c83430fec08b85ab00ee0f1418691bb02ce102c03c811b1611028e22384d90aa216340518eb28237161438b8a8b074e1b6446388d110d61f946d284f722d20df457640a383b246fa03cc077022e0cac190874d0e2e0f141868ec91dee46ec5468a5100f2161c72a8aee80f31b6446887e5119a381c38191dd078a2c5449981670e2e0c3474c8e4b0e4a01e43a085ab092a38742b481eb1b4a13dc84782ff01460df457740a38db2233c44888c70cde1d0408d80a3089e096c87d411b88960ffc87d82b123e5028e36c88cf112e21240b387950f2e1fa43dd80a3132e14e4755811b029a31d40dd8c4281471b6446887e5119e2244381869303460684051811b081e0aac16d88b70c3a1e62207cfb11956187430f8ffe88170c348dd8167163a2c4c175858518f223443f288c710d613e48b483fd85d62be41bec4d90aa216340ec81a301420df2195ce5506550fee03b811705ca0a0c3c943b18dfe1c0c55042838b56138c67686af078a0c3472583990c6e181c8dd8da902e60a9c3668283077637fc82a8669226a00aa141c6070e420c34357874d04ca44c4695913304423844149828306b20d840aa894086ff16147918f0705150cae2c28693129a3c8c3818a8685d70e9c54a42e58d5e1c4c8d285ab078a0c34764862f05a31c8472591b721420a9c205821d02e604dc67342a78e4246dc850840f05d50946744841a822f045c6dc8251022e01dc58d8b110f1200545958b270b5a0f3432d84f9160a2c842288597146e223471591910af9094608b85ad07a2094212ec6950c36469a128c11700ee0f34128825d1e5a36e42d683cd0cb6005415387890b0a16b41e6865b002a0b4450e8b0114a6165c78942d18b0a299417286ff05a2484a172c66f1606287c1d4864284bb))))) (q (q (q (ReplayFast.packedGroup 6 0x166c2cc8b5480e72d7c2ce8b70807b068c03b80a300f21d743ad878d0f1e459404a8383070a0e1c059803d02ca01cc06390912212030a063c75d0eb6044c5fc8e77037e33e48c2813680e7028c059878f0f1a0bc408990eb2002061c64a8d370322338201ec079014601dc0d180b30f1e02541c383830eb61e348b282d3007a01cc0b280c72122030e06190ea818f0b4c3ad878d0f1e2fe40e1817a8167044408b403d834601e4051878f00ee02540b381cd0d260e141c1817502e61d743ad878d22ca4a1448080c70222059407d909122b243ac059900103ea07840c3823705a62fbc01e8c4f005e051c0c887a90c4635fa0f0c11105a633040c3c5c1037e3fbc1ad41658706150c1979057026e0d5a07dc78f02ce073494281110d26031c169818717f20d8c2e085c5037e070c0b2848b053e0d5c07d86bf087e0a5a0e6cb0d162e2c047618e20830f1e343c792850d262404063870502222fe43b485c511b2123c14f8e2b088e1afc2be86e3202904462cd859915f5030e06182c90d4e416c70740c7818e04420bdc2c9026f416c71a4095834601dc051875d22ca1d341e28e4b1f0e388c18981e10cca19a404a909123ca35c40e6813707dd02563c782f10eba05ec04a8187022102ce31c848908b6378403e80b282f7080c0bd819502fe30020bdccc902f6307a101ccbf19be062460441878d42061a0ffcfef0195068e03b80a300f245943c7878d034507d6034807b00fa19148c5822107dd02563ae875b091e171404a41a3872a2c1c4a58b13163a288c5948b2d08a21a5427c85970ce60f14725900b15f2068c0b38173070e15f4438880b1122225c51b8b23231639fc0158a59183a44ca0d1c4f914462ca42cb900b15f20f141898f92822f488457e4079814601dc08b8078830f061c063d28505b2031a0c3cb0d03ea2c5a08bc3c50b1e43d203cc07700f2028a065c36106b602045de40b99c4e2892052cdff0cbe163c3b2409583a2150c0c34079a04601e404a85ab1ed207fc1e28e4b0172090c08b4079812a16ac3c7878d22ca07fc1e28e4b0172090c1788111014a068c53e80c704061d140658a8715da2bc457a83a309f2186c03c41ff8d12164426c895522fa232c8488d6c812b408c0ff86af0b561d347b48219012a129c08bc21d02220bc40d186a104061a84063811705b2083c576421d85e22c5c50d8aef250a47aa0ffc6af0b561d343c783c5061a129c3908e99239e07fc10c8095022202940d186a1018e080c12986a10e8a1c843a680cb0ce60b645438aed0746166472f8bc11a42236444d875b088e369460b866a83471d1454a8af914462ca494783a3034502965468b1d162e286c57783a30e864a1405288af1742306449c875d08ca307a10cc6af0d12164426c916f1bb642447fe4203961a07d667e8af281970b643a280a517423084065859907462a2a08bc697018e0b648f5411194b2294c5278a511ab6292a063ca23143233f450a40a380223fdc08b4011822e16ac03b801101460f147968ed90222138c06381f504062cbc53f8b1114422c6c5908af714ae166427c85eb0cf211341298e0112c1080e676874d04d507fe1788ed50c26086410f820282230f1479685ab165e2c445938b1b0d261664088879319fa2bdc8b18ee705e234ea088cb11078a2c6c2cc8b270d263cb451089470b561d3438b902f1fce0dbc106811105ca481c67e81ff1642237457b8ee714ae4a24408825307f20adc05e8d6c83eb16ac2c69142834702945d080cb814a113449c40a38022045c2d580770e9a028c06581f509c633b41358077022e16ac06382ff1c0e0f1479681a30439031e2d583c51e5a095c3a680c704b5087652a8a4f0c9629420d1c21d0cee0ea43508253049a16140d18f8b15da2c2c46785eb1019093610e82530cee0ea435484e3062e2c244978b1912660c2c57788cf119a0294405888704f236ac16b82d50c32093212bc6a921223b4404a41f581460f1479685ab04860f14796821d0752095c2c28f8b118e36240fa8a53240e293a0fac3a90b0a3e2c4638d89119e225c40586a11cbe2c3413b9219109607d486f8aec84af16ac5848a51162e2c6449a870d0d420b6476e8e1b162a186412b421d943e286c3258a18819701dc08b8011014616ac3a680cb09c633b410e826b84d63b540668613043e4444695421d80ee045c00880a3043a032a12dc5ab09c633b431b860720e636a414140c78b56138c67683c50e4218dc30382571b521b34063808506da04d46f4421d8b56138c67680a3078a3cb45898a23165a2c7452c867704a61bfc2c2927b119e2334443821d04b50a0e91685090bcd096e17f8b2315f217ac34e880c843b1c242d5872104ae18643958363043a1dd212bc7211c960f143a682a705a20db4088424d8e121bfc2b6872b0aae1562121c26b1daa383430986b70432087c48d82039b063d7c22f8e56819716ac1e28f2d078a2c4c5948a23165a2c7433783a90e1216143ab88cf1122032c52c83c308e22c8a065c3a90cde1d5c46788971016486413b884b15f207d486f40a3878a392c18385ab0e9a1c5c764902f1fce0dbc74c811104061e4406582e51c0e07fc7f3820d0e9a0dbc38b8111060e3a647968a7d0146161412183a91f161e844678599101622445868b0b116e186465d8499149d090e50c920902ce) (q (ReplayFast.packedGroup 6 0x83e10789c0854f407416b89c105ae270c2bf82a70bce1e4461a89b313720c2c19042a780260b5c2dd82a70e2e3b6a153c59513860f942bf85ab067227244f689e113ae0a9c771433986720d64324866f1e2a27921acce2f073a2762190c37f13c90c6632f86650da50b5e1c280130a1e406c01e417b8cb616bc0bd42a79bf224520b2c5a70021004e0b280130f120dea0b2d01d02c90a664dc8e31136905961c289c1002605942f38791070a15fc4e1820f937e26e478389b6834b11747ae41658b4e0e140b289c0834306944e441658afe004c1c285bb0f7216542d58165138505a64e789ef1c62276a0b2c67b204217d430c81650dfe030c1908e9b1c1210220b2c9e713ee328c4ed40c393ae27546e489c4802b41541534013802a059459281690b5a179c00989ed139a27ec80e86ff13ca16c47ab4013a47e407459286ff007a004c2d6857f00ee030c1e683071e5a196c7a6820f0ea2059c0ba88cf1122406c411900509ee144460b839505ae0cb40f9820d03422dc45af8e031709068659981a082d300540b28b250afe0e144f689fb13fa3c1c1cc4165802a05940b485ad053227c418c901d13d10c664ff80af93a211341e98ff70cb6277439a80af13f10a660b48165002a00f4009901d007a16b403b80c3079a0c1c79691e5041e059c58d80c3007a01dc1e68f2d165616b432d857f0532406c1e8831909ee144477382f1072a45a44598871099a202c534921914550a6659f8b3516923a84926416982ca15fc1c28a030d2640741b04165802a15fc0b28169203a26e44df86ff2426231c4358299138e49347fb89c4853326dc37f9213119e22446e4825d923235ec296835882d3059400a857f02d227bc4f986ff2426231c6c4920b0b2a4a1a0b4d01d002a05942bf8169250d06964e98f07138d05a633785950b560e841ce86ff13a6370c4f541658cde00542bf803d02ca0e143a585ad02d213fc38d83d51da62e3c7288329071e2c6437f9213119e212444b8afd15de13342248dfd08ea0b4c14c928482d300f403b80c3079a3cb432d8b190dfe484c46788491122069459881691671069657e84cd1c3e22ac51a4165807a004c2bf83850b5a069480e86ff2426231c43588cf112e224401e866f00ee030c1e683071e5a196c107816702ca2bac228860f0af215ec59d86e904b9059637f9213118e21ac4678849089a11dc4ba8164841f0f3432d820e82cb1bfc90988cf109205945a98e1f145d069600a8af5070a16b401e8013002a15fc80e81a48533028414c438f8d6616a460d81c70989069601e807701860f341838f2d0cb606940b3820f9cb20e340e9838f210a19a410741a5834a2c0c2cb8b0e82cb1bfc90988cd110e233c44b866f1af625e445591712326010411584d302c90e864e7830b14010de6383861b10ae49ba181c30306b31c1c1ac41a5889a15e43cf88d118f21b641d48a911e76287a0b2c14f02c900562bf81a5002a27b44e683790bce1e1c4fe837f073340744f2437f889a3c543508699135243e44fa437993f616ac2d689d91c6227f200ad01d002906961bc8399203a14442bf81a506fe270a1cece2f061627121ccc3790a220dfc1c2d01d00210dfe3a58711111e1cec0ad8f170e590de61bc837d8f0e0dee2d685e686f33b4c00a857f1386069634989b9136606944db40158022005403b436193e227440d289e886b31a44906426984d228621a8c70524d10c9e8ba832686731a4c34f89d886570efc4d74321938a271c65189ca86330f1c80740798b3201e2189c6a109b90c3e13284ee825b04fc096401d80460072185c5811c2a398c36f844d0dd2478c2ba4301884e441a17fc52f19010a6e06a8814803b007414d4233887223ea005c23300150bee8de836085eb169c03b42eb83c21d92174cde91ba20d5c39091de84fb1c746f4420f877209f4189820e85cb3e0424942d7860a406c7a48f951cce0ce2168cbc90a3d0b366e68d10848309041ad427f9aee30420c1c6c704fd05f6464818302fa323a105c02104150afe11b82311a090ade03d807f18950ac66ef8414854f2fec0ba802a853f42cc6054297845e1092141c2bf03e109e62c8868922fd09ae94c838a84b709ac12d818b033a31fa13bc2651e5109ae6678c9d030a35620ccc4830331060e45e8183198d06661ef8bf5182a0664647417d82fa31fa12dccaf19aa060c6ac4257992e338c0c88d3884a31364859424d98aa349c68782b318b1090e32f8eb8846b1ccc67a41f183e2471a110c60d252d00c611a8030843f13fc37e851d2452153210ec5431d2108662348e8c841f09c413d42038e9a474a0ffc49f1f4907f601f8c7c83eb200441541e18d161a248a041cd8e4e3daa0c3c723030d00f680e803c8347448415f81f2826f3e4409b418782723e64705409583fa02520bdc4ff244a152a0b2c42d06a104de5058a80822f415492b41118df6032a07dc6f900ed028e0ac8ef6807b00f403b80a30b5a1e141e687810cb239ca063c32304a1030e2da807701460f343c290ac814b4a1458b409595020e84549407989f2354201ec0a3007a3c3c2c780a2807b028c03b80a501461e3403b8079034600f40f481e70bb602541c18385034e375c3ae81fe812b1d748b280951c96432a04ac5c903ce07a40598fa10a8604a400f8ed5019e0f140eb407380e6) (ReplayFast.packedGroup 6 0x4b416242c799c6070467181971a66038c63942c59996041467181971a7216fc69d8571058a308c4c8808b06e90b162df812b178a0e2c26c81d1039e418416282c71fc10e2e6718197199631cc67180d521663162199c7e903bd0c964b18189011611ac6de80a885cb15c40c4808b0a7d08f60968ccb03ca34bc2118531255907060968cca82b734e40a6819701b607743f5815b1a5a1f1c3f487d1221e022c64b81c1196a04148548fdf0a4e34bc0f2c4af0c7107060a681dd0fd22f7c5e281cb1a4e072462c909b1a1e0d541a7851282b710a484b412d82b6070409681971a7207940df81c50b7e070c65a8d3318b204fc95087eb121a1f1c95988ff1846325c28c86b5065e0c94799838b22ba493a0f2c197025a056c0ec8bc50bca079464b88890a1a1464172833d03b2075480f85fa83cb07640cb812d0bca34ec11e81e505ca32d211ec1450232056c220812d0382065c11e82e5196a3efc47f85330f8e34bc3f58c9118b212cc861423d978a149c7df8cb50a7a15147e9415b83b2178c11e8cb51a6a05340e0812d032e07640e18c5901aa07743f587ef0f8e23fc64b815b065e22243b18d0311d227047ba85e90b5a16ac69e89c3049e0a6465c89b285cb0d0c1a381bb05ca349a0e0c317025a065c0e08d2703ca32d41a381bb05cb343c62c82c9059f0acc4d3423d83b206fc2f141e5825a374c0f241c1825a0c5c6e98c97032e0d0c65a8e8f062e04b41a18cb51ba607020f2cc97032e41ba0e0d071192d04b60968d1d0296065c0ec81c1037a071462c8cb51a76035464887e90bc615841e982cf03b712544ef412d9a3a065c0ec82e5025a06fc0dd8d3b18b203542f185e502ae23a409c8db903ca277c1138f5e825b065c17289ab1a3a052c65a8f83192e37a41ab8721047a0ccc6819087025a206413987ed03b637bc06890eb184508f66918dd10ec608f48f88209073d0b960cb831705ca348c3b18835138244c41afc39b135d0b9618b819705ca325c1af81bf1a7604e47fa8c3486bf065c8378cb485cb065c82785431a6a32d43bf901d1b720d5c82b89b7186a270c10689bb0a624a220cbc1d904ae34e40bf8ccb032e348c1978d1d007a0ccc8408317032a308c1728c5901aa34740a58e6885cb4a74848803d0376340c1398317025a32d2149c0d50417072462c407f82be34740a98cb502c234d40ac8c9700fe03bc1498d330b8e34ec29782e50f620c743e98d030f8e082a149c07f02a605840ac815f027603bc149431b9a5e427465242939a6a325c2168c0d1a3a32d41af8d031a86082e249831b062e348c6e5829304150d7e07f835f063a440a1cec13d01fe214c08f82270f96434441b83eb1a5907fe87681ab1e5a1ad20cec09121da3cb40bb401b992e006c6658101030a0e7469c8d3b0ba6173c6998d35007a05242168317024242243e28cb517be06bc62c8c0d03fd006e64b801b035231642de8d3b090634cc24f8c0d219a118c64b85cf034e34d465a81490a5e3a3200dc0ef219a43b40488bc51a7206746918ee9007a371c03b8177074a006c08a8da2873b06142de8d3885870b0c6244399807a26aa1c7c33f0a9d0dfe38b87911d25004e00985e886fb27041cd89aa81f703ec0f0437b855e0a6a1a8c565002d0bae0bd85e285cb0b943d84269808e3b5a0f0c37b0021067e0bd85e082070e7c5f240e7807a16b417a8eb102c9030e74381cb0ef502f63e0894881731d742e680c280a301446fa40af88a201e2039c35113d61c24500405180a226e403980510f0a176c2e090230b1e15a42b08555137a26fc4e189b7186a1a4c382920711ba236c46c881110b6366c87b8537072a04ac0e881cf077a02f41e289af079e269c12c88a1015e26ac25f89a280e701443c285d72046163c2b08167137226f44e189b700f2111c2268ee1136501463c285db2046163c2b08073007a01441bd84bf075a0bac8ad82f1014a039a039c7850b1e15841bd80730f0a176c2e085d72046163c2b0803d00a212fc79b83ad21ea196432e868903c2067c081915b0382131428c82f101ce4a3c2cc8c3721b202e2039c7850b1e1584039826905d600f41d6805084d31e142c7856106f501ce3c285db0b82163c2b5856104d201cc1bdc03d1d960142134c37b11ca0142039c7850bb617042eb90230b1e158401e8051097e3cdc1d690f50792196432e81c105e21314073826900e64a3a1bdc5f71bae32121b8c42d0842109c69a8d2f1a5a391c7ee4361807a269a1acd01d00ed0d363838edc8643099c69842d788fe11e433542b981b2127441342a7828603fc7ea425d8b6e05ea107c6811bb906961df8a50834316ac0d2417b8b1e05ea0ccc19902f905ee00985d11b72030a04bc09720f9030e80e80c3002226e20b4c4a71375030e1c289c1070a004c2e8857f034213cc27884e309d640744e180c302f605a20d0d01d070a004c2e8857f0b1a270c0d0825d041d068619089df06b1030e4ef81a11c62030a12ec4df09ca05ee1b886408027163400940af85b20ae2009c2a70e96004c28d850f015e169438d817b069a3942057c2a705ae15fc1b0837b0b761e2412e89f113d227fc05789fa84bb26dc4dc89bf13661bfc3c48dc924fa16c446788911fee09744ec436186fa0a9a19cc7691cf61c344f143218cde19d44e642a7a03a0a9c16b857f1386))) (q (q (ReplayFast.packedGroup 6 0x34d42b080631a6a170c69d85d91a66006465a801b1a72069c66585710136325c0c28101035e3164606808d093e4aa4755409b803634e40318d350b8634ec00c8cb5034e332c2b885d91a66055c5e28ff5035e013c62c8c0d03c2023424f8eab11de379c3de834b06aa0dc416688ed0f4d018e00d8019196a018c0d3809b1a76027c7fa81e11869027e00c81391969026e00c8cb50366018e671801b032e006465a85550bc60a4c0ee87ed1032018c64b85e902a206fc0e581c91996349c62c815b109a308c15980f31a1e0d1c68e83691a7a023e2218f8e80c7155400d8019196a04640318ce30bc6095c14990790202448a031c08f1a76006c69c8019196a069c6658185221e04042b887c50fba06bc031408f803206cc65a4063a14e316200dc01b1a6a158400d8d350b9e16dc2e58d33003232d428b8c9700c631640dd810b19c6038c95d8cca80c7338c69d8019196a018c66581bd1fea30d403fc0770022410c01e4063828a05e4485401b803232d40238bc50aaa05ec2e985bd1a6634ec21680630a5a069c6978ccb0036150c0d783050a3614440278c59181a34b437e8fcf093e3e9401983551a3a1ef4166910a8037006465a81a7199634cc2168d3b192e0524080807f184606bc62c8c0d093e3e943de87c90036047a03fc02f003232d40d38ccb1a7634cc0a98963030207a40d7804f18b2127c7d290c10f7a34b43d3822721a1018e00c8cb5008e15540bd81a71996006465a80470aaa05ec2e98d33085a16f469d81af18b2303424f808d1d561ef44318063192e05242ad4063803232d4023855502f6174c699842d178a06bc62c8ccb0b7a34ec24f808d181a3aac3de88630a8614442ad8305029e1bf41a58d1c803304ac0318ce3047a01fc69985b90b96023c0bd8045003209a41518c2300ee064c6748d22811f018c11e807f1a66172c69a85b91a7614bc0bd826911d501fe03f8d35085a023c62c8063047a05ec0258d2f0a623f64751407f80fe018c28b823c811f011403f8063047a145c0bd407f80c6338c071813f192e01fc4be8df080ff325c03f8d3500c608f4047858d2165023e031823d0b6e34ec67180e3027e316424f808f1ad20772047c063047a16dc047852719c604ac0c78d2319d201da047c06319c6038c09f87b10fa23a9a03fcc9700c6338c07184cb047a155421685e700fe332c0e1817b18b2012c18d407f992e03fc071817920f1018e04f8d3302e2332c08280630b7a173c69d8d350a5e4a92031c09f02e234e40318d350bbe01fc64b808f1a6610b4162408f9a66332c29385311a5e023c61189630312022c23580a90f5e2f7c17f83011a59023e2988d2f0a4e056466580ef036e3164606808f08c6119c05d82a71a59023e2988d2f0a4e10b40a18159007e030424a86391a5a023c5db8d3d0062340c04d823b045e347468783312279026e01f8143006610b440f408f8106089c20983d71a89018e03f8c9702b234e40b88ccb020a027c69985c31a7615c41928c2301de0ae469784371b4e086c03185270136023c859409b9a72332c2b88c59181a3f1c3f1876703c1023e21b8de1011e146404d421b81de34cc24a849f18b2023c859909120c206d4130821b1be63b7c8744063820a437444088830faa21043df812f00c6016c7d284d518b2118c85942b9820a108424d853321ba220444187d510820ae40978c5900b6419c859407f82e2332c69c8185027a041404f8d33023e1f143e58bdf0f6a0b1c69a85df085a3a7429385311a5e0bfc69684671c82308c07781b7181a01fc1ce42ff897a18e462c8c0d092a3e92163c13d02e2332c0828185023e1f3c43e87c50fba027c69981610b8634ec2b8907f0b120c9463b85270a66118c2338c2318b234bc7be8d2d01de0a9e86886311b5d05c604f8d3302e234b40d48c59181a0a9c16382ff192e06b469d85df11ee34bc2b0863885ff0a9c0b88d2d013e0bfa163c2a7013e05c469682c7192e0bfe28c8ecc858f0a9c69c809f1a6606a462c81711a5a2f1409e80ff0316308c866847d090e06b42628d6d0bbe199421983db0ac23dfa153c1711a5a027c69985bd0b9e146c69d8d35192e087e297842d1b1d062e0cd8fcb21c505c60b881ad1a7505c604f8d3302e2109c0d48c59181a127c42a417188c611a40b8409f8b8e17642e98d3b1a6a34e40a1852f013e34b4214908919963a8c006906508c611b40b8d0cd1845027e2e38d3b0bb234d429785d31a72027c64b907f19960dd4611819b054d027e16383db0b8e04ac04f906d21ae1c7c728409f8b8e34ec2ec8d350a5e050c2e98d3902562f1462c809f199604142b8808d055248dc3e987db031600f43ef882d1a4605c42cf832906ee125410f8076813f0b1c07b815921a2089c1ed804b0ba6176469a85c71a762f14084925106ea308c01680d305fe10c469e90690be242c421f84b1013e00ac18481f3066a0e1c0bb437589024332163c5c71a76176469a852f028634bc21182c703523164751855b0942003494a885e858f171c69d85d91a6a34bc211852f058b4ab4665423d99c60b1416385bf06ea34d469685a704790dd61628ce3032e16fc69a842906ea316406a812d18e6332a1bac2c50b7e34d46718bc5038612d4665815b255a308c293853120c234bc88d84350d6212e48598feb21210b1667185e30bca) (ReplayFast.packedGroup 6 0x24e049859121ee3c3c2e286dc812740b43458749075e02b40499205022a04241664093812630bc062409388c6024c05180ad019230bc4ef810d016216443a480fd0222099c131805104f50446274859108c61a2c3a4866b05ae378408881d3039e257c66b41d392be32ca0e7c1cf1ee230c20e7c101028a3fa47b88c32822333146808cf7191633bc678810102923fa2086c6b90b221a2c3a4854300a2178427680fd022219ac16b845b0a3a418c6bc810d00d23bec1ae828306b504461308267019e073a07ec2851fc10326617803c815b30bc05680c58e464a342a18e50815b028c05680b180a2067a056c0ad09d219941d78395014630bc895846301621a4c049803d13be01cc3b480c5134e0cac16c40c58d721a2c1e780c50b66074c17180c90f0608147d5829c815b13a41d78395185e44ac23180b101261ae40b3803d13be02b44d385b307ee1e0a056cdb7135d028e8168c2f007a0ebc1ca8c2f2256118c058809301460ef4056876f0aba27bc2cd89da815b0ef416c83cf134d028e6c68c2f2256118c04985db0146277c39188b10272079c0f481108147176c2ee83af0b2230bc895846301621a4c04986b9014602b41d7832b134e18647fd81870b660ce44dd88dd229a224445b820d1f820d5a056c3f51c1e081413b40a388c609cc3a787491ac235946b180ad193e028c1fb8d78815b05242c5887910f61f243da910f023e02b466880fd230e30b2058c9c30b2600f2049c2c908ae1d24804868b225630bc13c80b1205a0e541d780930d5e0b4401e89a706560b642ae8e3b13ed0b6646c8d9b135e22844d542d1985e0b3e01e89c2859b014477f42c9859230bc54342c9862e00f44d942a181420a82163c13923190b1612182930da90b0e09f8bbb02610ae62dd85d10baa17340cf41198ad6012201bc0370231097601b825c854f00dc1754013806e004a0cfc037033d02e601b80b8854700dc19041a1806e06820bdc03702f5005601b8014852700dc44c427b806e0b4213bc0371b5109a601b914684af00dc69f4251806e0c7a11ec0370ee9086e01b827a841700dc70b41e1806e41a20e8c0371ebd071e01b92b4838b00dc6d641c1806e40d20d2c037133d066601b90d4832f00dc37a4193806e4aaa04ec037013905fe01b8d2a818b00dc0624171806e32e20b6c0371941059601b830882b700dc25b4153806e182205fc037182d021601b8e7080df00dc330406d806e117a035c03717cd01a601b8bc8809700dc6f2402b806e00aa024c0370109011e13b8ffc808b0f4493187851fee29945828aff149a011480e80be808b00f480e882323322bf400b8395142e161416c8cc31dca18648d98b02806f012401b878500d500de01b901d125900de022804b006e01a42618047124901ae474803d00920114025803700d2130c80e80bf075a424a023c94b032e388446e884f008a012c023803700d2167416188e9007a0124261901d017e01ac1d68c6b205a14c42fc891c80d70144024c8e9007a4074024801080d323a4034803d02ca0bd40e290f50b76410a034d01d11d200f40b282f50b5a07842dd8f78806f01b4035817f02a600dc0b885cb04d100de036817f00d600dc034806f0b46363427a415380da171c2ec826880db01ac0a988e9007a01dc82185d121e901ae0b68153006e23a403580690096011c036806f007a05948aa904d0bb217742a68f2b00223cb40ad82f311ea00620b6c8e902da05962d6816482db00dc474898d02a6012c02391550bb2174c2ee854d130625cc2c2816c831f06644c441538382069401b88e900d601a4036806f038a3cac0c98383031e13d48168152831f23a402580470992071c2e885cb0ec2063a0e3c8e909921d940a941c183560696474804b008e06942e385d90ba617742a680fa834b0f144748045008e0bd40e74197806e24ea0c7c54d0021054e0a98010806f00dc0c7874f070a23a20c9c06b00d20114023806d00de0e04795418fa046251a0c0c693184905fe2eb85c504d105c602885e280930124023871d07a636720adc3cb02b505b602580471979056e2a98f5323ad054e2b08268825b1e143bd412b97520742090cbe9134d025604a89c1012a0d7c04a89aa82370c8c7f88736823316f412e410b8a9a13fc9158f188183127c62f40bb889a01e2059c5471c7902a60bf90a8813f04fc7d4409b88720884306811a80c7010c019841f1cd9006e08f8121062e00f200cc019196a006c031809b015234d40a6814f19c634741a18d27013e0d1c0d78db91a1e316416481e1059d02a603180a919c6052c68e8019196a051464b8bc5215d02a604d8ccb00c6016c00d8d39003232d42ec85c31a6634ec2b881af18b23f1c24f8fa50ece1f0c41690dd0a4e07844dc409b803232d400d81a7025a338a031c01b0136338c0e0801b0136338c0cb8019196a018c69a8d39015216fc69d8571017634a462c81c71a4e02cc06680c103ba1fa43ee887f02da06942d040c199c6036c1288c2281771254059c019196a04e40318d35015216fc7fa801b1a72018c69a80a90b7e34ec2b880b3163902a600d809b19c6065c0318d351a72006465a8d330bca4a842a087eb106602a424a81c9213a42e431c83d71a5a119c21383e68153006c04d8ce3032e34cc95087e917be038c2f28019196a3e94105409b80c6)) (q (ReplayFast.packedGroup 6 0x1845d5802f00862f34020800317aa013488f8bd30876314401d8bb301e64a2c5d141238bde17ac0058bb904261ff43f98043179a00e40aa800317aa2ed46438273024610b42188bd317ba054c1278bbf1b8209d45d141238bde17ac0058bb904261ff43f98bb5190e00e419f80610676201444a8803175600bc0218bcd02aa010402687a501a2071c5ee86290c4e1c9417091bd177d01860218bcd00720d2c19f8b9f0a25010e01c8343179605540058bb900062f542f785ed0bd610a4030822f04562f745df83e9107220c4401883d042a0acc5d2877708722f3c203852d03922f6a01cc00b1772000c5ea85ef0bd62f1c11682130ffa20cc02180391799010e5e3800b177208b42f785eb04261ff40018bd5100a22540218bdd02462eac3f981330be62ed2099c5ef063a07ea091c00317aa2f1c2f785eb00162ee41168213100a22540218bdd020e05440308bcd025217cc6e840618bde17ac0058bb904261ff4419800317aa00e62f68ea48017000c5ea8b9f0bda17ac1a3834f06aa2f1c0058513179a10a41f48839106220cc442883d0fd6010c5ee86fd09fe14441198bd9179e101c2968bdb036606fc0e48bb317622e9406a88ac80170d1c5e38355069e000c5ea8bab0072205c449800b179a010c5ee85f306ca2ed2021c5eb0e4e08ec21886288017000c1a3834f06aa2e9c01c883f175600bc5e38bd5173e17bc2f685eb07ca10a41f48839106220ec3fb87cf00162ed40f7913d0dfa3b4c0348233010e2f3c02184070f2a14b40808bdb037e2ec201ccbab178e2f545cf85ed0f8e1fcc419800b176a1bf401c8ea5179900e65e38bd507ee143c2f98bd921ee2f7439e87270071016e2ed8be080ab08fc0d2400380aa2eac5cf805b1766000c28a850b1f9e2f645e3819100c21f3418e8bb5024605042f98bdc824706443fd833280072f340918bc7179a000c0308055173e17bc2f58523027617b43fe88331f7a172c5e94061973e08b4099400380c2016c5d98157009a17b401e8123178e000c1138065046e0fa45df8833034a1fac9508bd2800714f40918061007a142428086f70df6016c5d98055175600bc0ab804d0bda051c1f4883310761f3c7fc8c411762000c0dd87a301aa2e920a3c5ef084e10ac20f8bd317ba2f3c0a98ded21ae2efc3068ba5177249e415688f11761048e030803d00b62ecc02a8bab0bde17b42f58343068e2f2c5dc812304261ff43ff87c710661ef47fc8c4107d22ec4002805f0376426c5d2412384562efc11a8be080c3016c5d98055175601345cf85ef0bda17ac18b8ba7068e3f3c5dc850917b2064409187c50f961fec41b821300ca0fa202dc055175601345cf85ef00c22f740cb8bbf028e20ec02d8bcd0a1617cc7e78bb5057e2f1c18e81fb0fea37520a3c055028e2eaa030c06100aa2eac0a08bcd00b620ec0a3c7cf028e069c5d84147809a040408f81850b9e2f620a0cb9f0bde17ac2858fcf178e08ec09dc213026741745dc406180aa2eac02687fd0f8e20cc02d8bcd0a2a2f640d38bb10202443202dc5ed1f7a17645e9405580b601545e38157173e08b4030405b8a86055c5cf85ef0bd6016c3fd821300c32ee41aa88ee80b7015418b8bc7009a4a7a02acb9f215d01365cf804d176605140a6814b027e2eac5ea8bc7215e2eba026c0610bde17ac0268bd50292050c0a78bab175e2f1c1a38bb904261ff43f98543062e0cc40c0404d828e2ebc0a08bc7027a2eac09d8b9f009a2ee41a488ee809b05045e38055009a018409d85ef0bda17ac10987fd0ffe200c3f987bd0fb2016c5d280e9036e06a45ed8bb1020a1e5c0998087011614cc5d18bcf2196369c1398247190e2ed202dc7f302822f1c09e8bab00c217bc02d808d01122ec45d192511b9e0c5c0c0c1fb1769016e02d8055009a17bc2f6909b0f2e2f2c08281ab1761051e02d80610bde17ac0d381b1035e2ec45e58ba5011a051c5dc82130f82426a0a3c13b173e0d1c1aa8bc7028e23bc5d5412d84262ee2090c71509fe158c7988542823704844de40a18142270c0968299138102864da80a106a216b4388873b111e1e1c0f0817b0ef63d440da85d306862fb4748811a814316b45f989b5025a028423189c1137e2eb445540a1814240ac4dd40a1935e06844dd82a50e96112433887190d5a196c1de818105a604844e089bf1d021bfc4d58f3b1e9e08241f286192306229c423879d08e649dc05088f8830309643a384490d2a19c46fe8c83114e229441288471136203c8da82b5072a0df41cf820d0d0e3cec104861707ca0f6c813847305460a82096c12d0b1e43da096c58f072a36c44da844917e626fc0c081d3040a1e14096875f13761a0c4db4205872a16b40c041d397e626d46d88395030226e42ca8597136e1e143af4181938606042cd89b8830326fc4e18705089219c4204818111ba074c44b92350c32186c7f289ba83a704844d39253062626ba0e7c5cb018906861e889a6833705ec2f4411593ba380c4fc4111a0e63f946c382c7094e0f84896410d8f0a270a07ec19b21c9005618a8014819b277c35b80cd03421312064c9b5080226ea062c5d302f5003e007906a815b39247c380c5015a00f41d781211f123dec11e8721134619cc4dc89b7137e26ec9038e1922e1031605680b1807a26f2056c3ad1c91028e27c859904bd) (ReplayFast.packedGroup 6 0x146c5ec803b174601045d980db032a0b0a020c007179a00ec5d180411762003c000843b009a17bc2f580f702b249440248317044e010c5da81fb0fe21fe43fd88690ab610c45ee843f04522ee2021c227001e00e40018baf007e01341248247048a2f745e38bbf01ba0732020c00f0072000c5d7803f0bde17b4082808b0f2e1f4c154403b800e2f3428d8bd9001e00e4000843b00062ebc01f85ef0bda12046b98bb1020a00ec5d9815920be056c7d58f85176a089c04382730f35003e293800e80774adc054400f8002001c5e68003001e2eba01cc001000e2f340018baf005e015c02c8053175614645ea81fd0a4e003e297853117b607945e7400180722eac000800f17b100060008bd5000e14545e6400f80062ebc07f800f17662f4c071907a807300045ea80070a322f32007c007179a00045ea843d17a6000c5d7803f009a17bc2f6816100722ec4082800f174600b404587950f8a01045d280e9009200ec7e48baa8083000c5d7810500b900ee2f685ef00062ebc01c8bb1020a003c5d1802d007e022c3cb87fd17a6037c0038bcd00022f5421e804d00f6089c3d1805b085e2f72007c00117aa001c5e6800f0a322eaa007c007179a00045ea85cf17b210f40cc80ef00062ebc01c8bb1020a00fc02685ef0bda00bc0c2811f001e1f3c043887d0076149c2e18bdb0a6616245e78463016e18c4613403b800641fc5d7403980022f5401d8ba30ac200e201dc00117aa001c5e6851517b2000c5d78519175603fc5e9804d031606a45d2403980022f540038bcd0a322eac017843d17a6000c5d7803f009a06640d490cd08fa089c5d280d900722f3c2108843010900e631c88cb0d5e170c262400180822ecc5e98007179a010c5d5851b00822ecc5e98043175605642168003175e01345ec805f000204145d89251062e00e401d855a807310b40038bcd00062ebc01f804d10be2184432883d121a210401c8bcf086601840ad90d11746034407a80e908d639ac5df8ba509ae0b7c055406190ce1fdc4348003175e00fc02685ef044e019c0fd80e5176a09145df405f97a610b40018baf1d4601045d98003175e00ee297803a80bb03640038bcd00062ebc01f804d0bde17b43cb80610fa6125424e812f179e149c31c4043800e2f340018baf007e00bc07f805f17b60174293853100862f3c5d2863901b21254030808d035a2ec2030c5ef0bda3bb202ec003175e10b402e405f8006087c5d7405d8f621f6c02690d28087001c5e68003175e149c29884bd179d01065e981d90aaa067c2168007179a000c5d780410a4e14c45e785ab0c7101060018baf009a4a9a01cc5ed0bd614c420340078bda00e40038ea517a900a67ef84c700c1001e01c85ed07d200a45e9844100862ecc0b080f70092089c0038bab0856107c0208bdd179e1ff414990b10fe62f1c0998bb48087001c5d5802917a6002c001906f175d00a601c85ed1f79001e01c85ed000e2f7421583e8800f00e42f683e9088a05742f7806500be109c20f8bd3179e054c5df80071766010407b87fd009242c43f98bb503f607e418b827304ea26c45d14007888a01340038ba501da016c3fd8ea6800f05740a98bbf088a000c5d7802903263e3c5e38007177100a62f785eb01e62e8c0148bb9055a02f4108402981e62e8c0018baf009a183401484e70d4e1cbc5f040298c1a445419180290a4e08841528ca9026100e641c883110062f7c021841d00ca10a4213842b083e2f545e98bdd179e00e45df81231756016c07680f3174a2e8c4a490bf054a0ab424a8bb9222a00a4110405b8bde17ac0ae8f8f025900e6021842b17ba109c5e9842917aa00e45d9883b0f9e000c5d7804d02a605745d5800b1fad010e01c8bb310621f4441c87f700062ebc02180d100ba027a021c13b175600cc41d805b17aa000c5d7803f009a2e7c0338043177e08dc1158231178e2ee45da83490ef1010e0018baf007e013441d803300ce089c02d8bd502762eac0ae8039176620c43e8883d034a2f4c0218ba501d6369c5e7834517b6070c04fc09f1761010e02d8bd502762eac0ae8039176620bc3d98831107a00cc0428bcf008603c45d180892192145c0ca8bd8810b17b42f58084827720c4091c7d1000641c45d74085893a1012030c531194d01762f7805d01c2036c5df8ba321d60a2413981f91769016e418803900b62ec4419886107ca01845d18085012215540018baf009a418c28e8069213e156c137852f04d62f6a042c55502f5018601c8bb30aaa20cc3f5804d00c205ec5ec406181b606540ee405b8fa2000c5d7804d1f5100e641c8803008200e2021c83b1072000c5d7803f009a17ac21b8da7044e019c0728bbf224a09145dc81ed176901062f58429084e10ac20f8bd517a62f745e7816101ee023c8588bb904522ed201cc03900b62f5201cc03900772f6c2e48be0807320cc4308003175e0134297855a801706340bc819117462ec42418bd8800701340058bb9007205541a18bcb00862f340308bab0006089c117822b17ba2efc04280f501d603c45d98ba517460634159826c800701845d5802f00862f3401c800b177201040018bd5009a17bc2f582131006048c123813b177e00ec5e9842d0f4a038c06c8bb3035e2e9201dc43b01f200ea09dc0390246091c2f785eb00162ee410987fb0fd2)))) (q (q (q (ReplayFast.packedGroup 6 0xfcc0028cb70b564ab420990ee8047132c00680030bbe35640028cb71aaa050c0078ccf007e0c5c01180770b5606dc4db8c5f0a6203646a68e890c7244b46a58d5f08ce00c468383311a8247b411d836680470c9c18380470721003e00181ad001e35646ae81090006494426581ab03523b3462f85191a96109c1cb819d1855003e0028cb70006145c6aa81430a36352c2de81a90b1a35747b18c5f219a00bc615400d8006001465b8527001a352c2b08d550286003c78c80231856174c6a980df0b7a06a410c80c11ab900be069849f0431008e0ff9250801f00346a585611aaa10a40028cb7199e003c010d0891ab9003e0068d4b0ac23554214800e801b1464002800d0a9a000c5f28023185603bc28d85df09023eac7c28fb30216008400f868702fe12aa011c005001a35746aa8527196e146c6ac802305ca333a011c00302b20014006854d004603dc86882271aaa149c65b92510352394462f80d303fa081c2188a3f0526357a011c51b0bbd00366aa800d001f149c0018005196e4ab40d68cce801b000c216802e8007000c0028cb719d604fc01c825d1ab20034615827f001e14642df8d4b1aa6109c84b90b6801f356467580390b2a001465b813f1aaa17a4265800f0386333c054816f0a4e14c42368d4d03ca352a007c005196e33ac09f8be30002317c87f808903ba1fa43f58bdf121a3aac87080a708921a8c23782530f56214425184230a622f42006c00d1aa635642f485191a96119c2b0856719d600e40018005196e04fc00783d707b235342d58412801f109c1f388330fd6078a006cd5919d600e40018005196e04fc2df8d55001e02a466780911ae63eac2318d4b20ca10a40068ea2801f000c2df8d55000a32dc29385311a9a12bc21a8f0880070a9c2b08ceb054e001465b813f0a2e17940078003004e042486b90b9199e39bc62f84951a51000e153800f0a2e179428c8d4b02ba0014094800321ae42e462f84950a52139414f8d59185609fc86240038bca35640028cb719d6357409f8023000630ac13f899108da1fac0b7890d199e43840bb8c5f22b60d02001c0230bca424c07980b50a52031c3bd8002801f0a9c28b85e51ab214646a5850d19d600e46ae8005196e353429980a9199e0424827803b1ae61f9c0488165001d00ee6ac8005196e33ac09f8c2b04fe26442368c92801f179404880f322b235cc015868d0546486c08b81a31e4d0016021804d008200ec675800f0072013c1a983550696351c6898d41045a052c0ef87e9000a2f7c3fd8c9d00ea146428b8c5f1a9617940318d4d09661df2027c03b19d600e40ab804d17ca01540ee804f000b1fac3e387e917be0134020803b19d641e47fc8005199e3aac0dd8c5e80ab055c01d8ceb17ca0514027c8ef19390136026803b001e39bc0de8ff500fd00e606d80391855013601d800f0ac20a9a020c1390076013424a800f1aba01040dd8c5f093e12846a98d4d031e10d420c80c313bd010601d8ceb009a327424a8ccf02fa0404027804120f1013e0268c9d199e040401d817d19d631bc6a9404d8086145c3b1800f1aba15847fa801103b5010e01d800f054d01065f280e101b603546918c2b18be42cc830847b090a0af201dc139034e00ec0078d5d035e06c40208d55199e317c046804d0ba6010a026cccf193a04046ac825b221e15c48734043999e32740808d550292317c6a980d9093e3e943de87c9008600f408f4043862e3d2c03b811c808306c46a381af18be069c0078d5d17ca041c7fa8e490082356482985111fa60d5468982b30ba601dc06689a680833924667857100ee26e201dc00f1aba17642e78d531ab215840d38ccf035e03ec62f8bff1f8d00be2e38d52801f06cc675803b17ca00bc0df8343199e351c02081c918be003c0a290af1939003e42682b3001d0106675802f037e333c1a18d47008200ec6aa814d03ba1fa45ef81c918be023484d800e805f07240218d4d005e35546758d410296169c020803b18be072c0df8d47199e077442687ed054a0acc40c8d1306d2026c6af402f99d635040a580431a9a169c020803b037e00bc66781dd0fd21fb45ef81c9009e317c0468fa5092a0c8c0e58d47213616fc6898d530c1a07dc6af4043808606fc667804d193a04046758041007641e2026c1bf199e055c01d8be5039607246a38c5f009a0d2c477404d811a33ac6a0814b1a520a6c1bd849d0566348c6a980551a25010e6758041007635540a6804302a2072c0df81c91a8e333c0ee8c5f0fd21fb44268bdf10320abc15990991a46344c6a9834702a635041b48d5e80873554675814d008200ec64e81bf199e07743f587c7221e05ec6ac404181aa072462f403b8076150c0df81cb1e960bd201dc1bf02f900be0178033193a14646a5403997ca038c07080d51aa6348c62f90b321221a3423d8281095a0af4830400f868e344a005c74d0e920ee40814007890242ca001c01113bd00060058bd5001e000c5d7803b175603fc01c8001000e2f3401f85ef0bda0aa43e987970082021c7d58ba28083002c0018baf00762eac00087c701fa03145ec400b8016001c5e6851517b2000401d8bab00062ebc2ec85bf17662f6c29990b5179e03547dc84b31749002e01d8bab0002000c5d785d91766002c788403b800e2f3428c8bd5001e001c5e68003175e) (ReplayFast.packedGroup 6 0x26ec47388e3135e16b4019871d24e2269c00b866f146e0de400686ff111a0b7416d84cf1e1a0c0c3ce8d751225007638e92710b5a39f41e980711fee001c3a58139003a176c0f4854d030e00bc05982410132495c0eb401d827200c472240178f1216b47fb803323a2198c38e92711cfa0f4c3c38071000e0ae45929241163e294c55b86ff007a01dc2f5901b027221cc283850515e604ac15885db0a99003637f866f0b5a474434783d30c361b0445488a71c0a221c3ce919b1d5a464c6ba820d06c63d241cc4007878e01c42d682b9001a0d8c80e897119121e241e8916d1046069c00382f1047e0eac17b803d01f2490400b85e0800f00341b18c890e3a25c43c2901d07a245b409a81a71c86196447e8823061a1d2c0038b4f003a0eac0f8803d2482005c0cf81711ae500761b188d30a2617f2003c3c70e3a00341b189710f0a40741e8916d1c96390c33188fd000e208c4c0830d0e96020c10b8419005600d44698513003900d61e3800d06c640744c08083083225c410b807b0e3a0f448b68e430cca196447e8007053a09447e2401f8086007a019c9b5008a2c02006c3c7001a1e1c0f381e90066069c01a871d061a032a01ac00d0066069c3c483c70b92196c3c3827d104639f4196836b1b2500ce00685c922d9003600683c70b5a1e243c28787073200f432d8823072a26ec4de89c1137e186c38387031f5a3132006c5ad07a216b40198307001a474401c8822801b00cc1e387890b5a00d40ea800d02ea1e1c03883070e3a474473e88230cca00ec71a927880770ae43c3834706d63e9c0f9827a801b0f1c79687850b5a0c1c3a591d10e3a208c00686650072234c1a381f3200900e638e832d114649e201ac7890f0a0f1c3c380331fee16b415c80970bc23cb484882f102ce1d2c38e91d1203640740068fed09ee142c00b8b25006a044c77380a521b6457a01ac2f1023624a44e64033860e0f1c1c98665006900c6003812a8017002c0188243078a37aa018c0390062145c01c8031001617947248307001600cc13583070e9a14ec084866904e209bc6be8319005601f4280803b0dfa182c2d5841880730c1c01c83c5071900e6183833b066e00cc005874d00723cb46f5913b05de0c6407585f3017e3f3c291803703a900e6183833700161d34018833d007214242f24039871209aa018c19b0017456c01f9045007237fc1e28e531c9209bc02086d50886073c00582c5034e0ba2005c5e301ce13cc018800a807f1b2436583c5007e0052021cd0d18a60aac62b4041860e03e40198d7c807f0fc42fa403b824a146410d4039860e1d341e28deb002a19a401c8517135a146400e84e30ef900e618383370676058c123816c8067092c49e400b80060e7c41a8307066a456c01c89a7001637ac7a5905504e200cc0dd80690dfa0d54126403981f240a2019c003073e4154174883480630dac1b6804880470edc011402f8df60e3a016c9c913a6271405789cc80271e442bf8411005a00bc009402d805a0dfc2b4857f0f2213cc27886cf04d2353c28f402f86fe00b42b4879101ea057c38b8256805b18ec1bf85690afe1e4436d84f309e219ec76d908300963fba014cbad1381004e2b48012804f1c3427c8f21118e1d5c32386491e2900960908e9080470df4001402185e2046c00c401f9a2a34941568c60803702744b5400f860a0442006c15d11dd002622c8a04800f0c44012810f048100162c683f71dc21a1482881708007001c0028cb70006350c64e4007800a32dc0018c9d01fe04f400d4003800600246a98007199e171c00680050bb23d8c0d589b700ee371403f4007800a32dc08280030012354c00385d9000600246a98005196e355415485c71ec5001e0038d55000600242ec8d52800f1f4c3ef800f18be001c6a584290012354c0018005196e171c0104007800a32dc08280091aa6000c0038c2b0116007c6ac818902d615c42e38d5c803f00246a985d30005003e0028cb7020a000c0048d5301ee0564046800f00a6034c06b8c2b1a46054c00f8d4b087612040248f851e9e0ada00fc0091aa6000c0ac81531abe1f6440e87d3000a32dc00f8d130046353421a806f06d23502011c6010051007e00180091aa603dc0ac8005196e00fc5f29125047e10d46a683d900521e5c2ff81eb044a0b0415d8fe10521003e0468005196e050c3eb87bf0fa6041400180091aa603dc0ac803f20ea0a940078d2302a6357c7ba8d07048a012421d84351a96353401983d900520a5c3cb85ff1a2607ac112400f800a32dc0a187bf000600246a980f702b200fc8038d13011e357c21882391eea41dc6238d071a96417c6154009801a000c0028cb7001e333c00f80d101ea03a4077801918be30ac0048d55028610b40118495093a353431c8d4b004e1f4c3eb890d0f7e311c84a82d520e9009e0078ccf001235540028cb702863ea2011c0051f4632da00fc01f0013000c2e785c31ab235740078ccf0ae2001465b8105001a14646a5842708ce03ec004401f803e35542168005196e003c66780370041007e6aa842d000a32dc0a1800f199e000c0ac803f1ab2007c615802d031211ac06f90c70f661edc43187a710b2089c26b80490ab6157c29886251a9a10e46af401f8996003400185df1aaa10b40078ccf02b22f9401181291dee009c00f8d79016a)) (q (ReplayFast.packedGroup 5 0xa7400480b4803700f40138045007a01e44d780010036087401182b90ac5006e01e89c300f200fc4d78001073226fc09c92011f36269c7328081003501e601e85a7000100c61da80308017002c018402d8d7200b2009c0130061008635c802080ef47dc0184075841e00c2038c1b9006101be0c1803080cf0c3c0184065838a00c2031c17f00610186165803080bf3424018405d8d72453202dc6b91e0101663c8803080af1aac01840558d5200c2029c6a5006101463408030809f0bb4018404d85ce00c2025c6d1006101262718030808f1bfc14540419e5a0d8201cc5d5017100262808008806326f4008c045002100166cf82011cf209241fb8685000a40342928503088a01ac770849101e60462002cd9f04020494093806b0009009e2b08000801b1ae40064001800226da00ec599004d000602289af0066270c00089a7003a21dc4d1401d808a149c61a89b90002269c4d78033008a270c3868d4911b2366c3c589ab1c56345c52089b2800301144e180330a4e26bc4dc8c35003a26f4903830b11b226cc3ce8d7513562904022801d1372270c4de920711b21e746cd88dd0d26149c61a8033135e00c401c89a3004e00042b98294803b01142938c351372270c01989af008200c44d182550cee00744df8f071ade003c34f9163136900760228527186a26e44e1803303720dcc4d987131a2e26ec00e887080830b9c13086ab008a149c61a89b9138600cc0208027001e458c36b89b5079e18648ab8ca31375010617389af072a405c0204007800e270a017c3f71826070428e4003805e00ec0014045800e36e2008d01d002100a64b381f50781003e00780288047003c0114043801e0452020c00f06f900fe00780948077003c41a4011801e0042006c00f001900e600783b8806b003c4f44033801e2702018c00f073d002e7969175075606ac005402f801e0eea00ec5eb0d322032007cdf5001e001c167802f1f12003c00e803d136d00760078039005e00743c780ad02ce02ec03c8451001e00f44d98e55136900be017800f007a26ba017c02f001e007415c80070f1a00cc1678031006a00e601e89b8806b1c1401e8399203a26cc17e8701122226dc05089a7014605a2019c3951fc604da018c03d137d00be007801d0572001c344809307661d92007c031003a00bc15c88e5185e1d244dc89af1346014480e82550ce626dc87b8907072a26cc2268f45062617ac4d3800f137500c615c88e506b100be80e82b911ca01dc086401d8f1e26f41ac878f01620ae44724017807a30d2006c793000f001c00e80770f0a2704003801d00ee0f4c3c3878900e23fdc4db80c9137e) (ReplayFast.packedGroup 4 0x26ec02389b7137200cc1328dff072a0f14206834d1366017c0304019a4ce00f4039801f003226da00fd267002d00664e186a100561924019804720750026933803d203a01cc1328e2302ce37fc1ca83c5073200241068019003e010401489b7005a1a5c013402d80ea111c4e1802b8d421da446c8e2b005500a6039868f0052015402989b713861da446e88d9112238ac3ce8043008e1d4c324802ba09626e2014c68f00e6009e4e1876911b21e746268032803f002400c820d04ca388c0b981671bfe0e54933803d078a40741cc91370446007c01380290d1e015c015802d0672270a016c8dd11b222443ce8c4d008500ae5878035180e27aa011c0a1004500a6132820b1eb242cc343829c804f013416080a10416008e0168aec803f05cc70686b700da0a3c1014019a4ce407400b4009a4ce407400b8e4b04ca388c0b9830d03e600ac933803d078a37fc3a6837700120064028806100c6010400f828d009e033c011803900de012c03583dd186e26ca011cd191ace0acc638401f80c201dc830801e8033003468c8d671a16008c00c82ab0051008e02e872105f649e2004c30d04ca07cc93383c51c46392c80e8dff037e255c1ab87210102002402d90028013499c040832f200205cc01582650e9a01440318419006e002467a827a8013))) (q (q (ReplayFast.packedGroup 3 0x7432789b30afe231c0024019a03a26dc000804513861c3400b800d072a00cc79689ab0e0630d44a74017a03a0c34000400da03a00040038f331df20082002cc4d000a26aa003c04505720034003901d00020c1c1b787171c960f148178e291d9215a4034823d017e46cc00f8167037e008c17c85e0800f005c4d58007006631344638d89203a26e490389b6802f006400380170065006600d80190572169c01240178076011415c8019002e26e42b4830b005e26ca011c17103a2008a00fc2491fe5006600d8009001a000a004c04504ca388c0b38dff072a499c01e83c5203a00241438019134e455c4e18033137e) (ReplayFast.packedGroup 2 0x3c8c0024009a03a000400489a2800f003433b901d0002001400183c5137e26dc4dc8f070afe003c00383951bfe00541f68066801b000c0184007800a1d9c80e8c351ade395434f89b4800b01144e14003a03a00041e28017001a0e54019901d0002011400389b7138600640108003235a059c4dc8c350616)) (q (ReplayFast.packedGroup 1 0x1c0c0078015001a272490889d6802b407400289e115da38c44ea400f80b201242d5856f00c90036001901d0002001c00480591346002c4d587030026) (ReplayFast.packedGroup 0 0x110066407400080050006001c004805900e2004c4d1800b1356))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24820 : (runProg 6 (evenMask 217) (s24820,get4 s24820 0) p24820).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h91 h96 h106 h109 h112 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s24820 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 Z899 114),(R Z4902 u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1782,Z6767,Z1782,Z1782⟩,Z2623⟩,⟨⟨(R u68 Z172 68),Z3753,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1105,(R (R Z5327 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1963,Z7070,Z1963,Z1963⟩,(R u117 Z2783 117)⟩,⟨⟨(R u1 Z392 1),(R (R Z4204 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1253 57),(R (R Z5604 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7487 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2950 57)⟩,⟨⟨Z657,(R Z4634 u109 109),Z657,Z657⟩,⟨Z1474,Z5815,Z1474,Z1474⟩,⟨Z2356,(R Z7850 u64 64),Z2356,Z2356⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z958 91),(R (R Z5125 u32 32) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1825 4),Z6826,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2674⟩,⟨⟨Z228,Z3809,Z228,Z228⟩,⟨Z1127,Z5387,Z1127,Z1127⟩,⟨Z1995,Z7146,Z1995,Z1995⟩,(R u53 Z2821 53)⟩,⟨⟨(R Z464 u42 42),(R (R Z4426 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1313,(R (R Z5645 u32 32) u96 96),Z1313,Z1313⟩,⟨(R (R u106 Z2186 106) u122 122),Z7649,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z675,Z4732,Z675,Z675⟩,⟨Z1510,Z5981,Z1510,Z1510⟩,(R (R Z2425 u15 15) u48 48),Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3647,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5200 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),Z6886,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2709⟩,⟨⟨(R Z303 u15 15),Z3861,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1162,(R Z5524 u109 109),Z1162,Z1162⟩,⟨Z2024,Z7297,Z2024,Z2024⟩,(R Z2880 u64 64)⟩,⟨⟨(R u4 Z554 4),(R (R Z4459 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1372 91),Z5679,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2222,(R Z7696 u64 64),Z2222,Z2222⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z6481,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,(R u112 Z2486 112),Z3388⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3726,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1053 117),Z5257,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1919 u109 109),Z7006,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u117 Z2743 117)⟩,⟨⟨(R u4 Z351 4),Z3886,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1198,(R Z5565 u109 109),Z1198,Z1198⟩,⟨Z2062,Z7431,Z2062,Z2062⟩,(R u57 Z2916 57)⟩,⟨⟨(R u68 Z590 68),(R Z4524 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1393 91),(R Z5729 u109 109),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z7784,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,(R Z3206 u122 122)⟩,⟨⟨(R (R (R Z782 u15 15) u32 32) u48 48),(R (R Z4868 u78 78) u109 109),(R (R (R Z782 u15 15) u32 32) u48 48),(R (R (R Z782 u15 15) u32 32) u48 48)⟩,⟨(R u65 Z1700 65),(R Z6565 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u112 Z2502 112),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3528,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u114 Z908 114),Z5072,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1796,Z6781,Z1796,Z1796⟩,Z2645⟩,⟨⟨(R u1 Z176 1),Z3763,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1114,(R (R Z5341 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1971,Z7078,Z1971,Z1971⟩,(R u117 Z2787 117)⟩,⟨⟨(R u65 Z418 65),(R (R Z4261 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2163 106),Z7540,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u57 Z3002 57)⟩,⟨⟨Z661,(R Z4648 u109 109),Z661,Z661⟩,⟨Z1487,(R Z5831 u109 109),Z1487,Z1487⟩,(R (R Z2370 u42 42) u48 48),(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R Z5140 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),Z6845,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R Z2690 u50 50)⟩,⟨⟨Z250,Z3828,Z250,Z250⟩,⟨Z1132,Z5414,Z1132,Z1132⟩,⟨Z2003,Z7161,Z2003,Z2003⟩,(R u117 Z2835 117)⟩,⟨⟨(R Z487 u78 78),(R (R Z4434 u32 32) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1320,(R (R Z5649 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2190,Z7661,Z2190,Z2190⟩,(R Z3073 u64 64)⟩,⟨⟨(R u79 Z733 79),(R Z4780 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1520,(R Z6100 u64 64),Z1520,Z1520⟩,(R u112 Z2435 112),Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3675,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),Z5226,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),Z6914,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2724 53)⟩,⟨⟨(R u79 Z321 79),Z3874,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1176,(R Z5534 u109 109),Z1176,Z1176⟩,⟨Z2029,Z7339,Z2029,Z2029⟩,Z2899⟩,⟨⟨(R u4 Z561 4),(R (R Z4466 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1376 91),Z5700,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2235,Z7744,Z2235,Z2235⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u79 Z749 79),(R (R Z4841 u78 78) u109 109),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u79 Z1593 79),Z6509,(R u79 Z1593 79),(R u79 Z1593 79)⟩,(R u112 Z2490 112),Z3415⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3732,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),Z5266,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1937,(R Z7026 u64 64),Z1937,Z1937⟩,(R u117 Z2751 117)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1215,Z5586,Z1215,Z1215⟩,⟨(R u112 Z2067 112),Z7450,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u57 Z2921 57)⟩,⟨⟨Z609,Z4551,Z609,Z609⟩,⟨(R (R Z1419 u27 27) u32 32),Z5748,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z7805,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4874 u78 78),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R Z1736 u42 42) u50 50),Z6716,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,(R u112 Z2506 112),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,Z5106,Z940,Z940⟩,⟨Z1808,Z6790,Z1808,Z1808⟩,Z2659⟩,⟨⟨(R u65 Z206 65),Z3789,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1118,(R (R Z5349 u32 32) u96 96),Z1118,Z1118⟩,⟨Z1975,Z7112,Z1975,Z1975⟩,(R u53 Z2807 53)⟩,⟨⟨(R u65 Z428 65),Z4294,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5623 u32 32) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2169 106),(R Z7587 u64 64),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u121 Z3026 121)⟩,⟨⟨Z665,Z4718,Z665,Z665⟩,⟨Z1498,(R Z5836 u109 109),Z1498,Z1498⟩,(R u112 Z2388 112),(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3632,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),Z5162,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),Z6860,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u114 Z2696 114)⟩,⟨⟨Z270,Z3833,Z270,Z270⟩,⟨Z1140,(R (R Z5512 u32 32) u96 96),Z1140,Z1140⟩,⟨Z2009,Z7170,Z2009,Z2009⟩,(R u117 Z2845 117)⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R (R Z4438 u32 32) u96 96) u109 109),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1328,(R Z5655 u109 109),Z1328,Z1328⟩,⟨Z2198,Z7674,Z2198,Z2198⟩,Z3096⟩,⟨⟨(R u79 Z737 79),(R Z4815 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1544,Z6253,Z1544,Z1544⟩,(R u79 Z2445 79),Z3373⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3686,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1023,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1023,Z1023⟩,⟨(R u53 Z1885 53),Z6965,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2729 53)⟩,⟨⟨Z334,Z3878,Z334,Z334⟩,⟨Z1181,Z5541,Z1181,Z1181⟩,⟨Z2040,Z7367,Z2040,Z2040⟩,Z2905⟩,⟨⟨(R u68 Z574 68),(R Z4482 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1384 91),Z5707,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2240,Z7757,Z2240,Z2240⟩,(R Z3179 u64 64)⟩,⟨⟨(R u79 Z754 79),(R Z4847 u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u91 Z1597 91),Z6544,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u112 Z2494 112),Z3422⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3738,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),Z5282,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1945,(R Z7035 u64 64),Z1945,Z1945⟩,(R u53 Z2756 53)⟩,⟨⟨(R u68 Z372 68),(R (R Z4137 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1230 u96 96),(R (R Z5593 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u112 Z2073 112),Z7471,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z625 u15 15),Z4602,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u91 Z1429 91),(R Z5792 u109 109),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2299,(R Z7829 u64 64),Z2299,Z2299⟩,Z3237⟩,⟨⟨(R u65 Z849 65),(R (R Z4881 u78 78) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u114 (R u106 Z1746 106) 114),Z6736,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,(R u114 Z2598 114),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3583,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z948 91),(R (R Z5118 u32 32) u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1816,Z6819,Z1816,Z1816⟩,Z2666⟩,⟨⟨(R u65 Z213 65),Z3801,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1123,(R Z5365 u109 109),Z1123,Z1123⟩,⟨Z1981,Z7133,Z1981,Z1981⟩,(R u53 Z2817 53)⟩,⟨⟨Z440,(R (R Z4421 u32 32) u96 96),Z440,Z440⟩,⟨Z1290,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1290,Z1290⟩,⟨(R u106 Z2177 106),(R Z7631 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 Z3036 121)⟩,⟨⟨Z669,Z4725,Z669,Z669⟩,⟨Z1506,Z5868,Z1506,Z1506⟩,Z2413,Z3323⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3639,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),Z5189,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),Z6878,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2700⟩,⟨⟨(R Z279 u78 78),Z3854,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1153,(R (R Z5518 u32 32) u96 96),Z1153,Z1153⟩,⟨Z2014,Z7275,Z2014,Z2014⟩,Z2859⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R Z4454 u32 32) u96 96),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R Z1338 u122 122),(R Z5672 u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2215,(R Z7684 u64 64),Z2215,Z2215⟩,(R Z3100 u122 122)⟩,⟨⟨(R u79 Z741 79),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6409,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u112 Z2482 112),Z3382⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3696,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u53 Z1038 53),(R (R Z5246 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1903 117),(R Z6981 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2737 117)⟩,⟨⟨(R u4 Z341 4),Z3882,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1186,Z5557,Z1186,Z1186⟩,⟨(R u112 Z2058 112),Z7417,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2909⟩,⟨⟨(R u68 Z583 68),Z4506,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1389 91),Z5723,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2252,(R Z7765 u64 64),Z2252,Z2252⟩,Z3183⟩,⟨⟨Z758,(R Z4855 u78 78),Z758,Z758⟩,⟨(R u1 Z1663 1),Z6553,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u112 Z2498 112),Z3428⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3745,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1100,(R Z5290 u109 109),Z1100,Z1100⟩,⟨Z1951,Z7058,Z1951,Z1951⟩,(R u53 Z2763 53)⟩,⟨⟨(R u68 Z379 68),Z4170,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1234 u96 96),(R (R Z5597 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2095 57),Z7483,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2938 121)⟩,⟨⟨Z653,Z4618,Z653,Z653⟩,⟨Z1469,Z5809,Z1469,Z1469⟩,⟨Z2319,Z7838,Z2319,Z2319⟩,Z3246⟩,⟨⟨(R Z887 u50 50),(R Z4896 u78 78),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1765,Z6745,Z1765,Z1765⟩,(R u114 (R Z2609 u113 113) 114),Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3505,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z901,(R Z4903 u78 78),Z901,Z901⟩,⟨Z1787,Z6769,Z1787,Z1787⟩,Z2634⟩,⟨⟨(R u68 Z173 68),Z3754,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1107,Z5329,Z1107,Z1107⟩,⟨Z1965,Z7072,Z1965,Z1965⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R u1 Z396 1),Z4217,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1254 57),(R (R Z5605 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7511 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z2953 57)⟩,⟨⟨Z658,(R Z4636 u109 109),Z658,Z658⟩,⟨Z1476,Z5816,Z1476,Z1476⟩,Z2357,Z3263⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z961 91),(R (R Z5126 u32 32) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1827 4),(R Z6828 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2683⟩,⟨⟨Z243,Z3823,Z243,Z243⟩,⟨Z1128,(R Z5393 u109 109),Z1128,Z1128⟩,⟨Z1998,Z7148,Z1998,Z1998⟩,(R u53 Z2822 53)⟩,⟨⟨(R Z466 u42 42),(R (R Z4427 u32 32) u96 96),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1315,(R (R Z5646 u32 32) u96 96),Z1315,Z1315⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z7651 u64 64),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z676,(R (R (R Z4755 u32 32) u78 78) u96 96),Z676,Z676⟩,⟨Z1517,Z5989,Z1517,Z1517⟩,(R u112 Z2432 112),Z3351⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3651,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),Z5207,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),Z6896,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2710⟩,⟨⟨(R Z307 u15 15),Z3866,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1165,Z5530,Z1165,Z1165⟩,⟨Z2025,Z7303,Z2025,Z2025⟩,(R Z2881 u64 64)⟩,⟨⟨(R u4 Z555 4),(R (R Z4461 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1373 91),(R Z5682 u109 109),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2224,Z7720,Z2224,Z2224⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u91 Z1590 91),(R Z6489 u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u112 Z2487 112),Z3390⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3727,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),Z5259,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,(R Z7008 u64 64),Z1924,Z1924⟩,(R u117 Z2744 117)⟩,⟨⟨(R u4 Z352 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1209,Z5582,Z1209,Z1209⟩,⟨(R u112 Z2064 112),(R Z7433 u64 64),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z592 68),Z4534,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1394,(R Z5730 u109 109),Z1394,Z1394⟩,⟨(R u106 Z2271 106),Z7788,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R Z3207 u122 122)⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z4871 u78 78),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R Z1706 u113 113),(R Z6567 u64 64),(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u112 Z2503 112),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3531,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,(R (R Z5075 u32 32) u96 96),Z911,Z911⟩,⟨Z1797,Z6783,Z1797,Z1797⟩,Z2647⟩,⟨⟨(R u1 Z180 1),Z3784,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1115,(R (R Z5343 u32 32) u96 96),Z1115,Z1115⟩,⟨Z1972,Z7079,Z1972,Z1972⟩,(R u117 Z2788 117)⟩,⟨⟨(R u65 Z421 65),(R (R Z4262 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R (R Z5620 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2164 106),(R Z7565 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 Z3010 57)⟩,⟨⟨Z662,Z4694,Z662,Z662⟩,⟨Z1495,(R Z5833 u109 109),Z1495,Z1495⟩,(R (R Z2374 u42 42) u48 48),Z3301⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3610,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),Z5146,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),(R Z6847 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z2692 u50 50)⟩,⟨⟨Z251,Z3829,Z251,Z251⟩,⟨Z1134,Z5417,Z1134,Z1134⟩,⟨Z2004,Z7167,Z2004,Z2004⟩,(R u117 Z2836 117)⟩,⟨⟨Z493,(R (R Z4435 u32 32) u96 96),Z493,Z493⟩,⟨Z1322,(R (R Z5650 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2191,Z7663,Z2191,Z2191⟩,(R Z3074 u64 64)⟩,⟨⟨(R u79 Z734 79),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1531,Z6129,Z1531,Z1531⟩,(R u112 (R u79 Z2436 79) 112),Z3357⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3679,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5235 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1877 53),(R Z6916 u64 64),(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u53 Z2725 53)⟩,⟨⟨(R u79 Z322 79),Z3875,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1177,Z5538,Z1177,Z1177⟩,⟨Z2030,(R Z7342 u64 64),Z2030,Z2030⟩,Z2902⟩,⟨⟨(R u4 Z563 4),(R (R Z4468 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1377 91),Z5701,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2236,(R Z7747 u64 64),Z2236,Z2236⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u79 Z750 79),(R Z4844 u78 78),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1594,Z6533,Z1594,Z1594⟩,(R u112 Z2491 112),Z3417⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3733,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),Z5267,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1939,Z7028,Z1939,Z1939⟩,(R u117 (R Z2752 u113 113) 117)⟩,⟨⟨(R u68 Z366 68),(R Z4016 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1218,(R (R Z5587 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u112 Z2070 112),(R Z7452 u64 64),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z621 u15 15),Z4552,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u91 Z1422 91),Z5749,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z7812,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,(R Z3233 u64 64)⟩,⟨⟨Z811,(R Z4875 u78 78),Z811,Z811⟩,⟨(R (R Z1738 u42 42) u50 50),Z6725,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,(R u57 (R u53 Z2518 53) 57),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z941 u27 27),Z5114,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1813,Z6791,Z1813,Z1813⟩,(R Z2660 u113 113)⟩,⟨⟨(R u65 Z207 65),Z3794,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1119,(R (R Z5350 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1976,Z7114,Z1976,Z1976⟩,(R u53 Z2808 53)⟩,⟨⟨(R u65 Z430 65),(R (R Z4369 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R (R Z5624 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2171 106),(R Z7596 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u121 Z3027 121)⟩,⟨⟨Z666,Z4719,Z666,Z666⟩,⟨Z1499,(R Z5837 u109 109),Z1499,Z1499⟩,(R u106 Z2391 106),(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3633,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),Z5164,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),Z6866,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2697⟩,⟨⟨(R Z275 u78 78),Z3835,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1146,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1146,Z1146⟩,⟨Z2010,(R Z7171 u64 64),Z2010,Z2010⟩,(R u117 Z2846 117)⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R (R Z4439 u32 32) u96 96) u109 109),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1331,Z5659,Z1331,Z1331⟩,⟨Z2207,(R Z7677 u64 64),Z2207,Z2207⟩,Z3097⟩,⟨⟨(R u79 Z738 79),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6309,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u79 Z2446 79),Z3375⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3689,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u53 Z1027 53),(R (R Z5243 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1888 53),Z6968,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2732 53)⟩,⟨⟨(R u4 Z335 4),Z3879,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1182,(R Z5551 u109 109),Z1182,Z1182⟩,⟨Z2046,Z7392,Z2046,Z2046⟩,Z2906⟩,⟨⟨(R u68 Z577 68),Z4494,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1386 91),Z5720,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2241,(R Z7758 u64 64),Z2241,Z2241⟩,(R Z3180 u64 64)⟩,⟨⟨(R u79 Z755 79),(R Z4848 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z6545,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,(R u112 Z2495 112),Z3424⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3739,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1076,Z5284,Z1076,Z1076⟩,⟨Z1947,(R Z7036 u64 64),Z1947,Z1947⟩,(R u53 Z2757 53)⟩,⟨⟨(R u68 Z373 68),(R (R Z4138 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1231,(R (R Z5594 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u112 Z2076 112),Z7475,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u79 Z637 79),Z4608,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u91 Z1430 91),(R Z5793 u109 109),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2304,(R Z7831 u64 64),Z2304,Z2304⟩,Z3242⟩,⟨⟨(R Z859 u113 113),(R (R Z4882 u78 78) u109 109),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u106 Z1749 106),Z6738,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u114 Z2602 114),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,(R (R (R Z5119 u32 32) u96 96) u109 109),Z950,Z950⟩,⟨Z1817,Z6821,Z1817,Z1817⟩,Z2671⟩,⟨⟨(R u65 Z214 65),Z3803,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1124,Z5369,Z1124,Z1124⟩,⟨Z1982,Z7134,Z1982,Z1982⟩,(R u53 Z2818 53)⟩,⟨⟨Z452,(R (R Z4422 u32 32) u96 96),Z452,Z452⟩,⟨Z1300,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1300,Z1300⟩,⟨(R u106 Z2180 106),Z7640,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 Z3037 121)⟩,⟨⟨Z670,Z4726,Z670,Z670⟩,⟨Z1507,Z5871,Z1507,Z1507⟩,Z2415,Z3325⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3641,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),Z5191,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1857 68),Z6879,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u114 Z2703 114)⟩,⟨⟨(R Z280 u78 78),Z3858,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1156,(R (R Z5519 u32 32) u96 96),Z1156,Z1156⟩,⟨Z2016,Z7280,Z2016,Z2016⟩,Z2869⟩,⟨⟨Z546,(R (R Z4456 u32 32) u96 96),Z546,Z546⟩,⟨(R Z1339 u122 122),Z5675,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2216,(R Z7686 u64 64),Z2216,Z2216⟩,(R Z3101 u122 122)⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6412,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u112 Z2483 112),Z3384⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3719,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1039 53),(R Z5250 u109 109),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1907 117),(R Z6991 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2739 117)⟩,⟨⟨(R u4 Z345 4),Z3883,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1189,Z5558,Z1189,Z1189⟩,⟨Z2059,Z7424,Z2059,Z2059⟩,Z2910⟩,⟨⟨(R u68 Z586 68),Z4518,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1390 91),Z5724,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2264 u42 42) u48 48),Z7766,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3199⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4856 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u65 Z1689 65),Z6557,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u112 Z2499 112),Z3430⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3746,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1101,(R Z5291 u109 109),Z1101,Z1101⟩,⟨Z1954,Z7064,Z1954,Z1954⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨Z384,Z4174,Z384,Z384⟩,⟨Z1235,(R (R Z5599 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u57 Z2100 57),Z7484,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2944 121)⟩,⟨⟨Z654,Z4619,Z654,Z654⟩,⟨Z1470,Z5810,Z1470,Z1470⟩,⟨Z2320,(R Z7841 u64 64),Z2320,Z2320⟩,Z3258⟩,⟨⟨(R Z888 u50 50),(R Z4899 u78 78),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1771,Z6746,Z1771,Z1771⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122),Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 Z903 114),(R (R Z5060 u32 32) u96 96),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1788,Z6775,Z1788,Z1788⟩,Z2635⟩,⟨⟨(R u68 Z174 68),Z3756,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1110,Z5331,Z1110,Z1110⟩,⟨Z1966,Z7075,Z1966,Z1966⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R u1 Z398 1),Z4219,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5606 u32 32) u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2123 121),Z7512,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3000 57)⟩,⟨⟨Z659,(R Z4638 u109 109),Z659,Z659⟩,⟨Z1479,(R Z5828 u109 109),Z1479,Z1479⟩,Z2358,(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z966,Z5134,Z966,Z966⟩,⟨(R u4 Z1828 4),Z6842,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2684⟩,⟨⟨Z248,Z3826,Z248,Z248⟩,⟨Z1129,(R Z5394 u109 109),Z1129,Z1129⟩,⟨Z2000,Z7159,Z2000,Z2000⟩,(R u117 Z2833 117)⟩,⟨⟨(R u106 Z476 106),(R (R Z4428 u32 32) u96 96),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1317,(R (R Z5647 u32 32) u96 96),Z1317,Z1317⟩,⟨(R (R u106 Z2188 106) u122 122),Z7657,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,Z3052⟩,⟨⟨Z677,(R Z4764 u78 78),Z677,Z677⟩,⟨Z1518,Z6061,Z1518,Z1518⟩,(R u112 Z2433 112),Z3352⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3671,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5222 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),Z6899,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2717⟩,⟨⟨(R u79 Z315 79),Z3868,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1169,Z5531,Z1169,Z1169⟩,⟨Z2027,Z7304,Z2027,Z2027⟩,(R Z2883 u64 64)⟩,⟨⟨(R u4 Z557 4),(R (R Z4462 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1374 91),(R Z5683 u109 109),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2225,Z7730,Z2225,Z2225⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u79 Z747 79),(R Z4838 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z6492 u64 64),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,(R u112 Z2488 112),Z3412⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3729,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),Z5263,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1926,Z7019,Z1926,Z1926⟩,(R u117 Z2745 117)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1211,Z5583,Z1211,Z1211⟩,⟨(R u112 Z2065 112),Z7447,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 Z2918 57)⟩,⟨⟨Z595,Z4549,Z595,Z595⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5731 u109 109),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u112 Z2274 112),Z7791,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3209 u122 122)⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z4872 u78 78),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1712,(R Z6568 u64 64),Z1712,Z1712⟩,(R u112 Z2504 112),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3534,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R Z5080 u109 109),Z917,Z917⟩,⟨Z1802,Z6787,Z1802,Z1802⟩,Z2649⟩,⟨⟨(R u1 Z186 1),Z3786,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1116,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1116,Z1116⟩,⟨Z1973,Z7080,Z1973,Z1973⟩,(R u117 Z2789 117)⟩,⟨⟨(R u65 Z422 65),(R (R Z4264 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5621 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2166 106),Z7575,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u57 Z3011 57)⟩,⟨⟨Z663,Z4716,Z663,Z663⟩,⟨Z1496,(R Z5834 u109 109),Z1496,Z1496⟩,(R u112 (R u106 Z2385 106) 112),(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3613,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R Z5157 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),Z6853,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u114 Z2693 114)⟩,⟨⟨Z254,Z3830,Z254,Z254⟩,⟨Z1135,(R (R Z5509 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2007,Z7168,Z2007,Z2007⟩,(R u117 Z2843 117)⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4436 u32 32) u96 96),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1325,(R (R Z5651 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2194,(R Z7666 u64 64),Z2194,Z2194⟩,Z3087⟩,⟨⟨(R u79 Z735 79),(R Z4788 u78 78),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1533,Z6145,Z1533,Z1533⟩,(R u112 (R u79 Z2437 79) 112),Z3359⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3683,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1015 68),(R (R Z5236 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),Z6940,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2726 53)⟩,⟨⟨(R u79 Z327 79),Z3876,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1179,Z5539,Z1179,Z1179⟩,⟨Z2033,Z7359,Z2033,Z2033⟩,Z2903⟩,⟨⟨(R u4 Z564 4),Z4470,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1379 91),Z5704,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2237,(R Z7753 u64 64),Z2237,Z2237⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u79 Z752 79),(R Z4845 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u79 Z1595 79),Z6537,(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R u112 Z2492 112),Z3418⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3735,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),(R Z5277 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1942,(R Z7030 u64 64),Z1942,Z1942⟩,Z2753⟩,⟨⟨(R u68 Z367 68),(R (R Z4017 u78 78) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1224,(R (R Z5589 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u112 Z2071 112),Z7455,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z622 u15 15),(R Z4590 u109 109),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R u91 Z1423 91),Z5751,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 Z2285 112),(R Z7822 u64 64),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u1 Z814 1),(R (R Z4879 u78 78) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1743 106),Z6732,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u57 (R u53 Z2524 53) 57),Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3581,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z943 u27 27),(R (R Z5115 u32 32) u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1814,(R Z6792 u64 64),Z1814,Z1814⟩,(R Z2661 u113 113)⟩,⟨⟨(R u65 Z208 65),Z3799,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1120,(R (R Z5351 u32 32) u96 96),Z1120,Z1120⟩,⟨Z1977,Z7115,Z1977,Z1977⟩,(R u53 Z2809 53)⟩,⟨⟨(R u65 Z431 65),(R (R Z4370 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2173 106),Z7602,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 Z3028 121)⟩,⟨⟨Z667,Z4720,Z667,Z667⟩,⟨Z1500,Z5865,Z1500,Z1500⟩,Z2401,Z3317⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3635,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),(R Z5167 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),Z6870,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2698⟩,⟨⟨(R Z276 u78 78),Z3837,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1151,(R (R Z5516 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2012,(R Z7237 u64 64),Z2012,Z2012⟩,(R u117 Z2847 117)⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R Z1336 u122 122),Z5661,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2210,(R Z7681 u64 64),Z2210,Z2210⟩,Z3098⟩,⟨⟨(R u79 Z739 79),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R Z1548 u96 96),Z6361,(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u79 Z2447 79),Z3376⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3691,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u53 Z1032 53),(R (R Z5244 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1891 53),(R Z6970 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u4 Z339 4),Z3880,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1183,Z5555,Z1183,Z1183⟩,⟨(R Z2052 u48 48),(R Z7394 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z2907⟩,⟨⟨(R u68 Z580 68),Z4498,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1387 91),Z5721,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2242,(R Z7762 u64 64),Z2242,Z2242⟩,(R Z3181 u64 64)⟩,⟨⟨(R u79 Z756 79),(R Z4850 u78 78),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u79 Z1599 79),Z6549,(R u79 Z1599 79),(R u79 Z1599 79)⟩,(R u112 Z2496 112),Z3425⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3741,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1088,(R Z5287 u109 109),Z1088,Z1088⟩,⟨Z1948,Z7048,Z1948,Z1948⟩,(R u53 Z2761 53)⟩,⟨⟨(R u68 Z377 68),(R (R Z4140 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1232 u96 96),(R (R Z5595 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2079,Z7476,Z2079,Z2079⟩,(R u121 Z2935 121)⟩,⟨⟨(R u79 Z639 79),Z4610,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1446 u96 96),(R Z5794 u109 109),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2316,Z7834,Z2316,Z2316⟩,Z3243⟩,⟨⟨Z864,(R Z4894 u78 78),Z864,Z864⟩,⟨(R u114 Z1750 114),Z6742,(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R (R u114 (R Z2607 u113 113) 114) u122 122),Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3586,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z952 91),(R (R Z5123 u32 32) u96 96),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1818,Z6823,Z1818,Z1818⟩,Z2672⟩,⟨⟨(R u65 Z218 65),Z3806,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1125,Z5372,Z1125,Z1125⟩,⟨Z1984,(R Z7136 u64 64),Z1984,Z1984⟩,(R u53 Z2819 53)⟩,⟨⟨Z461,(R (R Z4424 u32 32) u96 96),Z461,Z461⟩,⟨Z1302,(R (R (R Z5631 u32 32) u96 96) u109 109),Z1302,Z1302⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z7642 u64 64),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z671,Z4729,Z671,Z671⟩,⟨Z1508,Z5872,Z1508,Z1508⟩,Z2418,Z3331⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3642,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),Z5192,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),(R Z6880 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u114 Z2706 114)⟩,⟨⟨Z281,Z3859,Z281,Z281⟩,⟨Z1158,(R (R Z5520 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2021,(R Z7289 u64 64),Z2021,Z2021⟩,Z2871⟩,⟨⟨(R u4 Z548 4),(R (R Z4457 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1368 91),Z5677,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2219,(R Z7687 u64 64),Z2219,Z2219⟩,(R Z3102 u122 122)⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1553,Z6425,Z1553,Z1553⟩,(R u112 Z2484 112),Z3385⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3721,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1041 53),Z5255,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1909 117),Z6999,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2740 117)⟩,⟨⟨(R u4 Z346 4),Z3884,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1192,(R Z5562 u109 109),Z1192,Z1192⟩,⟨Z2060,Z7428,Z2060,Z2060⟩,Z2911⟩,⟨⟨(R u68 Z587 68),Z4520,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1391 91),(R Z5727 u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2266 u42 42),(R Z7767 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3200⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z4857 u78 78),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u65 Z1692 65),Z6561,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u112 Z2500 112),Z3441⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3749,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1103,Z5303,Z1103,Z1103⟩,⟨Z1957,Z7065,Z1957,Z1957⟩,(R u117 Z2781 117)⟩,⟨⟨Z387,(R (R Z4201 u32 32) u96 96),Z387,Z387⟩,⟨(R u57 Z1242 57),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2102 57),(R Z7485 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z655,Z4620,Z655,Z655⟩,⟨Z1471,Z5813,Z1471,Z1471⟩,⟨Z2321,(R Z7845 u64 64),Z2321,Z2321⟩,Z3259⟩,⟨⟨Z895,(R Z4900 u78 78),Z895,Z895⟩,⟨Z1773,(R Z6747 u64 64),Z1773,Z1773⟩,(R (R u114 (R Z2611 u113 113) 114) u122 122),Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3527,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u114 Z905 114),(R Z5065 u109 109),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1789,Z6776,Z1789,Z1789⟩,Z2639⟩,⟨⟨Z175,Z3757,Z175,Z175⟩,⟨Z1113,(R (R Z5340 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1969,Z7076,Z1969,Z1969⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R u65 Z415 65),(R Z4224 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R (R Z5607 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),(R Z7530 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3001 57)⟩,⟨⟨Z660,(R Z4646 u109 109),Z660,Z660⟩,⟨Z1481,(R Z5829 u109 109),Z1481,Z1481⟩,Z2368,(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z5135,Z970,Z970⟩,⟨(R u4 Z1831 4),Z6844,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2689 u50 50)⟩,⟨⟨Z249,Z3827,Z249,Z249⟩,⟨Z1130,Z5411,Z1130,Z1130⟩,⟨Z2001,Z7160,Z2001,Z2001⟩,(R u117 Z2834 117)⟩,⟨⟨(R u106 Z482 106),(R (R Z4433 u32 32) u96 96),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1319,(R (R Z5648 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2189,(R Z7659 u64 64),Z2189,Z2189⟩,Z3072⟩,⟨⟨(R u79 Z732 79),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1519,Z6077,Z1519,Z1519⟩,(R u112 (R u79 Z2434 79) 112),Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3672,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),Z5224,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,(R Z6900 u64 64),Z1871,Z1871⟩,(R u53 Z2721 53)⟩,⟨⟨(R u79 Z316 79),Z3873,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1175,Z5533,Z1175,Z1175⟩,⟨Z2028,(R Z7306 u64 64),Z2028,Z2028⟩,Z2894⟩,⟨⟨(R u4 Z560 4),(R (R Z4464 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1375 91),(R Z5684 u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2230,(R Z7740 u64 64),Z2230,Z2230⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u79 Z748 79),(R Z4840 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u91 Z1592 91),Z6493,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u112 Z2489 112),Z3413⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3730,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),Z5265,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1935,(R Z7021 u64 64),Z1935,Z1935⟩,(R u117 Z2749 117)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1212,Z5585,Z1212,Z1212⟩,⟨Z2066,Z7449,Z2066,Z2066⟩,(R u57 Z2920 57)⟩,⟨⟨Z599,Z4550,Z599,Z599⟩,⟨(R Z1418 u27 27),Z5746,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z7795 u64 64),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3211⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z4873 u78 78),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R Z1734 u42 42),Z6577,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u112 Z2505 112),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u27 27),(R (R Z5102 u32 32) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1803,Z6789,Z1803,Z1803⟩,Z2658⟩,⟨⟨(R u65 Z202 65),Z3787,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1117,(R (R Z5348 u32 32) u96 96),Z1117,Z1117⟩,⟨Z1974,(R Z7081 u64 64),Z1974,Z1974⟩,Z2806⟩,⟨⟨(R u65 Z424 65),(R Z4284 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5622 u32 32) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2167 106),(R Z7577 u64 64),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u57 Z3013 57)⟩,⟨⟨Z664,Z4717,Z664,Z664⟩,⟨Z1497,(R Z5835 u109 109),Z1497,Z1497⟩,(R u112 (R u106 Z2386 106) 112),(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3620,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),Z5160,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),Z6859,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u114 Z2694 114)⟩,⟨⟨Z264,Z3832,Z264,Z264⟩,⟨Z1137,(R (R Z5510 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2008,(R Z7169 u64 64),Z2008,Z2008⟩,(R u117 Z2844 117)⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4437 u32 32) u96 96) u109 109),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1326,(R (R Z5652 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2196,(R Z7672 u64 64),Z2196,Z2196⟩,Z3095⟩,⟨⟨(R u79 Z736 79),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1535,Z6193,Z1535,Z1535⟩,Z2444,Z3372⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3684,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1016 68),(R (R Z5238 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1881 53),Z6944,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u53 Z2728 53)⟩,⟨⟨Z330,Z3877,Z330,Z330⟩,⟨Z1180,Z5540,Z1180,Z1180⟩,⟨Z2036,(R Z7361 u64 64),Z2036,Z2036⟩,Z2904⟩,⟨⟨(R u4 Z566 4),Z4478,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1381 91),Z5705,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2238,Z7755,Z2238,Z2238⟩,Z3158⟩,⟨⟨(R u79 Z753 79),(R Z4846 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z6541,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,(R u112 Z2493 112),Z3420⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3737,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),Z5280,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1944,Z7032,Z1944,Z1944⟩,(R u53 Z2755 53)⟩,⟨⟨(R u68 Z371 68),(R Z4046 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1229 u96 96),(R (R (R Z5590 u32 32) u96 96) u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2072,Z7465,Z2072,Z2072⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z623 u15 15),(R Z4592 u109 109),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u91 Z1424 91),Z5752,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 Z2287 112),Z7824,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z840 65),(R (R Z4880 u78 78) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u114 Z1744 114),Z6733,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u57 (R u53 Z2525 53) 57),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3582,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z945 91),(R (R Z5116 u32 32) u96 96),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1815,Z6800,Z1815,Z1815⟩,(R Z2665 u113 113)⟩,⟨⟨(R u65 Z212 65),Z3800,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1122,(R Z5355 u109 109),Z1122,Z1122⟩,⟨Z1978,(R Z7117 u64 64),Z1978,Z1978⟩,(R u53 Z2810 53)⟩,⟨⟨Z436,(R (R Z4372 u32 32) u96 96),Z436,Z436⟩,⟨Z1288,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1288,Z1288⟩,⟨(R u106 Z2175 106),(R Z7604 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z668,Z4722,Z668,Z668⟩,⟨Z1505,Z5867,Z1505,Z1505⟩,Z2412,Z3319⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3637,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R Z5168 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),Z6871,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2699⟩,⟨⟨Z277,Z3839,Z277,Z277⟩,⟨Z1152,(R (R Z5517 u32 32) u96 96),Z1152,Z1152⟩,⟨Z2013,(R Z7256 u64 64),Z2013,Z2013⟩,(R u117 Z2848 117)⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4452 u32 32) u96 96),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R Z1337 u122 122),Z5662,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2212,Z7682,Z2212,Z2212⟩,(R Z3099 u122 122)⟩,⟨⟨(R u79 Z740 79),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6377,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u112 Z2481 112),Z3380⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3692,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u53 Z1036 53),(R (R Z5245 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1900 117),Z6979,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2736 53)⟩,⟨⟨(R u4 Z340 4),Z3881,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1185,Z5556,Z1185,Z1185⟩,⟨(R Z2056 u48 48),(R Z7396 u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z2908⟩,⟨⟨(R u68 Z581 68),Z4502,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1388 91),Z5722,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2250,Z7763,Z2250,Z2250⟩,(R Z3182 u64 64)⟩,⟨⟨(R u79 Z757 79),(R (R Z4851 u78 78) u109 109),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1659,Z6552,Z1659,Z1659⟩,(R u112 Z2497 112),Z3427⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3742,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1098,(R Z5289 u109 109),Z1098,Z1098⟩,⟨Z1949,Z7053,Z1949,Z1949⟩,(R u53 Z2762 53)⟩,⟨⟨(R u68 Z378 68),Z4154,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1233 u96 96),(R (R Z5596 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2083,Z7480,Z2083,Z2083⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4617,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1447,(R Z5795 u109 109),Z1447,Z1447⟩,⟨Z2318,Z7837,Z2318,Z2318⟩,Z3244⟩,⟨⟨Z885,(R Z4895 u78 78),Z885,Z885⟩,⟨(R u114 (R u106 Z1755 106) 114),Z6744,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,(R (R u114 (R Z2608 u113 113) 114) u122 122),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3587,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z954 91),(R (R Z5124 u32 32) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1822 4),Z6825,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2673⟩,⟨⟨(R u65 Z219 65),Z3808,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1126,(R Z5382 u109 109),Z1126,Z1126⟩,⟨Z1986,Z7142,Z1986,Z1986⟩,(R u53 Z2820 53)⟩,⟨⟨(R Z462 u42 42),(R (R Z4425 u32 32) u96 96),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1305,(R (R Z5643 u32 32) u96 96),Z1305,Z1305⟩,⟨(R (R u106 Z2185 106) u122 122),Z7648,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,(R u121 Z3039 121)⟩,⟨⟨Z672,Z4730,Z672,Z672⟩,⟨Z1509,Z5914,Z1509,Z1509⟩,(R (R Z2423 u15 15) u48 48),Z3337⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3644,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5195 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),(R Z6882 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u114 Z2707 114)⟩,⟨⟨(R Z302 u15 15),Z3860,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1160,Z5523,Z1160,Z1160⟩,⟨Z2022,Z7295,Z2022,Z2022⟩,Z2878⟩,⟨⟨(R u4 Z551 4),(R (R Z4458 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1370 91),Z5678,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2221,Z7695,Z2221,Z2221⟩,(R Z3104 u122 122)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1568,Z6453,Z1568,Z1568⟩,(R u112 Z2485 112),Z3386⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3725,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1043 53),Z5256,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1913 117),(R Z7000 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2741 117)⟩,⟨⟨(R u4 Z347 4),Z3885,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1195,(R Z5564 u109 109),Z1195,Z1195⟩,⟨(R u112 Z2061 112),Z7430,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u68 Z589 68),(R Z4522 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1392 91),(R Z5728 u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z7768 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R Z3205 u122 122)⟩,⟨⟨(R (R (R Z781 u15 15) u32 32) u48 48),(R Z4858 u78 78),(R (R (R Z781 u15 15) u32 32) u48 48),(R (R (R Z781 u15 15) u32 32) u48 48)⟩,⟨(R u65 Z1698 65),Z6564,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u112 Z2501 112),Z3443⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3750,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1104,Z5305,Z1104,Z1104⟩,⟨Z1962,(R Z7067 u64 64),Z1962,Z1962⟩,(R u117 Z2782 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z4202 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),(R (R Z5603 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7486,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z2947 57)⟩,⟨⟨Z656,(R Z4630 u109 109),Z656,Z656⟩,⟨Z1472,Z5814,Z1472,Z1472⟩,⟨Z2348,Z7849,Z2348,Z2348⟩,Z3260⟩,⟨⟨(R u114 Z897 114),(R Z4901 u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1779,Z6764,Z1779,Z1779⟩,Z2613,Z3501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24820 ok24820)
