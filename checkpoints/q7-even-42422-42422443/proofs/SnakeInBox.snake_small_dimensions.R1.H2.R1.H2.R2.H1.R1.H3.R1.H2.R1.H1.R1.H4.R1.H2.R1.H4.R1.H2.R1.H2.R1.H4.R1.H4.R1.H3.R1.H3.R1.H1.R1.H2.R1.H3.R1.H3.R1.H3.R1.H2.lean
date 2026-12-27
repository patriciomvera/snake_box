import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s42086 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 2056379) (lf 990895282852429856) (lf 548869)) (node (lf 88859811120682653817520134) (lf 95666437537838) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 855787295642878112) (lf 7896017207143898185774) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 122610379350219) (lf 990879888347234316) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 7379454317793767374980) (lf 3408159) (lf 8560136023695180660784) (lf 7379454317793767374980)) (node (lf 130304812916909) (lf 963886877550231636) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663171) (lf 9298167918430513791028) (lf 1663171) (lf 1663171)) (node (lf 123709890961617) (lf 990888684574605326) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 12013723795) (lf 3359063) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 131953073193006) (lf 12550840499) (lf 12550840499)) (node (lf 12396644407632368042000) (lf 9372026965513663807564) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 909355) (lf 5903651740395191353366) (lf 909355) (lf 909355))) (node (node (lf 981886983751221386) (lf 8925921287) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124558541550665754) (lf 14630715482) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1761367) (lf 972862188551864346) (lf 1761367) (lf 1761367)) (node (lf 8892402629997261095088) (lf 8191291199919214952470) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1204359) (lf 14093884496544902529118) (lf 8560226086891635212320) (lf 1204359)) (node (lf 3825541157) (lf 963869285229969460) (lf 3825541157) (lf 3825541157)) (node (lf 13758931139) (lf 918829989548884014) (lf 13758931139) (lf 13758931139)) (node (lf 139103053766861) (lf 5534689832924518449166) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 1155085) (lf 3457325) (lf 990896383974686776) (lf 1155085)) (node (lf 34637770743847) (lf 117655797940229) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912724082829) (lf 981902372551442486) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443580613) (lf 990906276760911886) (lf 16443580613) (lf 16443580613))) (node (node (lf 954862087250813060) (lf 3408225) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93091568007182266614972436) (lf 12482723894) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8855446076609772716176) (lf 1144030862041350228) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1941613) (lf 990879889018322966) (lf 1941613) (lf 1941613))) (node (node (lf 6375858203) (lf 12482723847) (lf 6375858203) (lf 6375858203)) (node (lf 33539064504365) (lf 17046683768) (lf 33539064504365) (lf 33539064504365)) (node (lf 135804250415303) (lf 972878681226281016) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056439) (lf 6936768489915630878746) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1351813) (lf 2072801) (lf 990910676283883556) (lf 1351813)) (node (lf 3154485291) (lf 119855693643830) (lf 3154485291) (lf 3154485291)) (node (lf 15503909063) (lf 8855446057362144362542) (lf 15503909063) (lf 15503909063)) (node (lf 69825364451415) (lf 7674521152677973508110) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 11745239183) (lf 3391803) (lf 8191291221909447508030) (lf 11745239183)) (node (lf 7010555477762724118670) (lf 1080990363332509798) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132620) (lf 8855401027962940342330) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407277777063) (lf 8191048004439824875540) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3825410069) (lf 3441009) (lf 3825410069) (lf 3825410069)) (node (lf 31339772796951) (lf 126456320278586) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134419) (lf 1144031961552978006) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 7010555464011580047382) (lf 1957999) (lf 1957999))) (node (node (lf 3422871587) (lf 16107233392) (lf 3422871587) (lf 3422871587)) (node (lf 139100905971885) (lf 1144008871808253996) (lf 139100905971885) (lf 139100905971885)) (node (lf 1777753) (lf 120960238510160) (lf 1777753) (lf 1777753)) (node (lf 16980549813) (lf 8191327230915257237530) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 79791760605869320014184452) (lf 3195149) (lf 8191291208715307974694) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 102263507845178) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638012103) (lf 8265096207105371308084) (lf 15638012103) (lf 15638012103)) (node (lf 53332689952801) (lf 7231844330904412749838) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11879456911) (lf 3162439) (lf 11879456911) (lf 11879456911)) (node (lf 132503030849709) (lf 119858310889516) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966907023) (lf 9372026955618059157562) (lf 14966907023) (lf 14966907023)) (node (lf 66528037642281) (lf 6936768486617095995412) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (node (lf 66524279136297) (lf 123159530176596) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510330785941) (lf 9298240003512342544486) (lf 121510330785941) (lf 121510330785941)) (node (lf 1974385) (lf 7969840199041750106134) (lf 1974385) (lf 1974385))) (node (node (lf 99517145063587) (lf 837764097616855084) (lf 99517145063587) (lf 99517145063587)) (node (lf 140200551866543) (lf 963864886311043116) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709622509769) (lf 5682272791614206427148) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783959) (lf 6789194540624220913696) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 548871) (lf 1711436586065756220) (lf 990896382364074016) (lf 548871)) (node (lf 127005338427555) (lf 963865986695086126) (lf 127005338427555) (lf 127005338427555)) (node (lf 13356277955) (lf 918829986595913774) (lf 13356277955) (lf 13356277955)) (node (lf 122610245066907) (lf 7010510422517748121612) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1812062219) (lf 3211553) (lf 8191210149419573297200) (lf 1812062219)) (node (lf 130303739076749) (lf 1035944471588290644) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698504331) (lf 1144013269855305780) (lf 14698504331) (lf 14698504331)) (node (lf 123709890896033) (lf 8191183109130111352846) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7748434236364146507923) (lf 3211609) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 12080037940) (lf 12550824083) (lf 12550824083)) (node (lf 16174948557) (lf 9298122900026426048596) (lf 16174948557) (lf 16174948557)) (node (lf 109412288176133264657432618) (lf 7010456384819777716246) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 6375612443) (lf 11543830572) (lf 6375612443) (lf 6375612443)) (node (lf 105016045559963) (lf 131956428636256) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232775720983) (lf 972865487086747680) (lf 52232775720983) (lf 52232775720983)) (node (lf 958515) (lf 999920073622405142) (lf 958515) (lf 958515)))) (node (node (node (lf 1597579) (lf 115457101795695841518534718) (lf 8560289137286418513952) (lf 1597579)) (node (lf 7046897705) (lf 1008905281637974068) (lf 7046897705) (lf 7046897705)) (node (lf 14295834821) (lf 8486457132691753697326) (lf 14295834821) (lf 14295834821)) (node (lf 1008927827197329612) (lf 6493920524759159963662) (lf 1008927827197329612) (lf 1008927827197329612))) (node (node (lf 9887797121270329483268) (lf 3457327) (lf 990910677626060856) (lf 9887797121270329483268)) (node (lf 91277957943850287122137102) (lf 1135024762902249558) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510062301381) (lf 1080983764853276726) (lf 121510062301381) (lf 121510062301381)) (node (lf 134156258181316) (lf 999920073085534222) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 84023517546404981246148614) (lf 3359079) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 99517816152213) (lf 14630469686) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933443) (lf 9298140915524447191126) (lf 5704933443) (lf 5704933443)) (node (lf 8389501005) (lf 6936714444521079078934) (lf 8389501005) (lf 8389501005))) (node (node (lf 6375858191) (lf 14228168788) (lf 6375858191) (lf 6375858191)) (node (lf 1423171021246464044) (lf 7895990184446622285868) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 122609976631447) (lf 120958896332860) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056371) (lf 7674674281662374150170) (lf 2056371) (lf 2056371)))) (node (node (node (lf 319495) (lf 3195139) (lf 990888686185218086) (lf 319495)) (node (lf 11611234467) (lf 131950321729590) (lf 11611234467) (lf 11611234467)) (node (lf 5436416071) (lf 1080959576134516782) (lf 5436416071) (lf 5436416071)) (node (lf 123710025195735) (lf 8559964868217642598414) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1140973581) (lf 3522875) (lf 999920076306759742) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 1144046255204073479) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966989003) (lf 8855419042361449857082) (lf 14966989003) (lf 14966989003)) (node (lf 131407143297191) (lf 6936696429023057936404) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5973155865) (lf 3359091) (lf 5973155865) (lf 5973155865)) (node (lf 65424767508503) (lf 139650460008506) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 9371954915616207143002) (lf 1744981) (lf 1744981)) (node (lf 8523735143) (lf 8191147084731138834454) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013838499) (lf 1106040) (lf 12013838499) (lf 12013838499)) (node (lf 4228341815) (lf 8855355984270085161004) (lf 4228341815) (lf 4228341815)) (node (lf 66526426882121) (lf 138003475005528) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023543) (lf 6789140497428692369440) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1384583) (lf 3326221) (lf 6936804530807277813808) (lf 1384583)) (node (lf 59926403915789) (lf 1144016568860000314) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564335817) (lf 9371900851529957670964) (lf 14564335817) (lf 14564335817)) (node (lf 1585320401457250336) (lf 8191075022739054264334) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 14026940557) (lf 3293511) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833321) (lf 11543707692) (lf 132503030833321) (lf 132503030833321)) (node (lf 999913480043151502) (lf 8486457149184428113996) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 15638257865) (lf 7010591491709087449108) (lf 15638257865) (lf 15638257865))) (node (node (lf 6107127819) (lf 3416479) (lf 6107127819) (lf 6107127819)) (node (lf 11511025036863824265240) (lf 138552693194836) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 134704738771141) (lf 1130488178395004942) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577312605488510795824) (lf 7305766419586253045782) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12148056227) (lf 981879285692973100) (lf 12148056227) (lf 12148056227)) (node (lf 12819308705) (lf 9298140892434703007788) (lf 12819308705) (lf 12819308705)) (node (lf 1008925627905638552) (lf 7010438364923710062604) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 13872496543863466164312) (lf 7969786161343779700768) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 286739) (lf 16980549853) (lf 7969876233336327274528) (lf 286739)) (node (lf 1035923583082487942) (lf 1035923580733145134) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 945866985711370435) (lf 95665565122606) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 9224371956933029609626) (lf 7010591487311040937996) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 11476770955) (lf 3178789) (lf 990910677089189936) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 116557293224020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 954875276826345526) (lf 44535388872717) (lf 44535388872717)) (node (lf 15101272225) (lf 8191201123528620867598) (lf 15101272225) (lf 15101272225))) (node (node (lf 83418980840614172431630340) (lf 3359067) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638579221) (lf 117659824472116) (lf 31339638579221) (lf 31339638579221)) (node (lf 16175079633) (lf 8855419056655101018196) (lf 16175079633) (lf 16175079633)) (node (lf 1941675) (lf 8559982887014198624278) (lf 1941675) (lf 1941675))) (node (node (lf 4228128783) (lf 12080685108) (lf 4228128783) (lf 4228128783)) (node (lf 105015911211163) (lf 131956831289446) (lf 105015911211163) (lf 105015911211163)) (node (lf 103367511432038939215151126) (lf 846773493613166640) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 811091) (lf 7010483408616565243930) (lf 811091) (lf 811091)))) (node (node (node (lf 7158066364012550996100) (lf 17114718431) (lf 7674674287159932289060) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 1135006071070359604) (lf 15637749927) (lf 15637749927)) (node (lf 12027664485213765386246) (lf 8265105211006091182126) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1135030266232471756) (lf 5682272792713718054926) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 774698310208405636) (lf 3359031) (lf 8191210156016643063868) (lf 774698310208405636)) (node (lf 97318524477583) (lf 119855693889626) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301325) (lf 139646433427510) (lf 121510062301325) (lf 121510062301325)) (node (lf 134156257886372) (lf 6789077440436839301140) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 117657945956486) (lf 3309929) (lf 117657945956486) (lf 117657945956486)) (node (lf 6936804533563976614036) (lf 983094) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107586627) (lf 9298167937122211463254) (lf 6107586627) (lf 6107586627)) (node (lf 16175177933) (lf 8560027923010472411158) (lf 16175177933) (lf 16175177933))) (node (node (lf 6509830169) (lf 15033171973) (lf 6509830169) (lf 6509830169)) (node (lf 12685107373) (lf 7822230229749414133804) (lf 12685107373) (lf 12685107373)) (node (lf 135804653068439) (lf 120959030550590) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389599349) (lf 7674701303260138422298) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1368199) (lf 3514795) (lf 7674674288259443916838) (lf 1368199)) (node (lf 12550791339) (lf 138547391594550) (lf 12550791339) (lf 12550791339)) (node (lf 5973286981) (lf 8855274923874838855732) (lf 5973286981) (lf 5973286981)) (node (lf 14967070935) (lf 7010456380421731205134) (lf 14967070935) (lf 14967070935))) (node (node (lf 2214731789) (lf 3350935) (lf 999920076709412932) (lf 2214731789)) (node (lf 62125695688749) (lf 139646903238776) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027382927) (lf 8855446063959214129210) (lf 14027382927) (lf 14027382927)) (node (lf 1108013067185733798) (lf 8191075026037589147668) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 14563877015) (lf 3539315) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 123158993305676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308436063486623812) (lf 9372026973210245202010) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1974511) (lf 7969822184643240591382) (lf 1974511) (lf 1974511))) (node (node (lf 801734203301724323) (lf 16912539772) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 8523341883) (lf 8043735273822407524396) (lf 8523341883) (lf 8523341883)) (node (lf 66526963769369) (lf 5534662810227242549260) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147447) (lf 990882088712699936) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1384581) (lf 3227925) (lf 8560118009296671146032) (lf 1384581)) (node (lf 97318390292645) (lf 981896877879017548) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996995) (lf 8855401024664405458996) (lf 5167996995) (lf 5167996995)) (node (lf 15101321437) (lf 8560027918612425900046) (lf 15101321437) (lf 15101321437))) (node (node (lf 1543675923) (lf 3457357) (lf 1543675923) (lf 1543675923)) (node (lf 16174686377) (lf 11677384750) (lf 16174686377) (lf 16174686377)) (node (lf 1071978770662473870) (lf 8486484170782192386124) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1080992019110232232) (lf 7674692292762348781588) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10404369013426299748362) (lf 3539325) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12416622761) (lf 126458199326806) (lf 12416622761) (lf 12416622761)) (node (lf 121510330671253) (lf 792716004433461270) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175177961) (lf 8191210135125922136086) (lf 16175177961) (lf 16175177961))) (node (node (lf 12148121765) (lf 1035922479140667399) (lf 12148121765) (lf 12148121765)) (node (lf 12685090977) (lf 9371954890327439704108) (lf 12685090977) (lf 12685090977)) (node (lf 1794139) (lf 7010456379322219577356) (lf 1794139) (lf 1794139)) (node (lf 13872496542763149099064) (lf 6936804522011184791584) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 1204357) (lf 16980353213) (lf 990900780410650656) (lf 1204357)) (node (lf 3288670247) (lf 98964972421172) (lf 3288670247) (lf 3288670247)) (node (lf 11953868501719538221060) (lf 9371783754641110941742) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 123709890977997) (lf 7969876222341210996748) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 13624270987) (lf 3162407) (lf 7010609525898806263864) (lf 13624270987)) (node (lf 1433647) (lf 1008923973201428566) (lf 1433647) (lf 1433647)) (node (lf 12249124496039062568972) (lf 112158239719478) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811075) (lf 8191210130727875624974) (lf 811075) (lf 811075))) (node (node (lf 117110136316053) (lf 3490139) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638464533) (lf 131953475846196) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353741) (lf 9371954912317672259668) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056395) (lf 7010483406417541988374) (lf 2056395) (lf 2056395))) (node (node (lf 4228079639) (lf 1089590) (lf 4228079639) (lf 4228079639)) (node (lf 9224227824150619963546) (lf 16107110512) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311441748167) (lf 1130525564072607792) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023669) (lf 8191075029336124031002) (lf 2023669) (lf 2023669)))) (node (node (node (lf 303109) (lf 2089213) (lf 990895283120865316) (lf 303109)) (node (lf 15637815465) (lf 112159112134710) (lf 15637815465) (lf 15637815465)) (node (lf 14430052551) (lf 8265123225404600696878) (lf 14430052551) (lf 14430052551)) (node (lf 6510338139) (lf 6789077437138304417806) (lf 6510338139) (lf 6510338139))) (node (node (lf 918828891648401540) (lf 3227961) (lf 8191327249606954909756) (lf 918828891648401540)) (node (lf 96218744414351) (lf 1080987064797626464) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629901) (lf 9298077849736501100602) (lf 130306960629901) (lf 130306960629901)) (node (lf 108203214782563847118798886) (lf 990874391325884436) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214797335) (lf 3457387) (lf 2214797335) (lf 2214797335)) (node (lf 9002857884217955877012) (lf 116560715481146) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916739) (lf 1080981566367072342) (lf 14295916739) (lf 14295916739)) (node (lf 1941677) (lf 7305658333195195957270) (lf 1941677) (lf 1941677))) (node (node (lf 123156108083344) (lf 15436144742) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100906021037) (lf 9371756731943835041836) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076798002144061571222) (lf 1130517868967493702) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566517) (lf 8560145018799807512602) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 598033) (lf 3227913) (lf 990895283255083046) (lf 598033)) (node (lf 6862972516324592599178) (lf 963872583764852794) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047159881) (lf 8265060178308352278580) (lf 7047159881) (lf 7047159881)) (node (lf 1144037465621479638) (lf 6493974567954688507918) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 5436088337) (lf 3195205) (lf 999920078051590232) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 102266124582956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14966939847) (lf 9298194943326812946490) (lf 14966939847) (lf 14966939847)) (node (lf 62129454243913) (lf 990882087907393556) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12416458905) (lf 3424633) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730988573316399126) (lf 138552156323916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510599237843) (lf 9298240000213807661152) (lf 121510599237843) (lf 121510599237843)) (node (lf 16040911023) (lf 7010609507207108591638) (lf 16040911023) (lf 16040911023))) (node (node (lf 88253503491431971867082756) (lf 17046757502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 9298113870836938735660) (lf 8523341871) (lf 8523341871)) (node (lf 103972048137830297449857048) (lf 7010402336126691033100) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7986798679) (lf 7010510433512864399392) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1646737) (lf 3162391) (lf 7674692308155511570480) (lf 1646737)) (node (lf 95119232770189) (lf 112159112495180) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679563) (lf 8855419039062914973748) (lf 1679563) (lf 1679563)) (node (lf 123710025179297) (lf 6789194530728616263694) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 10403094675) (lf 3375445) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 117659421818926) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 8855446073854818779212) (lf 53331750395921) (lf 53331750395921)) (node (lf 892971) (lf 8191210134026410508308) (lf 892971) (lf 892971))) (node (node (lf 119857170497674) (lf 3441023) (lf 119857170497674) (lf 119857170497674)) (node (lf 34638710399003) (lf 139652339056726) (lf 34638710399003) (lf 34638710399003)) (node (lf 9003002018649834406036) (lf 1130525562327777302) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175145169) (lf 8191237156723686408214) (lf 16175145169) (lf 16175145169))) (node (node (lf 30239724199971) (lf 94566053412871) (lf 30239724199971) (lf 30239724199971)) (node (lf 12416589985) (lf 9372026947921477763116) (lf 12416589985) (lf 12416589985)) (node (lf 12765696389844702937114) (lf 7010483400919983849484) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1007675) (lf 990893083829141536) (lf 1007675) (lf 1007675)))))) (node (node (node (node (node (lf 90119) (lf 2072701) (lf 8191201133424225517600) (lf 90119)) (node (lf 88859811120685952419553286) (lf 837765197128482862) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4765294659) (lf 8264952088618760306734) (lf 4765294659) (lf 4765294659)) (node (lf 122610379350171) (lf 8191075021639542636556) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1138699) (lf 3490079) (lf 7674701315354766327856) (lf 1138699)) (node (lf 130304007577741) (lf 981901276059746388) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794251) (lf 8855473082258443518004) (lf 1794251) (lf 1794251)) (node (lf 15101305049) (lf 8191147080333092323342) (lf 15101305049) (lf 15101305049))) (node (node (lf 14161207443) (lf 3408215) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 11677925422) (lf 12148170915) (lf 12148170915)) (node (lf 12396716465226405969936) (lf 8265105231896812109908) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811083) (lf 6493947550754970746902) (lf 811083) (lf 811083))) (node (node (lf 2214813719) (lf 11543085061) (lf 2214813719) (lf 2214813719)) (node (lf 94905178124558541550600218) (lf 138553095848026) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106587207) (lf 1130525562596212762) (lf 48934106587207) (lf 48934106587207)) (node (lf 974965) (lf 990910675344359446) (lf 974965) (lf 974965)))) (node (node (node (lf 1597575) (lf 14093884496544902529086) (lf 990910676015448096) (lf 1597575)) (node (lf 7046766629) (lf 981883683739484212) (lf 7046766629) (lf 7046766629)) (node (lf 14295802051) (lf 7896161322331974303790) (lf 14295802051) (lf 14295802051)) (node (lf 123709890928845) (lf 5682263785514463297550) (lf 123709890928845) (lf 123709890928845))) (node (node (lf 9887652990688889487364) (lf 3522861) (lf 8191210153817619808312) (lf 9887652990688889487364)) (node (lf 34637770711055) (lf 117656670634070) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793849541) (lf 117655797940278) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443580581) (lf 8191291195521168441358) (lf 16443580581) (lf 16443580581))) (node (node (lf 1237015) (lf 3440993) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 13690830902) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 8265123247394833252438) (lf 1728595) (lf 1728595)) (node (lf 8389533805) (lf 8191075027137100775446) (lf 8389533805) (lf 8389533805))) (node (node (lf 4228046863) (lf 12483354682) (lf 4228046863) (lf 4228046863)) (node (lf 68723570860085) (lf 139654889193596) (lf 68723570860085) (lf 68723570860085)) (node (lf 119311441649815) (lf 120958627897400) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023635) (lf 7010555466210603302938) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1613957) (lf 1974497) (lf 999920074561929252) (lf 1613957)) (node (lf 3959791659) (lf 123154228576310) (lf 3959791659) (lf 3959791659)) (node (lf 8486466154191170060422) (lf 9298167915131978907694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6376087639) (lf 7969669057857863204878) (lf 6376087639) (lf 6376087639))) (node (node (lf 11745222795) (lf 3440955) (lf 990910678028714046) (lf 11745222795)) (node (lf 8781505959783715651750) (lf 1135033558861054054) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 9298122885732774887482) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 135805324288199) (lf 6051252713483388846100) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5972893717) (lf 3457393) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930791) (lf 131953878499386) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698569923) (lf 8486511200076538052698) (lf 14698569923) (lf 14698569923)) (node (lf 7584211047) (lf 7674638250666331865110) (lf 7584211047) (lf 7584211047))) (node (node (lf 87650737709102135901454371) (lf 983045) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1135011022429913260) (lf 8264979109117012951084) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332287348821) (lf 138003474939984) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007253) (lf 999920073890840602) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1106053) (lf 3244301) (lf 990910676418101286) (lf 1106053)) (node (lf 26941055082509) (lf 102263642062906) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 8855392017465150701620) (lf 14027399365) (lf 14027399365)) (node (lf 53332287299617) (lf 7674566188674247294990) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 14026940559) (lf 3211591) (lf 14026940559) (lf 14026940559)) (node (lf 11879702697) (lf 123156845821996) (lf 11879702697) (lf 11879702697)) (node (lf 16040648847) (lf 1135009369001230394) (lf 16040648847) (lf 16040648847)) (node (lf 13282196222757367775272) (lf 7010555462912068419604) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 3959644179) (lf 3219847) (lf 3959644179) (lf 3959644179)) (node (lf 66524279136281) (lf 126458065109076) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510599237829) (lf 1144046255204139120) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129454063665) (lf 990895282181341206) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11342749859) (lf 918828887084204039) (lf 11342749859) (lf 11342749859)) (node (lf 139650796044462) (lf 9298122878036193493036) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709622509721) (lf 5903633720499123699724) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577781975) (lf 6936768493214165762080) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 155659) (lf 1711436586065690684) (lf 8191210140623480274976) (lf 155659)) (node (lf 783718705347707014) (lf 981880385204600878) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13624713411) (lf 954858784151748654) (lf 13624713411) (lf 13624713411)) (node (lf 122610245001371) (lf 6936768482219049484300) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 5033287691) (lf 3244321) (lf 7674737344151785357360) (lf 5033287691)) (node (lf 130304812884109) (lf 1080980467727859796) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 9372080995515052818484) (lf 1679437) (lf 1679437)) (node (lf 15101304993) (lf 8560117990604973473806) (lf 15101304993) (lf 15101304993))) (node (node (lf 1220629) (lf 3227993) (lf 1220629) (lf 1220629)) (node (lf 837768498751226002) (lf 102266661453876) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14027432081) (lf 9371909876321398472788) (lf 14027432081) (lf 14027432081)) (node (lf 1958125) (lf 7674539171474529533974) (lf 1958125) (lf 1958125))) (node (node (lf 2214780943) (lf 11678031918) (lf 2214780943) (lf 2214780943)) (node (lf 103916399648923) (lf 15033368672) (lf 103916399648923) (lf 103916399648923)) (node (lf 48934106488855) (lf 120957017284640) (lf 48934106488855) (lf 48934106488855)) (node (lf 974947) (lf 8560289131788860375062) (lf 974947) (lf 974947)))) (node (node (node (lf 1335443) (lf 17114783983) (lf 6936768495413189017636) (lf 1335443)) (node (lf 11342766245) (lf 1035926879268028468) (lf 11342766245) (lf 11342766245)) (node (lf 14295867589) (lf 8855392014166615818286) (lf 14295867589) (lf 14295867589)) (node (lf 1135030266232520916) (lf 7010429358823966933006) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 112709673787531) (lf 3211569) (lf 8191327247407931654200) (lf 112709673787531)) (node (lf 91277957943849737030778894) (lf 1144031962022789206) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306155323589) (lf 119854821228598) (lf 130306155323589) (lf 130306155323589)) (node (lf 134156258181284) (lf 8560289127390813863950) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 118207768879251) (lf 3408231) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973625493) (lf 15033172022) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933395) (lf 9371927891819419615318) (lf 5704933395) (lf 5704933395)) (node (lf 8389500973) (lf 7010501420816051503126) (lf 8389500973) (lf 8389500973))) (node (node (lf 10551960982613844508694) (lf 14228185172) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1423205656064114732) (lf 8264925065921484406828) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 118211661586583) (lf 1130525564877914172) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 7010609509406131847194) (lf 1728691) (lf 1728691)))) (node (node (node (lf 581639) (lf 3260675) (lf 8191147093527231856678) (lf 581639)) (node (lf 12550774955) (lf 131948911968263) (lf 12550774955) (lf 12550774955)) (node (lf 5973286983) (lf 9298239972726016966702) (lf 5973286983) (lf 5973286983)) (node (lf 15101321435) (lf 5903651735997144842254) (lf 15101321435) (lf 15101321435))) (node (node (lf 2214731791) (lf 3244349) (lf 7969930296323065118788) (lf 2214731791)) (node (lf 8781505959233624260750) (lf 138546787581957) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027415695) (lf 9298140900131284402234) (lf 14027415695) (lf 14027415695)) (node (lf 1108016365787996358) (lf 7010483405318030360596) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 10268893333) (lf 3391859) (lf 10268893333) (lf 10268893333)) (node (lf 34638307680295) (lf 116561923440716) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972369429) (lf 1035947769116541018) (lf 48933972369429) (lf 48933972369429)) (node (lf 7449927727) (lf 6936804516513626652694) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476983971) (lf 16912449541) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705591) (lf 918828890037256236) (lf 69823216705591) (lf 69823216705591)) (node (lf 66526963769429) (lf 999917871176597592) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523817079) (lf 6936714450018637217824) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1646727) (lf 3162383) (lf 7010591507102250238000) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 954875280114745420) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638077641) (lf 8043744285419708792884) (lf 15638077641) (lf 15638077641)) (node (lf 1585320401054597152) (lf 8560009904213916385294) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 14027071633) (lf 3342663) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 138550008840236) (lf 11879686289) (lf 11879686289)) (node (lf 1071971074081079438) (lf 954875279242330188) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 15638257833) (lf 7674674278363839266836) (lf 15638257833) (lf 15638257833))) (node (node (lf 6107389979) (lf 3441021) (lf 6107389979) (lf 6107389979)) (node (lf 11511308765289750364184) (lf 139652204838996) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 119311307415701) (lf 1130517865612050452) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194345) (lf 7674701301061115166742) (lf 16175194345) (lf 16175194345))) (node (node (lf 99517413531813) (lf 1008900880973791237) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564857) (lf 9371927868729675431980) (lf 1564857) (lf 1564857)) (node (lf 977398781112287384) (lf 7674521151578461880332) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 13872496543863466164280) (lf 990888685782564896) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 548899) (lf 16980549821) (lf 990899680899006496) (lf 548899)) (node (lf 1035923583015338118) (lf 1080959577006932014) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613893) (lf 1144009971319881774) (lf 1613893) (lf 1613893)) (node (lf 9224362949183415074970) (lf 7231952416195958210572) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 13624254603) (lf 3227941) (lf 8191327243009885143088) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 1135023663256404052) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124497688531386436) (lf 963882476215304246) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15101206689) (lf 7674701296663068655630) (lf 15101206689) (lf 15101206689))) (node (node (lf 10182981059645284720644) (lf 3391835) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538661834773) (lf 119858847760436) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101206673) (lf 8486511196778003169364) (lf 15101206673) (lf 15101206673)) (node (lf 2056431) (lf 6493974572352735019030) (lf 2056431) (lf 2056431))) (node (node (lf 6375612431) (lf 12080021511) (lf 6375612431) (lf 6375612431)) (node (lf 102816351084699) (lf 15436021862) (lf 102816351084699) (lf 102816351084699)) (node (lf 103367511432038939215052822) (lf 846773495223779376) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 811059) (lf 7674566195271317061658) (lf 811059) (lf 811059)))) (node (node (node (lf 1089541) (lf 17114718399) (lf 990893084097576996) (lf 1089541)) (node (lf 11879653541) (lf 1144013270325116980) (lf 11879653541) (lf 11879653541)) (node (lf 12027736542807803314182) (lf 8855401021365870575662) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1826911) (lf 5903633721598635327502) (lf 1826911) (lf 1826911))) (node (node (lf 918813498284261508) (lf 3408183) (lf 990900782289698876) (lf 918813498284261508)) (node (lf 105015240155279) (lf 119855828107354) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 7896125300132025040954) (lf 130306155323533) (lf 130306155323533)) (node (lf 1892455) (lf 6936651393026784149524) (lf 1892455) (lf 1892455))) (node (node (lf 117657878806662) (lf 3342697) (lf 117657878806662) (lf 117657878806662)) (node (lf 9002857885867424759972) (lf 16912449590) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107586579) (lf 9371954913417183887446) (lf 6107586579) (lf 6107586579)) (node (lf 16175177901) (lf 6494001593950499291158) (lf 16175177901) (lf 16175177901))) (node (node (lf 6509830161) (lf 15033475168) (lf 6509830161) (lf 6509830161)) (node (lf 16980091067) (lf 7896017206044386557996) (lf 16980091067) (lf 16980091067)) (node (lf 135804116066455) (lf 1130525565012131902) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131093) (lf 7969849208440028119066) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1630343) (lf 3383707) (lf 990893084231794726) (lf 1630343)) (node (lf 11745452171) (lf 139646903238710) (lf 11745452171) (lf 11745452171)) (node (lf 7047028805) (lf 9371783757939645825076) (lf 7047028805) (lf 7047028805)) (node (lf 140202699612375) (lf 7969687072256372719630) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 3288473613) (lf 3547567) (lf 990910679236673616) (lf 3288473613)) (node (lf 62125695688745) (lf 95669054717996) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040845521) (lf 9298167921729048674362) (lf 16040845521) (lf 16040845521)) (node (lf 1108016365720617126) (lf 8560009907512451268628) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10805780629) (lf 3252619) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123407855638) (lf 126457528238156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308436063486623764) (lf 8855473106447699329120) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16175194287) (lf 990893083158052886) (lf 16175194287) (lf 16175194287))) (node (node (lf 1351717) (lf 17046683653) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 8265096202707324796972) (lf 4228309039) (lf 4228309039)) (node (lf 103971162662587912732344344) (lf 5682236762817187397644) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800679) (lf 8560027928508030550048) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1646725) (lf 3277077) (lf 7010609521500759752752) (lf 1646725)) (node (lf 103915728511147) (lf 1035940073541779532) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107537483) (lf 963869284357554228) (lf 6107537483) (lf 6107537483)) (node (lf 123710025212065) (lf 6936723447322287325198) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1812111379) (lf 3490125) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 102266258800686) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 8855419052257054507084) (lf 1712209) (lf 1712209)) (node (lf 909421) (lf 990895282047123476) (lf 909421) (lf 909421))) (node (node (lf 120409073868947) (lf 3359103) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622745) (lf 131955757547606) (lf 12416622745) (lf 12416622745)) (node (lf 134705007206549) (lf 1130506870629826582) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175177937) (lf 8560145016600784257046) (lf 16175177937) (lf 16175177937))) (node (node (lf 6641602578041397330052) (lf 1080958477495304236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548473) (lf 9298194935630231552044) (lf 1548473) (lf 1548473)) (node (lf 52232909905947) (lf 990876589812301836) (lf 52232909905947) (lf 52232909905947)) (node (lf 1024123) (lf 7010591498306157215776) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1335429) (lf 139104127525053) (lf 7969930276531855818784) (lf 1335429)) (node (lf 3825541159) (lf 837768495663366196) (lf 3825541159) (lf 3825541159)) (node (lf 11953868503918762827780) (lf 7822338317239982850094) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 139103322218715) (lf 8560172032700990390284) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 11476885643) (lf 3309863) (lf 7674692312553558081592) (lf 11476885643)) (node (lf 34637904994343) (lf 1008923973335646294) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124497688531337228) (lf 981901273039798326) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 811043) (lf 990899679691046926) (lf 811043) (lf 811043))) (node (node (lf 810731505810817156) (lf 3539291) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661720085) (lf 12080578612) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178579089) (lf 1035944470581657684) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056363) (lf 7231844335302459260950) (lf 2056363) (lf 2056363))) (node (node (lf 6375563287) (lf 442375) (lf 6375563287) (lf 6375563287)) (node (lf 9224218816401005428890) (lf 138554572243056) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610110881991) (lf 1130507972423172152) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056437) (lf 8560009910810986151962) (lf 2056437) (lf 2056437)))) (node (node (node (lf 565253) (lf 2089201) (lf 8191201135623248773156) (lf 565253)) (node (lf 15637881001) (lf 116557158711350) (lf 15637881001) (lf 15637881001)) (node (lf 14430036163) (lf 8855419035764380090414) (lf 14430036163) (lf 14430036163)) (node (lf 69825498701911) (lf 6936651389728249266190) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1171471) (lf 3277113) (lf 999920076172542012) (lf 1171471)) (node (lf 105015105904783) (lf 123154228772960) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132676) (lf 8265096210403906191418) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108203214782563297027211302) (lf 8191029990041315360788) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3825410071) (lf 3285391) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424645268) (lf 117660227125306) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 9298239994716249522262) (lf 14295916691) (lf 14295916691)) (node (lf 16980484301) (lf 8191102048734865047574) (lf 16980484301) (lf 16980484301))) (node (node (lf 1335331) (lf 16107044869) (lf 1335331) (lf 1335331)) (node (lf 12685058221) (lf 918828887084285996) (lf 12685058221) (lf 12685058221)) (node (lf 9076770979996205891734) (lf 1130525565549002822) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852433461) (lf 990906277566218266) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 335897) (lf 3260681) (lf 8191201136722760400934) (lf 335897)) (node (lf 1417261) (lf 981886982274367546) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 8486421107193269551156) (lf 13490512069) (lf 13490512069)) (node (lf 1843297) (lf 6789122473134578204686) (lf 1843297) (lf 1843297))) (node (node (lf 5436219409) (lf 3260741) (lf 1044957174105440350) (lf 5436219409)) (node (lf 91882494582086001678942224) (lf 112161729380396) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13624729743) (lf 9371981919621785370682) (lf 13624729743) (lf 13624729743)) (node (lf 66527500755017) (lf 6494001592850987663380) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14563942553) (lf 3449251) (lf 14563942553) (lf 14563942553)) (node (lf 1515577) (lf 139651667968076) (lf 1515577) (lf 1515577)) (node (lf 119311307530437) (lf 9372026976508780085344) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089199) (lf 7231970436092025864214) (lf 2089199) (lf 2089199))) (node (node (lf 10773096719422698307588) (lf 783720902088310828) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12819325103) (lf 8265105209906579554348) (lf 12819325103) (lf 12819325103)) (node (lf 123709622509781) (lf 7674485122781442850828) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986798647) (lf 7674593220167616217120) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1384601) (lf 3211543) (lf 7969840213335401267248) (lf 1384601)) (node (lf 103915460059277) (lf 1135019265209892940) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980291) (lf 9298140896832749518900) (lf 13758980291) (lf 13758980291)) (node (lf 15101321425) (lf 6936768483318561112078) (lf 15101321425) (lf 15101321425))) (node (node (lf 12013707411) (lf 3391829) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 119858445107246) (lf 3959857203) (lf 3959857203)) (node (lf 62127843418129) (lf 9298167931624653324364) (lf 62127843418129) (lf 62127843418129)) (node (lf 909411) (lf 990910675210141716) (lf 909411) (lf 909411))) (node (node (lf 119859250946194) (lf 3473791) (lf 119859250946194) (lf 119859250946194)) (node (lf 33539064487963) (lf 123159932829786) (lf 33539064487963) (lf 33539064487963)) (node (lf 9002984002601856041108) (lf 1130491477735243802) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175145137) (lf 7674737329858134196246) (lf 16175145137) (lf 16175145137))) (node (node (lf 56628540137507) (lf 1135001673023848492) (lf 56628540137507) (lf 56628540137507)) (node (lf 1515697) (lf 9372080991117006307372) (lf 1515697) (lf 1515697)) (node (lf 12765696388194831515674) (lf 7231844329804901122060) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072827) (lf 8191183119025716002848) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 155655) (lf 1711436586065756268) (lf 7674701306558673305632) (lf 155655)) (node (lf 96218610196643) (lf 918829990421299246) (lf 96218610196643) (lf 96218610196643)) (node (lf 5033746499) (lf 9297969756748374245422) (lf 5033746499) (lf 5033746499)) (node (lf 121510733439131) (lf 8560009903114404757516) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 1006739467) (lf 3522847) (lf 7969849220534656024624) (lf 1006739467)) (node (lf 103915460010125) (lf 1008922873824018516) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663115) (lf 1035926878395613236) (lf 1663115) (lf 1663115)) (node (lf 123709890961569) (lf 7010591488410552565774) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 12013756563) (lf 3424599) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 138550143057966) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461164236816) (lf 8855401042256591503444) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811051) (lf 6789095455934860443670) (lf 811051) (lf 811051))) (node (node (lf 2214813711) (lf 11543814188) (lf 2214813711) (lf 2214813711)) (node (lf 94905178115550791936065562) (lf 139652607492186) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48934106587159) (lf 828750299010629664) (lf 48934106587159) (lf 48934106587159)) (node (lf 958563) (lf 8191327228716233981974) (lf 958563) (lf 958563)))) (node (node (node (lf 1204363) (lf 14093884496544902398014) (lf 8191327234213792120864) (lf 1204363)) (node (lf 3825606697) (lf 1008905281503756340) (lf 3825606697) (lf 3825606697)) (node (lf 117111747322053) (lf 8043735274921919152174) (lf 117111747322053) (lf 117111747322053)) (node (lf 139103053717709) (lf 5903624714399380570126) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 9887797105876965343236) (lf 3359023) (lf 990899682509619256) (lf 9887797105876965343236)) (node (lf 91277957943850287122169894) (lf 117656804851798) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 112713566560397) (lf 1135024762163740726) (lf 112713566560397) (lf 112713566560397)) (node (lf 15637979301) (lf 8191327224318187470862) (lf 15637979301) (lf 15637979301))) (node (node (lf 3691175955) (lf 3490145) (lf 3691175955) (lf 3691175955)) (node (lf 103915996995749) (lf 14227767350) (lf 103915996995749) (lf 103915996995749)) (node (lf 5839167571) (lf 8855419057754612645974) (lf 5839167571) (lf 5839167571)) (node (lf 7584194637) (lf 8560009908611962896406) (lf 7584194637) (lf 7584194637))) (node (node (lf 6375530511) (lf 13691297868) (lf 6375530511) (lf 6375530511)) (node (lf 68723570860077) (lf 783720896786710572) (lf 68723570860077) (lf 68723570860077)) (node (lf 135804250415255) (lf 999900278990553144) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023603) (lf 8191147086930162090010) (lf 2023603) (lf 2023603)))) (node (node (node (lf 122887) (lf 139654890127584) (lf 6789194543922755797030) (lf 122887)) (node (lf 3959808043) (lf 123154362794038) (lf 3959808043) (lf 3959808043)) (node (lf 1646665) (lf 8855473078959908634670) (lf 1646665) (lf 1646665)) (node (lf 8523604059) (lf 990874390923231246) (lf 8523604059) (lf 8523604059))) (node (node (lf 783705509597364358) (lf 3473723) (lf 8191327250706466537534) (lf 783705509597364358)) (node (lf 8781442908838841073806) (lf 1135033558995271782) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898083468) (lf 9371909862027747311674) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 135805324288167) (lf 6493974571253223391252) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3825475609) (lf 3482023) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930775) (lf 12483231802) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698569875) (lf 8855446081551400173658) (lf 14698569875) (lf 14698569875)) (node (lf 8523751535) (lf 7969786155846221561878) (lf 8523751535) (lf 8523751535))) (node (node (lf 11208532131) (lf 1089656) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 9371783753541599313964) (lf 1564735) (lf 1564735)) (node (lf 66526426882133) (lf 1130525566220091472) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007221) (lf 8560289133987883630618) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1187975) (lf 3260685) (lf 8191327237512327004198) (lf 1187975)) (node (lf 33538393350157) (lf 1135009369605242938) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270277) (lf 954862085102796852) (lf 14564270277) (lf 14564270277)) (node (lf 1585320401457315920) (lf 7969714093854136991758) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10805715085) (lf 3227975) (lf 10805715085) (lf 10805715085)) (node (lf 16174686383) (lf 126455380754476) (lf 16174686383) (lf 16174686383)) (node (lf 16040845455) (lf 9372080998813587701818) (lf 16040845455) (lf 16040845455)) (node (lf 13282196226605859799080) (lf 990888684977258516) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 6107127827) (lf 3375485) (lf 6107127827) (lf 6107127827)) (node (lf 66524279119913) (lf 131955623329876) (lf 66524279119913) (lf 66524279119913)) (node (lf 134705007239381) (lf 1144052852273938552) (lf 134705007239381) (lf 134705007239381)) (node (lf 13577312605488510992464) (lf 8191201127926667378710) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 99517413499043) (lf 954857687928700972) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819341473) (lf 8265123224305089069100) (lf 12819341473) (lf 12819341473)) (node (lf 1008925627905638600) (lf 6789077436038792790028) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139654554501334) (lf 7010555469509138186272) (lf 139654554501334) (lf 139654554501334))))) (node (node (node (node (lf 286731) (lf 14020088513050675347516) (lf 8560145022098342395936) (lf 286731)) (node (lf 8486285992611741450374) (lf 1008901982968873006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161584323) (lf 963865983540707374) (lf 14161584323) (lf 14161584323)) (node (lf 9224371956933029675210) (lf 7674638245168773726220) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 9597722763) (lf 3277089) (lf 7969930285327948841008) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 116556286296069) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921869) (lf 1008908577555300406) (lf 44535388921869) (lf 44535388921869)) (node (lf 15101272273) (lf 7010609502809062080526) (lf 15101272273) (lf 15101272273))) (node (node (lf 10182836929063844724740) (lf 3277145) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482805) (lf 112162266251316) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 8265123246295321624660) (lf 15101206729) (lf 15101206729)) (node (lf 2056429) (lf 990876590483390486) (lf 2056429) (lf 2056429))) (node (node (lf 4228128791) (lf 11678048302) (lf 4228128791) (lf 4228128791)) (node (lf 103916399583387) (lf 138553498501216) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232641372183) (lf 1130525562998865952) (lf 52232641372183) (lf 52232641372183)) (node (lf 974931) (lf 6493974574551758274586) (lf 974931) (lf 974931)))) (node (node (node (lf 1597587) (lf 17114783967) (lf 8191147092427720228900) (lf 1597587)) (node (lf 11879653543) (lf 1080962875541815348) (lf 11879653543) (lf 11879653543)) (node (lf 7822338331541218279556) (lf 954858786567913518) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1135030266232520908) (lf 990873291411587086) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 112711552835723) (lf 3309873) (lf 999920075904106552) (lf 112711552835723)) (node (lf 97318524510375) (lf 1008926172358901850) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724033677) (lf 126451891093558) (lf 114912724033677) (lf 114912724033677)) (node (lf 129757942939812) (lf 5682272796012252938260) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 83573018345606) (lf 3424615) (lf 83573018345606) (lf 83573018345606)) (node (lf 134702591025317) (lf 15435874358) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107619411) (lf 8486511197877514797142) (lf 6107619411) (lf 6107619411)) (node (lf 7315497005) (lf 990882088041611286) (lf 7315497005) (lf 7315497005))) (node (node (lf 10551960982613441822734) (lf 14362402902) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1423205656064065580) (lf 9297942734051098345516) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 135804653068487) (lf 972881979761164350) (lf 135804653068487) (lf 135804653068487)) (node (lf 1126035163149123762) (lf 8191201130125690634266) (lf 1126035163149123762) (lf 1126035163149123762)))) (node (node (node (lf 1171591) (lf 3293443) (lf 8560081975002093977638) (lf 1171591)) (node (lf 11611234443) (lf 8926462006) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 1144009971320422446) (lf 7047028807) (lf 7047028807)) (node (lf 15101321431) (lf 6125012664882062114830) (lf 15101321431) (lf 15101321431))) (node (node (lf 3288473615) (lf 3277117) (lf 8560226106682844512324) (lf 3288473615)) (node (lf 1450033) (lf 138547391594616) (lf 1450033) (lf 1450033)) (node (lf 14966988999) (lf 9371927876426256826426) (lf 14966988999) (lf 14966988999)) (node (lf 1108016365787996326) (lf 7674566191972782178324) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 10805780631) (lf 3424627) (lf 10805780631) (lf 10805780631)) (node (lf 30239992635415) (lf 117661435084876) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972254741) (lf 9298194960918998990938) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523735087) (lf 7010591492808599076886) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013854883) (lf 16912523388) (lf 12013854883) (lf 12013854883)) (node (lf 4228341807) (lf 9371864818334892130348) (lf 4228341807) (lf 4228341807)) (node (lf 66526426865737) (lf 1130525566756962392) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147495) (lf 7010501426313609642016) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1187973) (lf 3178773) (lf 990893084902883376) (lf 1187973)) (node (lf 90673421184014633310388236) (lf 963882479369502796) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15638143177) (lf 8265105214304626065460) (lf 15638143177) (lf 15638143177)) (node (lf 123710025212121) (lf 6789140487533087719438) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 14027202705) (lf 3375437) (lf 14027202705) (lf 14027202705)) (node (lf 16174686381) (lf 139649520484396) (lf 16174686381) (lf 16174686381)) (node (lf 1071978771065159822) (lf 8265105227498765598796) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175145161) (lf 990893083023835156) (lf 16175145161) (lf 16175145161))) (node (node (lf 50031738707987) (lf 3473789) (lf 50031738707987) (lf 50031738707987)) (node (lf 11511308765289750265880) (lf 119861129461846) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 134704738771093) (lf 1130525562193559572) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194321) (lf 7969849206241004863510) (lf 16175194321) (lf 16175194321))) (node (node (lf 11611218085) (lf 1008900880973791239) (lf 11611218085) (lf 11611218085)) (node (lf 1564849) (lf 8486511174787770613804) (lf 1564849) (lf 1564849)) (node (lf 1008925627905540248) (lf 8191029985643268849676) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466033208) (lf 8191147090228696973344) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980484317) (lf 8191237162221244547104) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 95666438078510) (lf 1384489) (lf 1384489)) (node (lf 97926090784102505085681668) (lf 8264979110216524578862) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224371956382669815962) (lf 8191201122429109239820) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 10403045515) (lf 3260709) (lf 8560262124484747264048) (lf 10403045515)) (node (lf 8707709974640019669132) (lf 1144030862511161428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12248998395249496195084) (lf 981896874993221686) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8302034753247350751392) (lf 7969849201842958352398) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 99516071190675) (lf 3440987) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538930286629) (lf 123157382692916) (lf 33538930286629) (lf 33538930286629)) (node (lf 16174948497) (lf 8855446078252865290324) (lf 16174948497) (lf 16174948497)) (node (lf 1958091) (lf 6789122477532624715798) (lf 1958091) (lf 1958091))) (node (node (lf 6375858209) (lf 12080701492) (lf 6375858209) (lf 6375858209)) (node (lf 9224227824150620029098) (lf 138553901154406) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103367511432038389123694614) (lf 1130506872374657072) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 679987) (lf 7969714100451206758426) (lf 679987) (lf 679987)))) (node (node (node (lf 106501) (lf 17114587327) (lf 7010609514903689986084) (lf 106501)) (node (lf 12416524453) (lf 102263507337270) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 963865985822670894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690034775) (lf 6124994650483552600078) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 7527046280383705464964) (lf 3424567) (lf 990906279847919676) (lf 7527046280383705464964)) (node (lf 131404458762415) (lf 1135026961791287386) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306960629957) (lf 8265060181606887161914) (lf 130306960629957) (lf 130306960629957)) (node (lf 57731273252903) (lf 7010438369321756573716) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1253401) (lf 3359083) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 17046683702) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 8855473100950141190230) (lf 14430150867) (lf 14430150867)) (node (lf 2072813) (lf 6936723451720333836310) (lf 2072813) (lf 2072813))) (node (node (lf 1297089471455625232) (lf 15033171975) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103916399665325) (lf 8043591158634331406380) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076798002144061571270) (lf 1130517868833275972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131061) (lf 990896381961420826) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 139271) (lf 3178761) (lf 8560118003799113007142) (lf 139271)) (node (lf 12550758563) (lf 918836587625283642) (lf 12550758563) (lf 12550758563)) (node (lf 5973352521) (lf 7822338320538517733428) (lf 5973352521) (lf 5973352521)) (node (lf 17114587355) (lf 990876589946519566) (lf 17114587355) (lf 17114587355))) (node (node (lf 5435957261) (lf 3424579) (lf 8560262142076933308496) (lf 5435957261)) (node (lf 62125695688721) (lf 98967589650476) (lf 62125695688721) (lf 62125695688721)) (node (lf 14966988943) (lf 9371954898024021098554) (lf 14966988943) (lf 14966988943)) (node (lf 1908841) (lf 7010501419716539875348) (lf 1908841) (lf 1908841))) (node (node (lf 12416393365) (lf 3375481) (lf 12416393365) (lf 12416393365)) (node (lf 93696104703966975552176150) (lf 131955086458956) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544308434414017740820) (lf 9298194964217533874272) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114718439) (lf 8191183113528157863958) (lf 17114718439) (lf 17114718439))) (node (node (lf 29140078338083) (lf 17046741118) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823216672815) (lf 8486457131592242069548) (lf 69823216672815) (lf 69823216672815)) (node (lf 103972048106303450790821912) (lf 5903597691702104670220) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523800663) (lf 6494001599448057430048) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1253521) (lf 3293461) (lf 7231970450385677025328) (lf 1253521)) (node (lf 97318390292621) (lf 1080976069681348684) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996939) (lf 9298122882434240004148) (lf 5167996939) (lf 5167996939)) (node (lf 123710025179345) (lf 990883187016384526) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 5570224147) (lf 3244369) (lf 5570224147) (lf 5570224147)) (node (lf 8855234388183685070992) (lf 112161863598126) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53331750395977) (lf 981896877006602316) (lf 53331750395977) (lf 53331750395977)) (node (lf 893027) (lf 7674701299961603538964) (lf 893027) (lf 893027))) (node (node (lf 120409073868939) (lf 3383707) (lf 120409073868939) (lf 120409073868939)) (node (lf 101716906541208) (lf 14362280022) (lf 101716906541208) (lf 101716906541208)) (node (lf 9003002018649834406084) (lf 1130517865746268182) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175177905) (lf 7674728322658879438870) (lf 16175177905) (lf 16175177905))) (node (node (lf 1368103) (lf 1080958476085460999) (lf 1368103) (lf 1368103)) (node (lf 1548465) (lf 1080958476622889004) (lf 1548465) (lf 1548465)) (node (lf 12765696389844703002698) (lf 8191048000041778364428) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1040507) (lf 7674674284960909033504) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1597573) (lf 9335178535360133824700) (lf 990906277968871456) (lf 1597573)) (node (lf 7046766631) (lf 918833288956182580) (lf 7046766631) (lf 7046766631)) (node (lf 13490495683) (lf 8043699246124900122670) (lf 13490495683) (lf 13490495683)) (node (lf 121510733455565) (lf 990910674673270796) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 13624369291) (lf 3326247) (lf 990895284463042616) (lf 13624369291)) (node (lf 26941189316623) (lf 1035945571099918422) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082885) (lf 1008922871206674486) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906709701) (lf 8191237152325639897102) (lf 15906709701) (lf 15906709701))) (node (node (lf 954846693886673028) (lf 3318163) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93091568025198314593337380) (lf 138550545711156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353737) (lf 1080980466855444564) (lf 132506252353737) (lf 132506252353737)) (node (lf 1663147) (lf 7674566193072293806102) (lf 1663147) (lf 1663147))) (node (node (lf 4228079631) (lf 1105974) (lf 4228079631) (lf 4228079631)) (node (lf 9224227823600260169882) (lf 139654083887216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135804653084887) (lf 882806688678707256) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007251) (lf 6494001596149522546714) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1155205) (lf 2089185) (lf 990896382632509476) (lf 1155205)) (node (lf 8560118009301034123428) (lf 116557292929078) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503777987) (lf 981880384332185646) (lf 15503777987) (lf 15503777987)) (node (lf 6510338135) (lf 7010438366023221690382) (lf 6510338135) (lf 6510338135))) (node (node (lf 3154255887) (lf 3309881) (lf 7969930293024530235454) (lf 3154255887)) (node (lf 105015105872015) (lf 1135030260326170720) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 8855392020763685584954) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 135805726957799) (lf 5903651739295679725588) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5972893719) (lf 3375473) (lf 5972893719) (lf 5972893719)) (node (lf 34638441930803) (lf 119859250413626) (lf 34638441930803) (lf 34638441930803)) (node (lf 14698602707) (lf 9372026971011221946454) (lf 14698602707) (lf 14698602707)) (node (lf 16980484269) (lf 6789194535126662774806) (lf 16980484269) (lf 16980484269))) (node (node (lf 2617548835) (lf 16107217008) (lf 2617548835) (lf 2617548835)) (node (lf 16980091061) (lf 954857684640120876) (lf 16980091061) (lf 16980091061)) (node (lf 9076798002144061472918) (lf 972891875365814352) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072821) (lf 8191291202118238208026) (lf 2072821) (lf 2072821)))) (node (node (node (lf 598041) (lf 3293449) (lf 990896382766727206) (lf 598041)) (node (lf 26941055131661) (lf 1080966174076698682) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399367) (lf 8855355988668131672116) (lf 14027399367) (lf 14027399367)) (node (lf 53332690018385) (lf 6936696425724523053070) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9731956877) (lf 3293509) (lf 9731956877) (lf 9731956877)) (node (lf 11216124826914795094032) (lf 116559775957036) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14966939791) (lf 1080966173204283450) (lf 14966939791) (lf 14966939791)) (node (lf 66527500754985) (lf 7010510426915794632724) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14564139161) (lf 3473785) (lf 14564139161) (lf 14564139161)) (node (lf 31339772813353) (lf 117661971955796) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311307530389) (lf 1144037459111116896) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114718383) (lf 7305757412386998288406) (lf 17114718383) (lf 17114718383))) (node (node (lf 10773132748219717271556) (lf 810742499852582956) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17114325179) (lf 8486466138791496826924) (lf 17114325179) (lf 17114325179)) (node (lf 119311441764553) (lf 8190993956846249820172) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986667575) (lf 990883188224344096) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1646745) (lf 3277079) (lf 990895283926171696) (lf 1646745)) (node (lf 103915728511141) (lf 1135019265344110668) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698520779) (lf 8486511179185817124916) (lf 14698520779) (lf 14698520779)) (node (lf 123710025113761) (lf 7010555459613533536270) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 14161191059) (lf 3424597) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 123156980039726) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192777) (lf 8855473095452583051340) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007727) (lf 8191327227616722354196) (lf 1007727) (lf 1007727))) (node (node (lf 119859250946186) (lf 3506559) (lf 119859250946186) (lf 119859250946186)) (node (lf 33539064422427) (lf 126458467762266) (lf 33539064422427) (lf 33539064422427)) (node (lf 9003002017000365523092) (lf 1130507970409906202) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132506789224625) (lf 8191246163922941165590) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 56628540203047) (lf 1144008871808172039) (lf 56628540203047) (lf 56628540203047)) (node (lf 1515681) (lf 810743594062610478) (lf 1515681) (lf 1515681)) (node (lf 104576584825607806998102042) (lf 7305631306099873546252) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089211) (lf 8560118000500578123808) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 286727) (lf 14020088513050675347516) (lf 7969849211738563002400) (lf 286727)) (node (lf 127005338443943) (lf 954858787440328750) (lf 127005338443943) (lf 127005338443943)) (node (lf 97322144410151951708749891) (lf 837765192095285294) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 121510733373595) (lf 8191093036038052151308) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1812045835) (lf 3178785) (lf 990896383437815856) (lf 1812045835)) (node (lf 130304812884133) (lf 1035944471454072916) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698504387) (lf 9298194940028278063156) (lf 14698504387) (lf 14698504387)) (node (lf 15101305041) (lf 990893082621181966) (lf 15101305041) (lf 15101305041))) (node (node (lf 14161240211) (lf 3490135) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 139649654702126) (lf 12550824099) (lf 12550824099)) (node (lf 15101206733) (lf 963886876543598676) (lf 15101206733) (lf 15101206733)) (node (lf 614443) (lf 6936669408524805292054) (lf 614443) (lf 614443))) (node (node (lf 4228128795) (lf 11543085063) (lf 4228128795) (lf 4228128795)) (node (lf 94905178124557991190806554) (lf 126458870415456) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232775721031) (lf 1130507970812559392) (lf 52232775721031) (lf 52232775721031)) (node (lf 958547) (lf 8560262110191096102934) (lf 958547) (lf 958547)))) (node (node (node (lf 1335435) (lf 14093884496544365527102) (lf 999920074293493792) (lf 1335435)) (node (lf 7046832169) (lf 1008905279020367879) (lf 7046832169) (lf 7046832169)) (node (lf 13758963909) (lf 8265096203806836424750) (lf 13758963909) (lf 13758963909)) (node (lf 9298167940976811344076) (lf 6124985643284297842702) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 81000834017446539126980612) (lf 3440943) (lf 8191291218610912624696) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 1135024762768031830) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793849485) (lf 1008926169741606966) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906414757) (lf 8560262105793049591822) (lf 15906414757) (lf 15906414757))) (node (node (lf 5838921751) (lf 3514795) (lf 5838921751) (lf 5838921751)) (node (lf 103915996995733) (lf 14362001462) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107603027) (lf 981902374564741206) (lf 6107603027) (lf 6107603027)) (node (lf 7584194605) (lf 6789140491931134230550) (lf 7584194605) (lf 7584194605))) (node (node (lf 6375858199) (lf 13691314252) (lf 6375858199) (lf 6375858199)) (node (lf 68723570810925) (lf 6862972516317008347180) (lf 68723570810925) (lf 68723570810925)) (node (lf 122609976631495) (lf 1130525564609478712) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 7010591495007622332442) (lf 2056403) (lf 2056403)))) (node (node (node (lf 188423) (lf 3162371) (lf 6936768496512700645414) (lf 188423)) (node (lf 11745468587) (lf 126452763508790) (lf 11745468587) (lf 11745468587)) (node (lf 4899528773) (lf 9298194936729743179822) (lf 4899528773) (lf 4899528773)) (node (lf 8523604055) (lf 8191029986742780477454) (lf 8523604055) (lf 8523604055))) (node (node (lf 1187857) (lf 3506491) (lf 8560262132181328658494) (lf 1187857)) (node (lf 8781505959783715651726) (lf 1135039056419192944) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027415751) (lf 8265123232001670463546) (lf 14027415751) (lf 14027415751)) (node (lf 128108608413863) (lf 6789122476433113088020) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5972959257) (lf 3506545) (lf 5972959257) (lf 5972959257)) (node (lf 31339772698647) (lf 138550948364346) (lf 31339772698647) (lf 31339772698647)) (node (lf 8043744303020015894674) (lf 9298167939321234718810) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584210991) (lf 990888685111476246) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476967587) (lf 983047) (lf 11476967587) (lf 11476967587)) (node (lf 34638576148527) (lf 8265060173910305767468) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526963769431) (lf 120960775381080) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443416757) (lf 6493992592248802672672) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1253511) (lf 3293453) (lf 999920074696146982) (lf 1253511)) (node (lf 33538124849165) (lf 1135009369739460666) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012101) (lf 9298113875234985246772) (lf 15638012101) (lf 15638012101)) (node (lf 1585320401457315872) (lf 990879888481452046) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 11879456909) (lf 3260743) (lf 11879456909) (lf 11879456909)) (node (lf 11879686313) (lf 131952938975276) (lf 11879686313) (lf 11879686313)) (node (lf 1071978771065159878) (lf 7896161338824648720460) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175145191) (lf 8191147083631627206676) (lf 16175145191) (lf 16175145191))) (node (node (lf 3959644171) (lf 3391869) (lf 3959644171) (lf 3959644171)) (node (lf 66524279119897) (lf 14228062292) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510599237781) (lf 1130525561656688652) (lf 121510599237781) (lf 121510599237781)) (node (lf 13577312605488510992432) (lf 8560136009401529499670) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11611185315) (lf 963864887183458348) (lf 11611185315) (lf 11611185315)) (node (lf 1564861) (lf 981879284820557868) (lf 1564861) (lf 1564861)) (node (lf 8265118743802991411352) (lf 6936651388628737638412) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 66527500640313) (lf 7674638256163890004000) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 548875) (lf 16980549869) (lf 7674728328156437577760) (lf 548875)) (node (lf 1035920284480454790) (lf 1008901983103090734) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14161600707) (lf 981880382318624814) (lf 14161600707) (lf 14161600707)) (node (lf 9224371956933029675162) (lf 8191147079233580695564) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 10403029131) (lf 3424547) (lf 990906279042613296) (lf 10403029131)) (node (lf 8707709976289488486564) (lf 116557159006292) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 1144016568389681206) (lf 42336231399437) (lf 42336231399437)) (node (lf 123709622460577) (lf 990895281644470286) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10182981044251920580612) (lf 3342681) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33538930286643) (lf 116560312827956) (lf 33538930286643) (lf 33538930286643)) (node (lf 16174948553) (lf 8486484175180238897236) (lf 16174948553) (lf 16174948553)) (node (lf 1941707) (lf 8191048005539336503318) (lf 1941707) (lf 1941707))) (node (node (lf 6375612439) (lf 12080021509) (lf 6375612439) (lf 6375612439)) (node (lf 105015911276699) (lf 139653010145376) (lf 105015911276699) (lf 105015911276699)) (node (lf 103367511432038939215151174) (lf 972867686110003236) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974899) (lf 6936696432321592819738) (lf 974899) (lf 974899)))) (node (node (node (lf 1597603) (lf 17114783935) (lf 7010591500505180471332) (lf 1597603)) (node (lf 12416524455) (lf 98964972961844) (lf 12416524455) (lf 12416524455)) (node (lf 1630279) (lf 8043744282121173909550) (lf 1630279) (lf 1630279)) (node (lf 1135028616763703500) (lf 8191020979543525720078) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 112711552868493) (lf 3424565) (lf 7674701321951836094524) (lf 112711552868493)) (node (lf 97318524510351) (lf 1080983766262743130) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960662733) (lf 138546787582006) (lf 130306960662733) (lf 130306960662733)) (node (lf 134155989450916) (lf 5903633724897170210836) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 963853893275631750) (lf 3457383) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 134702591025301) (lf 16107044918) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839151171) (lf 8855446079352376918102) (lf 5839151171) (lf 5839151171)) (node (lf 1974509) (lf 8191093041535610290198) (lf 1974509) (lf 1974509))) (node (node (lf 1318945) (lf 14630838362) (lf 1318945) (lf 1318945)) (node (lf 12685107381) (lf 9371729710346070769708) (lf 12685107381) (lf 12685107381)) (node (lf 122609976533143) (lf 1130522266477199422) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 7305766421785276301338) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1237127) (lf 3416479) (lf 7010591501604692099110) (lf 1237127)) (node (lf 11745452195) (lf 9060679734) (lf 11745452195) (lf 11745452195)) (node (lf 5436416069) (lf 8264979113515059462196) (lf 5436416069) (lf 5436416069)) (node (lf 17114603743) (lf 6493947546356924235790) (lf 17114603743) (lf 17114603743))) (node (node (lf 5435957263) (lf 3309885) (lf 8560262135479863541828) (lf 5435957263)) (node (lf 26941189365777) (lf 138546787581959) (lf 26941189365777) (lf 26941189365777)) (node (lf 16040730823) (lf 8486511182484352008250) (lf 16040730823) (lf 16040730823)) (node (lf 1071984270166769830) (lf 990879888884105236) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 12416393367) (lf 3506547) (lf 12416393367) (lf 12416393367)) (node (lf 34638307581975) (lf 119860458373196) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327403610133) (lf 9298239996915272777818) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194343) (lf 7674674279463350894614) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013887651) (lf 16912449543) (lf 12013887651) (lf 12013887651)) (node (lf 69823216705583) (lf 7896161321232462676012) (lf 69823216705583) (lf 69823216705583)) (node (lf 66526426865689) (lf 138003609256030) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121147479) (lf 7674584212968361459744) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1253509) (lf 3195157) (lf 8191183127821809025072) (lf 1253509)) (node (lf 90673421238059478307651596) (lf 963882479503720524) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 8486466143189543338036) (lf 1663051) (lf 1663051)) (node (lf 123710025212113) (lf 7010501416418004992014) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1204243) (lf 3440973) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 98967723868206) (lf 132503030833297) (lf 132503030833297)) (node (lf 1071978771065127054) (lf 963882478497087564) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175145129) (lf 7010609506107596963860) (lf 16175145129) (lf 16175145129))) (node (node (lf 50031738707979) (lf 3506557) (lf 50031738707979) (lf 50031738707979)) (node (lf 11511308765289616048152) (lf 123159664394326) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 134705007206597) (lf 1130488178931875862) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175194289) (lf 990896381692985366) (lf 16175194289) (lf 16175194289))) (node (node (lf 12148088997) (lf 1008900883591462956) (lf 12148088997) (lf 12148088997)) (node (lf 1564833) (lf 8855446056262632734764) (lf 1564833) (lf 1564833)) (node (lf 1008925627771322520) (lf 5903651734897633214476) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 13872496543862660726840) (lf 8560081971703559094304) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 1138821) (lf 16980484285) (lf 8560172043696106668064) (lf 1138821)) (node (lf 2751782949) (lf 1135002772535476270) (lf 2751782949) (lf 2751782949)) (node (lf 11953832472922519257092) (lf 9297996778346138517550) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123709890978005) (lf 8191210129628363997196) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 11476787339) (lf 3309861) (lf 999920075367235632) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 981902375437156438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124497688531386380) (lf 1035940071326974006) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 843875) (lf 990896381156114446) (lf 843875) (lf 843875))) (node (node (lf 117110136283283) (lf 3473755) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538930286613) (lf 126455917625396) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178579145) (lf 9298167936022699835476) (lf 132505178579145) (lf 132505178579145)) (node (lf 1958059) (lf 6936696430122569564182) (lf 1958059) (lf 1958059))) (node (node (lf 1812127759) (lf 442373) (lf 1812127759) (lf 1812127759)) (node (lf 9224227824150620029082) (lf 139653412798566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610110882003) (lf 855780692867924016) (lf 122610110882003) (lf 122610110882003)) (node (lf 111830139851395718072385586) (lf 990879889286758426) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 172037) (lf 9408965512754617893054) (lf 7674692301558441803812) (lf 172037)) (node (lf 15637749925) (lf 102263641554998) (lf 15637749925) (lf 15637749925)) (node (lf 12027736550504451858438) (lf 9298122879135705120814) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 69825498701915) (lf 6493929531958414721038) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 918828891447050372) (lf 3473719) (lf 990910677894496316) (lf 918828891447050372)) (node (lf 131403519221903) (lf 1035951068658057312) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 8855355991966666555450) (lf 121509793800333) (lf 121509793800333)) (node (lf 108203214782563847118798918) (lf 7674521155976508391444) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1677910037) (lf 3391851) (lf 1677910037) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 112162668904506) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698586323) (lf 9298194958719975735382) (lf 14698586323) (lf 14698586323)) (node (lf 1941709) (lf 7010510428015306260502) (lf 1941709) (lf 1941709))) (node (node (lf 15100813457) (lf 15033491552) (lf 15100813457) (lf 15100813457)) (node (lf 139100906021045) (lf 8264952087519248678956) (lf 139100906021045) (lf 139100906021045)) (node (lf 8191327264458147414166) (lf 1130525565414785092) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566549) (lf 8191210137324945391642) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 335879) (lf 3211529) (lf 7010609516003201613862) (lf 335879)) (node (lf 12550758539) (lf 954865384510095418) (lf 12550758539) (lf 12550758539)) (node (lf 7047094345) (lf 7896125296833490157620) (lf 7047094345) (lf 7047094345)) (node (lf 17114587351) (lf 8191048001141289992206) (lf 17114587351) (lf 17114587351))) (node (node (lf 3288604689) (lf 3178821) (lf 999920077514719312) (lf 3288604689)) (node (lf 62125695672337) (lf 11543167020) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040730767) (lf 8855473085556978401338) (lf 16040730767) (lf 16040730767)) (node (lf 66528037642343) (lf 7674584206371291693076) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14563877013) (lf 3408249) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730989123407757334) (lf 13691191372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308436063486509076) (lf 1080987063925211232) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1958119) (lf 8560117995003019984918) (lf 1958119) (lf 1958119))) (node (node (lf 29140078370853) (lf 17046683655) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341879) (lf 954857687056285740) (lf 8523341879) (lf 8523341879)) (node (lf 103972048137830297584074776) (lf 6493893502061884063756) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800631) (lf 6789149504627947126816) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1384593) (lf 3326229) (lf 7305757426680649449520) (lf 1384593)) (node (lf 103915460059301) (lf 112158239719429) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107521091) (lf 8265123228703135580212) (lf 6107521091) (lf 6107521091)) (node (lf 15101321433) (lf 8191102044336818536462) (lf 15101321433) (lf 15101321433))) (node (node (lf 10134659219) (lf 3342673) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 116559910174766) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 8486511192379956658252) (lf 62128917192781) (lf 62128917192781)) (node (lf 893003) (lf 990896381558767636) (lf 893003) (lf 893003))) (node (node (lf 102264984453258) (lf 3408255) (lf 102264984453258) (lf 102264984453258)) (node (lf 1531963) (lf 138552827412566) (lf 1531963) (lf 1531963)) (node (lf 8117540287063797563540) (lf 972859989528608790) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057660081) (lf 990899680227917846) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 30239724216359) (lf 94566926450732) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548449) (lf 9298239971626505338924) (lf 1548449) (lf 1548449)) (node (lf 12765696389844703002650) (lf 6493974566855176880140) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1007707) (lf 7969822190140798730272) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 1138823) (lf 2089087) (lf 8191291205416773091360) (lf 1138823)) (node (lf 3288670245) (lf 954862085975212084) (lf 3288670245) (lf 3288670245)) (node (lf 117111747289283) (lf 8265060175009817395246) (lf 117111747289283) (lf 117111747289283)) (node (lf 139103053766869) (lf 999920072951316492) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 7453250302387237781643) (lf 3391789) (lf 7674701319752812838968) (lf 7453250302387237781643)) (node (lf 34637904994319) (lf 1080981567239487574) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301387) (lf 116556286296118) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906709669) (lf 7969930266636251168782) (lf 15906709669) (lf 15906709669))) (node (node (lf 954862087049461892) (lf 3375457) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93091568025198314593337364) (lf 139650057355316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353681) (lf 9298239993616737894484) (lf 132506252353681) (lf 132506252353681)) (node (lf 1126030764565676202) (lf 7969714098252183502870) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 6375563279) (lf 12482723845) (lf 6375563279) (lf 6375563279)) (node (lf 1548349) (lf 16912449656) (lf 1548349) (lf 1548349)) (node (lf 122610110881943) (lf 936849884207251512) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007219) (lf 7010510430214329516058) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1220741) (lf 2072817) (lf 8191210142822503530532) (lf 1220741)) (node (lf 1400875) (lf 117656670355510) (lf 1400875) (lf 1400875)) (node (lf 127008023044291) (lf 8486511175887282241582) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523620447) (lf 7231799294908138962958) (lf 8523620447) (lf 8523620447))) (node (node (lf 9961448974183116652550) (lf 3359035) (lf 990906279982137406) (lf 9961448974183116652550)) (node (lf 131404458745999) (lf 1135030260460388448) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707800064226900869260) (lf 8265105217603160948794) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407277777095) (lf 7674539170375017906196) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214797333) (lf 3408241) (lf 2214797333) (lf 2214797333)) (node (lf 31339772796967) (lf 123157785346106) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134467) (lf 1135024762164019286) (lf 14430134467) (lf 14430134467)) (node (lf 15906480301) (lf 6936768487716607623190) (lf 15906480301) (lf 15906480301))) (node (node (lf 2886000675) (lf 16107044871) (lf 2886000675) (lf 2886000675)) (node (lf 16980091053) (lf 963864884029079596) (lf 16980091053) (lf 16980091053)) (node (lf 9076798001593970114710) (lf 1130522267685158992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549845) (lf 990910675612794906) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 598057) (lf 3326217) (lf 8191210143922015158310) (lf 598057)) (node (lf 24741897609229) (lf 1080966174210916410) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270279) (lf 8043735278220454035508) (lf 14564270279) (lf 14564270279)) (node (lf 53332690018337) (lf 7010483402019495477262) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 10805715087) (lf 3342661) (lf 10805715087) (lf 10805715087)) (node (lf 11879702701) (lf 117659287601196) (lf 11879702701) (lf 11879702701)) (node (lf 16040845511) (lf 9298239979323086733370) (lf 16040845511) (lf 16040845511)) (node (lf 66528037642313) (lf 990883187419037716) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7969822190145161576596) (lf 3506553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279136309) (lf 119860995244116) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510330785989) (lf 9372081019704308629600) (lf 121510330785989) (lf 121510330785989)) (node (lf 1958063) (lf 7674692293861860409366) (lf 1958063) (lf 1958063))) (node (node (lf 95119098552483) (lf 94566925910060) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325167) (lf 8855401020266358947884) (lf 17114325167) (lf 17114325167)) (node (lf 119311441764505) (lf 7231790286609372577804) (lf 119311441764505) (lf 119311441764505)) (node (lf 17114783975) (lf 8560036935707285307424) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1646761) (lf 3162395) (lf 8191201142220318539824) (lf 1646761)) (node (lf 130304007577765) (lf 963886877416013908) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 8855446060660679245876) (lf 13758980235) (lf 13758980235)) (node (lf 15101321377) (lf 7674638246268285353998) (lf 15101321377) (lf 15101321377))) (node (node (lf 10403111059) (lf 3490133) (lf 10403111059) (lf 10403111059)) (node (lf 3959840787) (lf 126455514972206) (lf 3959840787) (lf 3959840787)) (node (lf 62128917192721) (lf 1035940072535146572) (lf 62128917192721) (lf 62128917192721)) (node (lf 909387) (lf 999920073488187412) (lf 909387) (lf 909387))) (node (node (lf 981886983751221386) (lf 3539327) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124558541550665770) (lf 131956025983066) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9003002018649834291348) (lf 1130517866014703642) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16174948529) (lf 990906277297782806) (lf 16174948529) (lf 16174948529))) (node (node (lf 88859811084653856798556166) (lf 810743599364210734) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1450145) (lf 7822230230848925761582) (lf 1450145) (lf 1450145)) (node (lf 122610379350227) (lf 7674566187574735667212) (lf 122610379350227) (lf 122610379350227)) (node (lf 2056411) (lf 7010609512704666730528) (lf 2056411) (lf 2056411)))))))
set_option maxRecDepth 524288 in
private def p42086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0c46485fc8aff120c8c545778aee1e742bf52298ffe18443078715245148ee309871f0a8a150c1268249006148e61848307237d48de3fb82fd02d6446c2fb88c99192234c48d52358ff20f2c8f4521d8fba4872482c95b1209437629b90dca3931d1432087d5239148ce46988c8a4630b7c161522f85be0b1a497c945125d46663fc83cb233125ce3fc82fd07920dfa411c973117e1fd4411878f06fd48b63ea8647104148ae89a8964a4531e8c41b522788e6488a912c52d0c6a17d2911c7f902d618e42fc52218fa61d24410521f89061c7a90ec12706b146de49291b6a4371d7c38f52198856130a90bc1271edd485628484eaa42711e425d521188ce0202907c47d0a6e187430950e3900243841cd90e3060e0c248e2487f92c221fa906c33b00c14386400871d04aa095c870520b911622e64a988b8a41308dc37848bd923a22f2903c52d0b2148160cb82aa90a71d1442949398e8a2082384c9390e11480e39992018906476a8ffc7530585470640087ab060e0c248e08614a3fb150c01849678f6e3192427c84f12cd46b63fb84730e5246b28fdc80104a20f6c1cc51f984a21c7a8fbc80104a20f843ae88370f4a0e728fac42b0975214e3fb892510a646da8ecd1d9120947ce3cf87ab0af14626400825107c21d741ca87a5106d24462e0857890a7244441088530f0646228f8c975122146de3fb85f90bee1bfc8db512d900205d4244912d23dd209e3fa8826a3df200412b8175073547b603c807d037147ae3a89164a3d31f5c41249258fe625cc4bb8853109e259448991e890a3214449251e98bf217dc37b87871009479e07f8178a3cb03fc09951e38e8a45028f0c81f1089477e2e18590a39b0d6c16684008bd31cac8e688208bcb179403e85e88a7314e429d80308b7b20041ee88368b6f16f43d185b6a3bb1d343fa87d707aa208a8edc7510e3d47664ad8978a3af12142408030a3ab1fd4402919f23a71fd43e9874910451aee34b86baa3a31d5c22087e30da5473e23c91aea39b467c40551cb846208ac35551c9a1e2208249ac853126a1c22876c79f21da451c11886aa9233214448c51c792d2244a8e2c4892381470e04e81732383121c01851bf88fe11ec01851bd904244be8978912a37700b40bc51b9925a25e28dbc78d104123c64a288f0a36b1d9c8d9c96712d224fa8d8d0e712792296393919d0ece22944ba893ca35f1cfc8b251ad92ee213c489897310a6259440287870be946ae3a291a98fea208a8d3c7bd0e6a1aaa8d2c251058d468e39c9164a3430b443b4519fa30225ca496c95b1259467612082d10549466e38b871307660e5249bc9370e11466617e837ea32f091417e8386a32b0544096519392ca4646391918f8fe620128c6c70b230d462e29e860c90431fd4410518992ca20128c3c7bd0d554616488897511d9460e488918192ea2592454c945115145fe1058759041d45f6028820b0eb2451a42dc03d22f2046a1b6c36d00c222ec19dc93b10b50cc6198879f067545ee29e860ea2f303f407d87aca2ef0c041ca51758f4a1eac2da45978b2e16743d65173a2e63f841148feea2e708941138ffca2e300fc0aa8080a2df1b1c23085aca2db1f1419a5169874a4402810d169202e113c810516b839609628b4c45708a6403a8b3c4d922ce110c26684090975459e22d845d09754596400824b0e3d458e3ab916188f21c7a2d6c0510b59457e07c811aa2bb08941b4515b82ee05e41c8860b0e3d456607c81550235455e123873f22ab11f438f45ad841e00bc22145a78b5a169c3d651538ef214828a8c05308c202028a7c7fd0fbe1eb28a6c0f90656046a8a5c0b101661cfc147514987d60fec7f240b1807a02c2470c05111c1451e115914687f30fa41fc83f120e5451e02881c5041d4516028822f11c3083c00d8080918325844704881870e06b446089691101203642989651019450e3f988bf118e214c4288965123217dc2fc87870dee20328a0c7f50fae0f5c414513f88d6020289ed13d101a259442988bf12920dfc3828796a27b1bd437c879706fe44ee4a6895b118544e629b861722231ffc3259110a26f14942e1858ea26b25d445f51338fea0bf43eb8387220a208a898d1190cc944be4278976a25b1eac30a50dfa1be1852895c80104960ec41cc51298fea2304463884f10a225dc48c88210dfe17e2893c73d077e0a4a892c7f5079e1d341228827220a0e0a891c301067144862e18664a23f1ffc23e8612a1eb1ffc87a511d8ff61cec23e881d0f3a184a88dc16b070d4466873891e8357049c0d5511790161be41bf5115884200c2889c7ff0a7a1944888c4830c19443e3ff853d0ca2120c30a510d83e2442e21586b0a2131ee439583a7100d441e3fa9106a2031fd48805107904a209c3c186f3100d4406880885312ca20243c18789104a0e04882c977220725a446051018fea22fc4b983810f1e209287fc2fb06fd43f623386f0a1f71fd4488891310a6213c4b28977100a1bcc41050f982d609142fb8795070d43de3fa882512ee213c48984730e5a43cc3c885f4a1eb120c29e8614a1e71fd43a68241104643c63848977126f25a449b50ef8f621ca440350ed860e083a875c7f70a4e17d2874c7f702d60e0a873c97512e543963df881ca1c7184c3d5839aa1c3184c86fc5430a8a00c286ec61f0c19) (q (ReplayFast.packedGroup 6 0x8ec37852cf8f62172c40289570fd94b360aa811aa59709441ca52c98e6e4a8a963c42b0af622b68bc811a85bb215c45682dca58b07c419952c392ee471c8cb52c1a306201a95fc72b100d4af6114821b12b54aee29b861d085615d2402d1c7109e201295cc7c30d514ade3de86a8a56b188c21585350bb61f0c2ba51f58a0e11e439b862323e94ace39b91f4a563141c23c84e6a55f11cc4a152ad8c3a4aae29b860ca5530bec1c352a78e52463a952c7370f864a8e21586a8a5431ec494fc72925164a768c1918ea53703ac0dc52998b3617b2947c8510cc94a2e296928388e617d2940c6d5085e1ada938c6190c190b9e17582e7010149be07f812ca4cb1cac8ea52578f66493e2e587e8a4831ca48ea523b8b6e16d42a0812ca46f171c3f45225848a0e1a8f4c2390de113a638a84e8a3931024221519d8b8a1fa28cbc47321d5462e940862ca3031fd4927516790024a2a8a6c7ff2475452e3fc918aa2931fd48e445e98fe617a2440c7f9110143e61e690f8a27b1fcc89e51178fe6445a874c24321d144ce0269298a237007c92b50ff879248da402c7f31009229616888a490b7054c42d50df8ffe437a876c03d229525d6029916692d31fe488d4963879644ca4b0c7f52505256e34b928e92b31fe487f49538d2e49924a8c73324e1253e399926e92931fd48c049458ff249024a1c7f7244924ee02890ec92671d1c8ce4931878e465a494c7f523d1249e1fe9148923b05548a6410d806e043235bc6970d6d076e01c81da83bb00e40ee41d98072076220bc03b082d105601d8414883300ec20c40a7806a029a051c0350145029601a80a4815300d40544129808e04a2088c037022102fe02280be83ff01240ff420180920802089c0370225106e01d841a84070124101410f806e043a219c04b086510d602584348863012c2184437809610da412c7f510491ae634b86b8913f25a444f48fb92d223ea42ec97510b924064ba892891cf25d448048b192ea22c200ac93b0029236e49d88da912b24ec44a486592762192472c93b11cd21c64a9887091a7254c47248a391a6228a442c8d31109241e493890691ff249c47f48f3924e23ca441c92711051c264a28708922725144a1440792b6101a0e1c95b038523f64ad8958915f256c45748df92b623f2468c8d111bd243e468893291ef234448748eb91a223da46cc8d111d5235648e8930919f247446748ad923a22b244dc91d1135225e48e88969093258c424489992c62362423c961108d223e4b088988f2f25443cb485f929e1e5a42ec9490f2d101e46a84068387223c0e1406190be018242bc85d00c1215642b806090972154030401590960052426c84d002921264248014870719141e8816b07021e543fa83830e0e1e3c380882912ee25a448985fc86ff1fe41bf43878ff20e1a1c0c7f907010e163fc838490171fcc40550ef8fe643ba414c7f5105117e63fb85f88bfb1fdc2fe45f58fee17d22fbc7f70bed17ee3fb85faa32b013c8ca527d8a1249f22bfc7ff0afd48fe123923ea2fb08ac8be517f80a245fa872c7fb21c9479602791e4a2f71ffc8bd5177900245da8acc03f22b145be118916ea2bf00fc8af420b80a2082a106c0510419083e028820e84270144109444380a6110a41bc7fd106d084602882108c231ffc308460f8ffe183a1cec801073918563ff86148c1b1ffc30646138ffe184a86ec7ff21b94476310911c816f00f405b40b3807a02ca08fc03f023d047601f811c823700fc08d412f809e04ba099c04f026504c60278130818b013406240b5807a02d205cc03d017104b6027812c824300fc09041f3808207ca216c04308590e564008394872f20041cb439990020e621cdc801073544263f99108903b1fec40e528d8fe64a32907c7ff241d43a61d2816b228643a2941c3d90c8e4a0a423c84700294a66062809701321c7a94bc60302f54a5612b82550f5a4a4e29f854100614a468239069068e3cfa947c7490d714a363fb87f919954a2e23e861525130e4438f52878c7e19146a3528580a616da941c74b0fa620a2623c74d0e92311a92bc029090a495a940c4b70c5649fe29a857aa4fb1d4493dc47909d949e67cb8f21032e399a93bc01f004205e2406c7f31019238647082c2a4eb1a5c3a587db03fa1ae2939c03d00820e7c938924b14360e9c4f0527185da0a5a411c7f31045201e3f98806a4df0bb41258290916b049c4ad88b506a522864a288a090131fcc40450ff848a43fa8c0c52d0c8217da411c8072302208a45fc6411041203640688bea4db16643d6526b8ff209141e3837ea4d322a4462513ba2761e5a92dd25b00c1499e3a786cca4cb1d2435b485992a621640305245a48a0182931c14f010121e64b08878a4c30d344a5c96912961e5a92fc90910df258c4374bb997720e8c5e2525d80c2028c92dc86110ad496644581b4a4af110c278451f8a3e020292ac35324a725e4928c95b116925364ad894d0f2d242e4a9890a90d72584435524f8fa61d2427684eb0c6610bc41491b90d6d493649788c490c3258c430436d868e0db2925c3a507462772924c0eb0101491e20985508677018419d890ca48b21644a988f49127254c449417d81c602020bdc17d004a05ea921c2f305e20202920c243074a0e0a91fc2e1247b1d4c1634805a1d61edc37b8804a317) (ReplayFast.packedGroup 6 0x209c41287010f1e0e1a9fdc3d927f54ff61d18958a7f71d3441353f987624cfa9fbc7b710114fd62f8883925452136467884ca7e71f344a653f1879a09144b453ef87462c629f6c3cd048a246c9198968a7d7091c14953e9848e0b1a9f3c1af08014f96123871ea7c705ac1c24bc98e522f229f0c5270bed4f7e3ae83e1106d4f760f88338a7b70c0494a9176a7b30e2c3d64bf597ea2e6a9ebc1fd24394f568eb871ea7a73eb41f38fb697eb2fd45bf52c58f8a4b129e7d18f233e20929dec295096e1ac25facb2f17ea0f5c3eb8825235a4ef440f8b550c4621129e1d29507354ef65978bf50fae4c5c5b24bf597ea2e729cfc7e30f594e6e283938388f24cae3ab932aa6f31cdc9b4c7c50d514d9e38185f498931b5493a4bf5a5462cbc6248bf527060f7c9b44d358bf21c1c2398387196d2fd63fe92a307ba20f49bc8bf50eba47dc8c4825126920fd43cc87a30fbe18ac31682c7058602540bc802b01f2083c03f807b0bda15ec23c936697eb2cbc95183dd26f24ef441e8c490c5a1d6c23c88370fbe46bc5cc87b117ea4e6c8c7896b24a2241469a8127240e171c5c44d3598e230cc69a82f906be0f4c0fe8350a6f34a8c1ee87e119bb1d6c41b4c49a5462cbc41e8c4926f233741ef9383a7062d0a66ed3bd0fe633729bccc4925464de45975383879205ac0bd8fb6a6f31f849a4883d168605ac3f98b8916022e649cf89310f624f4a9a4c75d26913126951883d165e0f749cb83af060245dc1cb87170496058441b87c90fc24e2c62487b117ea17dc2968b7297eb245448c890512de2fd469cc72b231d312669c8c49024e0f4c7b84bf597be2fbc9c18bf499bb4f549e787f327a2246c91993c319ba05ac49893790f62312266eccd10b8e33729e7c7f3279e4f449eac7870a5a34bc66093c3273e4f4e9198971231d4f469d785f6a79f245448d890524664dec9e153cd8f721edc63153cb8e9a31129cbc3db272d4f263d8918e9ac71f5c3e88d62a54719c495153c7824e4f162e2859098a30bf462853c3998230cc0b58930a78317142a853bf8b8a481a9dec7dd0fa234e2960c729258143ee3dc90fb236d4ede0a5812ca5bb149c3eb82f90f764edc96e85f4a7771f149dcc1f10d554a8e9518844a5bb1bfc38192dd22814ede3eb8915123225344be86fb22812f263958bc8a76b46e493a53b38d2e1f6c4a653b186020e5a9d7c16b16854eb64928824a7571c1c2fc52a3965e4a8c31553a984ae0e629d1c6d50d994a8e5cd862d25462dfa9b3c4b50e3d4a8e41a883117321ec4951936717124e8c4b2913523e22d0c9d3c3c905fa4e960b583870e0e488a9d1d18f273e2d0a886c7c322194e860f886b0a73f1bdc37c83c905fa05ac1c388c924454d9e3d8936712d623f45c487b116024e5c9ce85c70cae2dca9b3c809231e0e7c39589bd13822b9c58092cb2472468a951c29926ce2e645c4883525454e763e887ed06be2c62951c6572546171c5b952a38f621f44951939b231e25ac482937b16e54e6e37b872b273217e2951c7b10fa2245448c88fd12de1fb43f4918f06be1b543908b190f8e4a8a9ccc16122562b9a9cbc25126494e560938f6ca72723f43f6537982d60bf49bc53918dea463a9c7c8cb10e204329c6c1270b8e3db29c5c13323ca04041cb4d1d8f621edc68e53898f221c229c3c2fd24394e1603d85eea707049c2e39206a70310242bd52cf8fa24b3a9bfc1270fba477e29291dea6fb1ec49534c5185f231429bdc127240d4de687f85f70e0a4b6a9bbc69b108d4dd638e8292a6e7049c3ee9206a6e30f249b7c2fd07014db60a88130a6cf195c9b3536b81ca12fa9b4c7f716322e6c5808b4302d60e8c8a18930a6cf2dcc5808b430a5a091487f5365845e08429b1c07700f606e29b0c6d50d554d7e24190dca6bb1f0c2bc535b8a6a15e29acc53726a14d5e03a8520a6ab0c0419a53538ebe0fd41615351890618329a7cf8503163a929a6c2870e3d4d2e0a6812ca6930f7c41b534783e24d1639c86b0a68701d42f753418dee463a99fc24b07294cf618087ac8623237c47e894d0aa60c443f6524588ae08a4281d2450a054cee48c897d10494ce63e587b126214cde4018844a66b092c992533384aa4cc612b8538a65f0244058532d83ca0a3a98bc527262d49c623e9270a657110427353298f6e1f542e19327a63e199a992c3af22ed4c8e206842ca6430f6c9655311a1f617d437b86ff26214c5e3db880521f617d44bb9316a3b347642c8531f9242247c42790e7263b463c98dc6f310414c6687385f5262f1bfc41053158daa10bc3655313923217da988c821261f25dc986c84f231d19d623e873708564aec33a84baa6031b2c368870b0eb2472c980820aa6171b54984c5c10fd14c1e29b8574a60b467c4035303839207ca980c1c50d554b2630e853725764b24215846d0bda055c2be528fa51e25ba97fc1830b214bf6403922b0701217e483885ea5f71d543ef845f08da1b2a97cc5350ae94bde09685baa5eb08c410552f392de463a2f0c07d21ea10e42f092f1a4de16da977c97d24414bb68e385f4a5d71edc95352e9a26613aa973c7e925cb24044aa52e38b861edc292858f25c3463c4278902a5bf1cdc21386a8a5bb252c4bb52db9232217a95bc735256d4b6604a80c4a5af213c4ab52d581fe4b4e0a7812ca5a3))) (q (ReplayFast.packedGroup 6 0x30bc5695517a9e22c1458187b315ee15fc39a95090f061ebc3a2872509ee24e44bd89130eca1b54a8386aa8aff18cc31d863715f22bec30f857eaa2b187c249847315f5544e3a287252a2313dc3b2550f84860dfaa86d4f11609542657a950d2a122bdaa86c7b31605542e36a82cd0ecd54263d794f1160a1cec581910b2a0f1e1c3d787b10f6a1ecc5828aef15ee1cd40f88ad3185e2bcc1db881d0c3e189457d8af50c6e11cc2fa891912fa540ca82c83f160130be12183d10f622c1439a87b315ee1e243d7950515f6187c40e839f06fe48cc4bf940d0c6615fc61755058f622c1439a87b315ee1e243c187870f5e18dc4128977238e440c1bf839f103a17d4312847315e9540e3a287cb0c7e2082a80c28f052a0bac05954ff907a2c1a998c7ab297e4cc41cd54fd8a0e484a886c73f221906ae1eb81aaa9f71e9419954f98e46202aa7bc30122460ccc0aa811ca9eb07c439c828ea8a7514c4bc54f38e46463ca78c7b1160553be87391a8a9db15c419854eb852e0a4c0f2824d006153a63eb8af0a9cf439c41054e58f720e8c4035119a2322082a71d1b1104153861eb8af0a9bf1c8c3dc918ea9bb13dc3324c2f8c6618ec31b9359185d536e215857ca7731ce49dc53db90024f6aa6cc7b7231d535e29080e309e104ae0158025025650faa6ac31903b1534e8b18442a9a304bca67c10302021eb2a66c08d01ba02c405980c5299711e43af949291a7033c052886311a610c2a64c24f0412531e3ac82c2a98b00ac9a554c382ee4e5c06254c18a9a03c408844c58e161c5425f44bd898a1c3c25e44b98972129c38f54bf860e09541cd54bd821a52ee1b494b9917a21d2a48c4470806043ca48841483ff1ad40ff54b78e721aaaa5ac8f50a0152ce0a7822f06e952c635a81ff086e236444e5161885a1cdc8b054af806a035442554ad89961a7438f54ab8d86168422154a981a200d402380f1294f2154437810ea423056406f9210a94b1f1435844ef8a9a100c20a44e989d213ba7bec04b008e3df2a51c755106d528620a88d110d1527e378949d80f617b2a4dc0ed0a41526603a85eca92f12c429052ad88fa4ab293dc75b24f55256385871509812f3ea4a85cb0b8e2f3aa4acbd70b862f82a49c73f27c952464688876a91f056c2f6548d81fe46528dac7232369522e2268858a9131c3c38e828ea90f0dc420054858e7a12ce3e0881c89431284259871ea907088401c8047027648322b4c14301e2162c094455b8ab615a43d654818d1a1482a3fc30506e951f634685eca8f704143d6547981e2043aa3bc5130bd951d6194811aa8e71a8c8bc54698456082a433c05d00b2017c0ec889710ea219c086800b0145004602e8059001a0044a3454718d1a17ba448c89110d602faa37c0f9023951b636386f0a8d7224c43180a2a8d3028ca09810ea8cf03cc0875465811e02caa31c09b02f1518644b8874a8bf0c1401840bf810a02faa2ec56702391e2e3c5879328b746a4a2cd10506fd46d68da918ea8af475ca1653ad8c6e4eb2908c0432421515629e85b8a8a723f43f554518c824ce2a27c7cf0b8e18d42c7544d8f8e14e42bd544b8de646a2a24c85d12a91e3e3c7837ea88f03340658fe6a88b03640678e58a887215c46a86e4a11f3fac644d0910cc6423a634cc6919121eec6904c698f661ed46345441a5ae2022a1fd2930b7150ee3e991d32372254a9cec7a50f5616e28e4c45b23914a8e47e89789ab70f5c3eb93ce9aaf209c88c866897eb2fd430192a30ce250ec40c88110c3e4e746ad8d151aae2cbc3e5940712f22414a0b86511a5d4e765ce8b2f280e25e446f88fd287e2d9458c8b990f76172c9ce543f86020e5c1f5833502162d945cc87b30b9619442a9943d8a4a2dcaa1dd2a30ce22112a1cc157024150de1258398a86b01e40dc54338f3e0e6aa18c309073550be0a68130a85b1d5c38f4bf597ea2dfaa15c411006150a60478178a84f02540bc542581ba02e2a11c74d10514a8e41c92a2a843065c72f541f915e0c7aa0ec39d061204ca951c6552545506e111920ca8331ec440454178a4a4f1aa0ac7b7257d504e4328872a82309441ce540f88e612629ffd20d27fd50363e58824a813041c2a3802902f14ffe48685d4a7eb03fc09753d18f1a1bfc2fa53af85f20d4a96ec97d12de209c41286f30f06463a894c1d308261ac26b1c7cb279d34d63e387ac997b1f5c5974bf5a7ea2fd46b18cbd0c4a4ebc5ce92dd07a24e649e8878d0f2a44a469a539992362464919897d27fd4b7665b84730bf224644be9398997b4ebc5ce92dd0bee17e43c687950a4e1c1c8948cbd07a225a29ccd407165d4b7648c897d123648cc9ff8b429ac719c41d99409102a2cbc6b192dd0c4a2e74a088b9907ae501c3ca897924a2503c0b091fb137a27045aa8b0121ee4e6457383ef07d6092c1cd830106120c1ca068b18a81f503c2fc52dda8120ecc40892dd173950368eb835f22ca0d4c27281970306396a96ed40d17321f2c410897911be23f459792dd0a4e2d9296ec7cb0fee2e245b292dd0b961ecc58c85530fda0c04085835b066950462fa940f88e62d52a06c6ff0e9a17e42fa81610a4e47ec6155409923225f4a048b2ea8171d5c3f184410d9550265ce940787ae24a2a02c2f91299500e4bb910312d150061ec882497eb17c45fa53ff87a2) (q (ReplayFast.packedGroup 6 0x4c5c57d954b1316263418990e315e24794a7f51fd8e3a09548fe860c862711d45808843249e2be43ea9505160a15fc98f8af7262e2becaa5837715fa18c499491210b86122c23e84f30626558c41086f30e824b8c2735563a49e2be43ea8979120a06348ef43138a4a1f543f98825279e25e44bb86f50e56237c482884f129615442a9858f1012113c201841706260ea446788dcaac311f430c8610a3831eac8e0554f8e3a095412b90deaa5314b42fe5503a72625e2a7fc1271f11493e23a8b01249e210c57e53a18fae46a2927d4ff160e552c31f93a115ee14d4927896b12ca23f4873922115fe15fca0594f316061b542e087cb0fd1539e23c85092655493e9278aef29fe2c1c31f9505160a15fc58187cb231e540c37994e712a94eee23e860ca743493c57794ff160e18fca828b05274253643798af10fae20844bc88fd2a062c0a9d0d4ff160e18fc2bf896b12ca23f4873922115fe2c0c3e585cb0fd21b54a05524f96060c04a7f8b070c7e54145828475160215fc40087cb249e213c9be8af50e624eec36a952912f223f43f487eb0b962bdcaaf8aff2742463aa94c80129fe2c1c31f8301249e213c3e59505160a15fc98e53bba49e213c9be8af52a52536439593bb15a5493e3e5857f12ae25dc9108aff2abe502c57b86d5249d54ce3f193daaa0715fc9538af508ea2c048848ad30e661f2ca9995030fd6172c36a9528aa975414582954f15ee53fc583954b15f218cc58187cb262e194457d554fa9fe2c1c400954b15f2553c180955f15fe18cc9108475160220fc5828b030afe25dc427937d15ea443469c8ad2aabf1f8c69a554f88ea2c04577883f160a2c0c3e1954b15f214d4a7f8b070c66553c3e58475160215fc4bc8977115e23f4427937d22122bd4569873104960ec4176828f0526074c57882f906be0c84a81810b0b8255762bd84b70af134d629a8d34aab725543f655598faa555e2969310a5834b049455555a60a2082a82c4752a09495617c9254aa97552c23a884316014b8e21792e2aa9753fc23a8b010ea22c1c3ea8afd0c6615fc41f8b051606171caa78977109e4a9c57a85092a95553ea038af0aa9711d45808731160620fc582857f12f225dc47e884f0fd21b543c082ed15a61caca6c9529a54a2bdaa7fc47525c320ec58050e18f5617fc30490e1073930be8c185fa88eb15fca948afb2a962be42968c2f160a1c8c23a94ff2a9d11d66178b0516061c8caa58af908ea2c1c2bf92e10fbe2bfc36b9553107a2bf2aa9c7cf0b8e55468c7944fa5ae1fa2970c475160e54a457d875b185e2c14581954b15f21f3c391852d0afe4b8457e85c7231e25ac48288fd289e1fa421786d50dae1b2c57f52e18eb611cc57a846f0a5a15fc327850709ce10bc3218af1024e4b842ca554f95fa18d48c791830be953c6a78894caa9711d458386572a95553635b87e9085e17042da554b88ea2c1c3f08cdd08ea0f7458355498882502ca7985bf0da6465411895478056082aaa0c653106d54a6aa0952915e21f7457c5541aa8e5502617c475185d551e23a8655160d546ea8d8764aa8355045815545824e3c8aaa0d4ff15fa54a457c8475160e15fc2e3875b090618f4aa08aff0e861b5c3f4895d12be24bc42886b70cca550e21784f309cd55063ef83dd294554fe0a78130aa7b4b5c3f6553b92022592a9cc96d12261d92a97c075025954a623a8b072a2b1f8432985bd8eb616f2a7fc47529fd470630a84892381544629e85b4a9e711043f185b4917f1f5445f54e98c12438a92cc85924b122ae39c829288eb53a423a8afd10822c143a2857f0e46463c4b290e729c246a223ad4e916061d1431f882112ee213ca798b0510822bf41d98839160e1f2c3a287350c7e20844bd897912fa23c447e88512a221b543de86a9103a11d4a94841315ea13dca8a88ab0cc954463a287cb10822bf42bf952f0fd2172c57b953715ea11d4a8855378c4a4392a94c73b2a52207223ac7210e4e11d2a98c61f21c94e863e9874906b61c84391872b16022b4ca998af3274207c4a988aeea8bf25e447e87e8a7431cac569872316020bb43948af50e42262c4c6953115de1f149d083bb08420a3c1998249049a517aa98c72b15a61be41d183d12a6254d6919897f2351442e3e1910aaa670bb412583b1051e2bc40f88aef06be2c0aa98c37f05ee0bec57787c503e20eec199552d8c9249c2a81c57f0fd922ae2e58af685b7028c45582da88eb210457e8839160e1d14a968af509ee1c94a9588112a5e1d943b486d50dc21aa420984752a0623b223ac493093611d416cc0d305b2028c455c861115554be4208afd127a540e8739502aa5b20e458395292a571ef440e55298f96210457e857f102218943108af715f6172c2938637127225e446f88fd0aa2549e3f4952588261b543545523860a45e419c5521a3521c041bf551f915e23f44a6831f0a961fb2a8ec7eb2a3723f44a055198fc61b2aa8bd2a323515436991842d081216d2a84c2f910b953c617c8af08aff53c4582857f10822bf2a83c5b924a2048c1a9457f8afe5432977c413092544a647888a1092644a4135457f8afe30be41c8b068aff1e1c3d7950929e22c1458187b315ee1cd42bf9517160230bc40e861f2a0e2bec35592830dce24649778afe985f2c0c3da8aef29e22c141db83c115e6) (ReplayFast.packedGroup 6 0x3f8c1a2820b01965762219c40308da04dc023803700b600ac425885900c2230444588d10832152421995c30bde196c0db81b51fc510ce091815d2522083c35984328d83111c1ae43659dc204dc023803700b60d9483d846d0d4a41d420188e50d82163483f956f00c2234420c854920fa19b42f2556f80420064063808102b63f8c06c80cb20f251ce26a8e7a8d83100c07786c091cb100c07785810d8304a443e88e508610d961b2835d8d4a41d202dc05f2bae3cfcb1290690452420402d846108da119c83b907b20ea1b04770961106ba0d92360d62520d208a484082212056086c823821500563654360405bac4a41a41149081044240ac10d9047042a00ac6ca805b0d8358b4a39405bac4a41a410d9047042a00ac02d820e86cb153420185692b06106202dd62520d20884815822921021a9483a8ee10436411caeb8f3f00b61acc36390770d8241ecb08858b06ca55ba360d62520d208848158229210258c410d90472c6a1b1435195d71e7e365436085eb02b63f8cb1d87ad020e58e2b1dd5d71e7e0414b1cc1831f411b06b12906904524204110902b0056085434f86a303e6086c82395d71e7e009401080191b2a4a4c36087ad052604147d081831fc658de0ad95acac6b5894b19c30522d958c601080190056009429c8ee12c4a41a41149081044240ac10d9047042a1a8c352857b041e5744b129069044240ac11490810d4a41d401080190056009429c85490436411c02f8d950d661b1c36290770f5a100c08284191f42235c46888c110ee10d4ade8581291e3f8a360c02b048e082a106c6c1041a1d4c378562f831e3f8ab16c6c5041d58462c5805b298221b44609610abab57547f1562b87d253349f456298d0a41f2b12d5d71e7e0ff4b125627896e41f2b12cfe3031a0fac839562382ba0dd2b10c6c7041d587e331865f20f2133483f561d9e7e586eb0984e12bdd58662708e7aac2f180c31556159fc6584e0c7907eac23017c2018430ac1f12dcaf28e0aac1b118422155fd82ba11b4afe960baba217b2b04d56b03e5581e25b80b2ac0b580470555fd82ba11b42f555d7842a57f4834814f2bad580e010801908c64922b00c48b2bff039405955d7abae0dd2afec2150056365410d82210452411c8159081041e1b14af955d9abb239eaafdc0e50161575e6ca95d70f8a533aaebc0f701fe3e840808799066a575cafcc3fd1fc5575e0a781892bae16c483f55f789161244afac0b31c1557ce35194ceabe3083c82355ef9cf657b60c581851e7e03fc7d055eb8a9215342169074abd3102422d842cabcf035424880a4abcb021c05255e38fc2195c66e55e1889210c2aefc5370c25577683c95db89a239eaaecc2bd20e5575e0c181311e7d5746ae8867720fd57566ca818b2ba7533473d55d18d223f8c2ed95caab9f023406e80b2ab9b08dc8a855cb8312063c79f95b31f41572629b860eab8f023c87655c581f25172a45c04b2915570e00c8021010157060e4830a865b45e408e4323865a0c8c3d654b9a972044a495c94b12561aea8a9c4b70ac610b2449c46b0d0e454a005c05f04c600440ed8893112a218c43980a30016043aadfc7570d9956f609f9466ab77041c29b817eab730244049871e800b00dc0da8889111621bc42c8005021d55661159558ab6f01ec09854a7806e529aadac03702861154a5340a7810a124405355b382a24fd2ad8c0dd016156be29a85beab5b00f40728080ab57132c26b871ea90311a4a40559b888e100c21884151132238aa42c75f2b35136e32b93de87830f04a4242b789b6138c38f42af855e0adc38f44ef888a01e446b84ef091602caa36c0f30632043245ec07b00fa51b21b4c857117a0da2ad4c10f24be174aa2ec15728b9569e01380c4842f085c0de81dcab4b08ec11a86aa800323949068001086144fe39884c281db03b489f55a38076114490655a188c612a42b8842cab3f0c5c0a0810cab3b0374acdc08d018952d642c94b4ab33010401e8294ab2f48343f388bb06dd565606880870145564e0a981b8ab23052c07b811cab1f1a1ca4b48cb90e2232aac6c85510de044aac5c01f00ca02caac4c15d08be17baac3c0f9023d55a60a59568ab0b0094059558391b621f2ac0c7070bf555fe31a852d0bed26464c889950101262e4c5898d010155f623180e9095a1482abdd1590af1525e0749496aaf325e48e955778ace50e2abac91b24660e02ab9c7450f9646a29dcc7c527710cee19d85d2a2bb215c45e915caae31c2c38882c6aadf112c201854d086a1754ab6c8e5121955ae39c86a8aad303dc08d556782a2168c22f85ea8b67120c27645ab8b5616cc3d65565845e083aab1c0f7029604baaacc1c503e5555e07380b0aa970a8c8235505860e09541ca52f58da64bd436554f18d6208dc35454e18e6e1084358536b8e7e0a5281dc1752751385670a903b04c641fa971c0eb26d5493e3bf8400a233172c3e591190ccd11d606f92d8862711d4580924f15f220ec58386472a0a2c149278af92a960c4c97194e126b22beaa70c57f2ab14b8e9278af90faa5414582857f25c6555c57d52e38626493c57c87d52a0a2c142bf861d15ea1ca4a7093ce8627493c57c87d52a0a2c143f9857f15ee1494189839f07620ebc5698aef0e565054aaa896b0df653c2189d24f15f21f54a828b0515ee)))) (q (q (ReplayFast.packedGroup 6 0x1a1622f815b0b3619e42f6435d82b60d7483b845f0b4658a42f6435d81fe3e840069081016a41e422b815b02e23b8401b805b01de008400c802d00960d7483a84652b5a020470580c7010e522ca5388630a920294238c48b08590d7602580ff1f42115c01b805b06ba382c203c08701aa496caf3435d82b6039483e8685037102d623480b4852f117c12f41719dc20504834813f2bf100367708021001a05c409f81431fc60d7483d4171801a008400c817120f611b41ae8fe3052e020406e95ee852f00841ae81512baa3cfa0b8c00d1dc203bc01680a7021e21cc46d81710916589c83a8451083505c67708909001a00b4053958500b603bc06380e92b6a41e2053c5490a9a41d483e8467096e10b2006cee11212382c908800d02e241ec0a1847101de043c439805b080e0a5cae1907b01a203540648fe320f2029c73d447180b603bc222846b2ade529a203c0ef0286043c439890900b6031c14bd5a30d4241d20b8c90900b603bc010801908da1a8483a81711e7e04dc14b808104d2031ca538447089e41dc83c859b016a585214bc13700b6056c3518fe320ee111ca544269ac1617aa0b8c46d1212016c07780210032054404080c702e2529c223907704bf168cb05956682e303fc7d08087003211b401081510102017409f81411fc641a405a95d901be57f483c8e7b0b02168c83b840311a500367708d95001a04dc0a181411e7e41ec8349477299d003670592111dc203bc0108019021e003406380d101aa03247f190791cf611ac05a808120f6029e0a681592b063cfc235886d10f200940158d950ad20a5c9488403018a083415c94ad20e90036705921101de3b84087887310ca21b443f88791212029c815803700b600940108019005600b46c88d95294e1114006848b2ba256d4228844b20f241d483b842d0a721a74af994cf0f5a3cfc0828fa12c42021c82380a3037a09a412f801508e2124c89488ef118a101c2978531025225cc0b855f39b2a1e9436184430b56169c2688f3f20fe57760d28e7aaba33b84053902b1c164844006848b121203bc02d94a7088a00b483d95d120ea10b42b1907caba311140168d95088e113c83b9079295602d4a67961d1fc5003648480ef00b6529c222810f10e622544328021003200b46ca80a5001a003c04380851f4239ec07f8107020a3cfc3d695d120f652ac83b844920f2038c040815d20d2574e18c81dcaba303bc02d810f2b6a0a5c83c958389a241da908c909014e40ac770803700b603bc010802d0a92560c83d81430a9a41d483e8467085a122c254907901aa1154906885510b221cc43088f5021a029418c808520d239ec9088fe30cc61402ac1c549014e40ac770907d08da560c79f80ff02a23e842f588e50b3e3f8c0c4907eab0704dc236803701de23947f180d12ba2043418c906902ba560aae8c04708da016c0168873241a560c3519077088e112483a9079095210b2ac1c8e51fc617bc336961291cb1a140ad85ee86bb11b4b1b43238a9a57ac25b9074852f112c472428d851a1c4414b40a79dc2029c79f835d1fc60c8c0a685490d4a41d42a6907b20fa11b434285ee86473b840538f3f2b0624241ae8fe3029a0c8c02d80ef004a008400c86a5294e41d4063808122a211ac83b90792922035424595f4ab0736540a1814120f641a4af994778b4a57f2484c02b28ed0d9602594a686bb0d7477080a71e7e04fc191805b01de008400c802b1b2a24241b2907908d602040a8907b0a9a51dca5380d101965306ae98e0aa8ef012c02490772c42411a1b2c323014e3cfc07f8fa11dc2036446b907b02a211b41b248d781b204fc02d80ef11ad242677080a71e7e03fc7d0813f0646016c077807900ea031c1b2907b11af1534360d4a7009601140c495d720ed0d9677080a71e7e04fc191805b01de0d942a495d1294e17b402585a320ed0d960538f3f1b2a17ac2d295f28647029c79f84450d8241dc352907508a2113c83d907902a2168ca3b95c2814f0d9483b86a520ea029c228907b089e41e4266907f08c258bc05ac15b01d6570a053c36520ee1a9483a84611dc204dc023803700b60084015802d016a52ac46b8075018e216443183232c363f8cad680eb01be382c83c8e7b014e096cb1981f286470094010801900563654afe929306460dd246bc01922a21a8e0ad961b1fc502d61b290770d4a41d4770802b20f6153405a81f30d4641a4ac1869f0a9a118409b8047006e016c0778025005a3654b0c841b11ae226446888791212215443b94c12bba09e405994d30b0204a41af85d4abbb382c06a80c92bb95866012848b0166382c248907d112641e2ac1c54d026e011c02d80ef018e529a351c137008e00dc02d958300c2234420d848b0d46584603a8374abb301d4ad680eb1c16124483c46a3826e016c012801922a202cc0ac8e0b29523f8a05ac6a31dc20d9483b86a520ea153409b8047006e016c0128019061a0c140f894c1066a21cc46d920d0836031c2459151016a056470580d11fc5575eb0c907eab070064063915102b23f8c06c944d8196577220cc02500420064015944c86cb3b84360836520f610641ae556f81aa41e220cc58b0806153420c843311ad23962c5886d0867230421843658d820d94770846d0d4a41d421981230042006401580c7010205740ad90692522) (q (ReplayFast.packedGroup 6 0x7fc025804520ee39ec22d834f81be570a0ffcee1001e03fc7d08323016a41ec0048349001a420422c8171006e016c016885510c207fc03c80e52bd6382c24595e483ff3b840778025001e03fc7d08323016a41ec004854d20ea41f40b8800d2102116402d8349006e4834439810d061a2154430884b111e0534010801900560204b03845b1c1641dc04380a304b607cc815831903aa41a41fc819d1cf6031414c81ff2966411a004c00f064605341a4800d210202d483d845902e23b8402d80ef004a008400c94a7021e012c0228003001221cc83b8e7b10ca236c06f808108b641d4af3960508290c8e1a4800f001a420405a907b08b205c4770805b1fc60d3c83c8663064641d42a68004864703fc7d0845900b603bc360866308b200dc02d832308b641dc0259258864741f433180ff1f42116401695eb0646122c7058087014a21a44758500869f3b8400780ff1f420d240069081016a41ec22c8171006e016c077802d069e382c04384ef08c610d442a94a710c2454caf544ef8692003484080b520f611640b88ee100b603bc277434f9dc20d240069081016a41ec22c817100b603bc1a784efa0ea1534a53843580960114aed9076869f03a48bf4349801e02d483d8ee1005a0d242a6907520fa0d3c7f180d901a241e4705846306450d3e0638025029a580cb03834e86930d2483b80c7001e003484080b520f611640b88ee101de008400c84350102053c0a690691fc61f9c06c80cb0ad241e473d858709aa41fa21ac50500fa0d2483b800f01fe3e840069081016a41ec22c81711dc20094015846320ea100c2a58e0b09de23042a794350869153e05a907b069241dc063858720fe135473d80cb1fc619f40dc454b8192519c73d886d11821354218858720fd14166ca86a320f10d2605a907b1dc200b41a4841b8a92153483a907d08b657a419184a9069f55bc705434982e23b84077810f018e003c0069081016a41ec22c81710042006443b88f7069241d422d8081029e05348348fe30fce587c2ec4349801e03fc7d0800d210202d483d84591dc20d247f188d728990d2643988db001e031c0069081016a41ec22c8025029a570c22e907901aa382cb00841a801f003484080b520f611640b88ee100b603bc79f8047001e41d42a694a7069216242c5907f06ba41da1a4c10f10ee23dc22c85690ba61f9c0d995f920d1003e79f8047001a420405a907b08b205c4770803700b60d3c1a48fe3001e1a1433c400f88b214141a78047001e153a282c047006e016c231907901b2152a007d07d08b200dc02d802d2bd60c8c24584a91c1641e40688663295e522c90688c110c623d448680a50a0a175c00786d70869153e83e854908b2011c01b805b005a41dc22d95e9064612a4705907901a2152e3319258869f011c01b805b01de00b42c4858b20fe41dc22d835d099a2164a53907911ea170caf5848b0a010d2601283491c16039444c4349869e41dc22d8f3f008e003484080b520f611640b88ee1006e016c077802d069241a40ac95c3018e037c42a94a71cf621849084349a0ee116c22c803700b603bc0168d931b221f9c2b4854f0a9657ac1a490790bab12a483e4349808e0354a57885710f2235409486e30dca0d041a383490e8624aa2b4c10f24be17521a7cf3f008e003484080b520f611640b88ee100b603bc012802d24b60d3c2b4887b10f221bc087907d2c0e382ca57907908c612a4af5434f9dc200348408171016a41ec79f804724b6116401b805b005650d4a398e0b069e39ec8bf9079019e51da030c8d900c145fe0129128869f3cfc1a78ee1001a42040b880b520f63cfc023925b004a00ac6ca917f04160af4839834520d258ac05854738056003484094351e7e02d483d81711dc251cc10594ad01aa032483c8e7b2c060af40ac94c1a0e60d1483454ad808e116401b805b28ef212c4608436a8e73cfc1a7d04725220d3c1fc54358d661ad4af8525b88b200dc02d80ef005a01e406380e501be522ca538e0b1cf6218c908d5eb010a454e24580a4a25312b405949099c162266b03907c8d0b0364342487f9b2a1a8e06a887e8d0b198c19d435d899a138483c80cf1cf502d605a8fe306ba41dcaf78fe309c241fc0c78f3f0b46572a1aec0b51fc60d7483c84690d0a3cfc0a895c301c657ba342c0b51fc60d7433cd07908e3063caf6947320fd0d76025805b001a420422681711dc200dc05a8fe301b24834439948b10c603bc016835d00fa01d40ae90690cf241d4a5386850a9211c2342c0b51fc603640b88ee101de00ac016810d061a0c6481581f304b602a4705915320f919e6770803700960034840844d00b605c406c88551132009433c435d9dc200dc025800d2102113402d8171016a3f8c06c8855113200941ae95c308ca41d433cc4032bee105a1aec05b001a42040b88ee1006e02d47f180d92916222c03c835d0cb606d21aec04b00b60034840844d02e23b8405a8fe301b203bca5385490bdd02d6010801902b60d7479f80b520fe19e4342808101be39ec0d183ef20e51a160ad9434816b1a1483b835d1e7e011c0069081016a41e422b815b02e23b8401b805b1b2a1634351846520ea100c21888c111a7212ca57887f819e5302351c0210032020406f95dc8d0b0d7479f815b0042006422f808101be39ec34281a520fd) (ReplayFast.packedGroup 6 0x93404f405b848a258a009c13728f1003627491c92bd211e43ab84ec801310b4af4840b09cd0006004800d0b020004adb8f3e801b00340008f3f01ee3b8401b800900fe016c077801320ee05c40819081046208dc11d8089208e40ac834907b00920c64053811110e621dc90688f706ba174c83f865d20f241f43bc958f1c1613440648e7a814f002408190810462411c024801320ee022483d8171001a000479f80f71dc200dc07f8fa100fe016c016841b014e57ac42a8e0b09162184af24103802641dc0b8800d00023cfc07b8ee1006e03fc7d0800900fe016c077802d03fe41ec0819075042e08d41159069208e1f9c0248569083657ac42a848b20fa2184b074217820641d40ff907b002641dc0b8800d00023cfc07b8ee1006e03fc7d0800900fe016c016902b042e106caf5848b20fa12dc70595e510c621c442c946d009241a41179046842f040c83a81ff20f61b54009907702e200340008f3f01ee3b8401b800900ee01fc02d80ef005a043c2b4887310ee1f9c47b90690ba608bc32d9047009248341ae907f0cba41e483e84a9085a14842b782038e5e1aaa081c10300023cfc0ff907b01ee3b842a6801320ee05c4006800901de08d483487e70ad1040e0008f3f1b2a004c83b8101020616ac0ff907b01ee3b842a680092056080c117906906621f9c18c87c318c9080e36a8009047a040c009907700023cfc2d7907f01fe3e840c481a107f23f8a081c1ff20f6000479f80f71dc2153420986d5002641dc081800900fe00b410184330f3215ec68387e720d208d4357420383fe41ec0008f3f01ee3b84004822f045641a481583310fce0c6463941ff8026022483b417180023cfc004807b00fe05c4840845904be41ea0b8c02d00023cfc081810103fe41e400680f71dc200240778231046e08ec823902b20d20c64044907b02e2080c088408980023cfc004807b00fe097a009c0011e7e002403d807f1b2a004c2258447089a41ec83a90810d4209a42d294ce8027000479f80f71dc200340048089208e08ac815822f20d203fc7d0946d00023cfc07b8ee100b621cc44a886d118200240449047045e41a4115902b063210c400981dc81130a5c834800d00023cfc07b8ee101fe3e840048089046e40aca368009011208dc81580011e7e03dc770829720d20c64101c873112a085a044c29720d2022473d800900ee00940628299001a000479f80f71dc2016c07790810d6a10dc47188e910de226c46a8203021a0d7c3714297811239ec012800900ee031414c805b046a08ec8159081037a52c2094c1891f4102260008f3f0096003407b8ee1006e016c04480130862230442580cb019e3f8c09490788113012c00680011e7e03dc770803701fe3e84004805b011210dc21886b50806420483a8237047640ac8348297241a21cca364297801201dc01280cf01920a5a044c0011e7e03fc7d080890096003407b8ee1006e002403b805b01de009447188c11092212c20180cf019241d414bd0792252382a006c0011e7e03dc77080ff1f42002403d807700fe016c012805d0286050483d9069045e0a5c11a823b208e41dc8159081037a09a42c0859f20fe00340cf8e7a801b031414c94b080030004004807f0b0201ec006826920f510ceadf8442816b041ca3d400d8002162c2c4907720fe138473d800900f601dcaf680b51fc50006000800d02523f8a1b2c737221504a6349812882e3002403f802d0a9a57ac2ea907482534d8c0044001801a3f8c83c8001026e04ec770906901f23e840cc83f881fb1cdc355400190fe00b40b88ee101f603f40ff8000801f09e438f400181f23e840068fe3008e048c004807700b603bc0128197001e066473d907720e6031400082bd10fa10cc0944171806e011c004805b02e2225443f920d08ae420411882370476411c8159069037a574a0b8cd9510fa1a8c0778129006e0d947d08107020a05c21b2c047001201dc02d8025032e003c73d9077018a1124030836482e303bc0948037001a3f8c023800900f601dc02d802d03fe212c46084351cf606940b84435801a3f8c091800900ee0094062836520ee138483f81a720e60af4219c3f925210d9609184370d660d9482392910d6a08ec840436580f601dc03f9145057a5302006c0470246002403b805b01de00b409c81831f42041c08280f91dc200dc238907901b207fc906884b10fa2304094818f031a57b483f90731cf64b6415e84e1208e4a4483b823b001a10da1a4c4a10165003635a90808013002407c80f71f423cfc00681831fc50c8e22f808083ff111422b8449210241dc6ca844f08aa41d4191907a801b00240a9800d03fe570a191c6a129561eb20ffc0f91f4203dc79f80df032e39ea006c00d20f601e400481530d2206e2006c00901ee3cfc07c8fa1001a003c83b4171a0fe02d60dc867320f9003e0cd81972bad003600480f71e7e111400690790056162c007907508ce420405a88c1286a10da05ac00f20ea03dc79f813d088a01e4023805b004a52bc484400f81ee3cfc2c58445080610cc01d80f71e7e04f4023805b1b2a234a006c00902a603ac83e86890371002602d80ef00420064770800d210205c405a907b08b2003c1a48323029a002483c80eb2c06020483a845d0a9a0d9483b4009801e0c8c0a680b520f63b84004854d20ea))) (q (ReplayFast.packedGroup 6 0x7cc35553c38f9a1d0c36b86b925ca1faa07ec02d01f94ef63fb852712954ede8e593a18d5643f4358427d8e7209f435586b126d3119c8f45347aa9e47041ce534383d2445299ec6b129e207ca683c7cb0faa341a976c8bf0a5a19049768976a65b023c05b4935926a24f245bc24505fa07f41a882a5115222da982c79929f54b26124932ca58f1d64161950b0d994af636a8766a57754fc098929582960cd2944c7012351497e3e587d7193d47163d58305238a185292dc4831ebd49262448030a47b150c243860ca4231cfc26151fd88fa46ba207c02f081e226a8f5c80712e748ac4b95181874a2b728bfc73304960a3a8bed0f9297d454ea29957290f3147c4b2870110f1454612387330e3d452e322816b104e209438086ff0f1a452a8a2d109233e4fea894c733090647aa885c53d2a5943e6013802b02f143c6a8e8766a103009c1249500a0ef317c2398c54a0eb0f547d092a32ae5228e45189708a3f4c148d4451d8a3a147a823d4e524564ff2815c2fb0742543a7d0c35f0fa21faa002c13f00093d9e40093c29ec31f0c9634f5f90024a227aec697230122663fa889891231c8c448488f8e46223a7adc73727793d2e3cf93f89e6b095c8fe4f29828252f2770c7dd278d3ace40092949d131fe487c48d38fae234a442c7c51109112622c844882071f2c08141ab8c8e06aa095c06f025538ee09c94a881ef03dc9db4e0b88da527a2ffc5ff29d11e2e37d878a9bcf1f74a0b46758c4619d26cac7c3259122963a388a491830bf4460489b8eaa226a6c9c745274115a602785689b230504a36420d84620832115c487045535ce09f810e98e70884a6a4bf58c662fd22f0c63f280d11fe32585e083871a6c0e14437876e10da053c47f014d106608b841898cb08c4b1044db8fc2136a05fc0c9017d2f26067944695e7036ca22495b8fa64af24a9c723179124c63e192ba92571f4c4ad491d8fa6254a484c7f9126123de01f891c91eb0c4c57948eb81ba5212474c08d2b61238e0a9946e91b71f7ca5148d98f8a4d1a46bc73b2a6d23560e2917c91a70f2ca9a91989183090c1e5837e91371f7c97a48998d2e43c48e948958316063c7444891a61e4e82342c3050d09223e98293a0910b07c49a384b726d51296a4984a5052121fe22c8143828656a243ec2e127d521ee9198971101121e689a837e90e357a43654869a25e20a2433c6f30df2516a430c46d0bdd08ce11981f2865f0554090832f065903f607e842c90af115406d884a8efb03a405c46d18f861aba2e9c75f25b110c62c3865d086255b42e944318b0e10c2360c7e30da11ad69b481f28d431c3c27645998ebe13aa224c229029221620ddc7330f01039e073817080bf038496c40598e2e1c74278400b80be3d6c2288f61089e3d7c34684491e0e017c7ad84511ec201640058eb32b8a3d8a02cc05f1eb611447b084471eba113c7af84450bde17940ad859b1e2e06ec7b2400b80be3d6c2238f5d08a23d842298f67089e3d7c222800b008208dc02c85ed22a2166c07580e31eca3c5c02ec1931c75016602f8f5b08a23d840ad8f17088e3d742278f5f037613347b2400b8a9216646f3805f1eb611447b084531ece113c7af84451e52002c0ae8f4b0632016479f82630023004443340598efa0d94a4d400b80be3d6c2288f61088e3d742298f67089e3d7c22285ed00163cfc22086b4801716646f3805d00b2002a2ccc05f1eb6113c7af84491e0e3d8c07484b128c9112602f8f5b088e3d7422786a11ebd017e02f8f5d08923d7c2258f610d1a1662351c70b0e2e0a3a2ccc05f1eba112c7b086a300be3d742268f6708923d7c2258f61088a16647b193431125166602f8f5d08921b047af405f888a10242cc805f0a921b04216405f80be3c1c2cc86a1899a13447b2819f1c7503b611c80ec80bf017c3508eb28dcb027404d871e8d43166420495a11ec5017e2cc805f1ece11647b08f630952158caf4467d8f86080a0ddc19309a238ea02fc6a10b321b9436088571ae610242cc84cf0d3a1c7c0218053013600c40e58f3504aa073c0dd8de70cfa3ca4af487c300be56ec3d6405f80b2017c22286c30d6a134479f8e3b04c60a7444881da90af131c2cc46e58b321b043508de70b3219f4794805d00b211146b995e90f8602d436186b500163cfa35ac77d23d11a862cc808f01d244a22cccf5f08aa3d8435a84091ebe11547b084571ece1a840218f630ac6128c25a85990d0617922ccc4551ec2111422b8f67295635cc2cc859b0f5a3d944728f17032638ec37280b503123c1a372c05309c61c7c0e7809700611a1618180308cfb19f43428f5e8cfb19f4360c4a91ec519f6352867d0d6b57a4351c5631ec51a1622b86a51ecd19f67b084591ecd19e60e294688bb31d4423c87310e3d175686f856f82e600c22b4c14d2491153e400933c8a970c0c18291d68a0b1cc423c927d055e14060709132859301e4a4c42c185921c5c16044ef8e8e0a9a238c6970e8624d222ec7352a5510de8bb87c1086b1c4440e441b8eba0f7c12883ff058d0fe61f78cdc835706ac442897f2281097e323825e86bb0e9459f42978e6e1302134c53d0ca6183212fd4070356220c4be423d85ca48f2115c029005a150c0bb8612842f0ffc3c041ff81ca05c604780b082231c8ca7241038f625552053c0ad0113) (q (ReplayFast.packedGroup 6 0x5b2e3199314ab1316e4ac485bea2bb08948ae53bf92d625948f893bf0eaa236c31993151a465b3c9f053bf92d624144b6892f2d964efc3198cdcada7463c3918b8884d311f413453158f9e1714292890511fa163c98a919ca39b1b5cb0191cd0ecd5b461d2941490f70e8c43d56cf82d632fab35c7b3290a580c69653bfa77e1ae4b358d2ca77f354c69787cd277d51160f9941728895b361e69046ad97351435c8d42ad9302cc14656c792f224a2b25c7b3171e2bf45b787cb0e9a14942e2964b23515b163d98b8f15fa2dbc32393fb0a4a1714b25d64b12f15b0e2318780ad831f843d655f38ffe1f84329826922f61224af951eb848647aa4a2d22b1289527ead4949ead7f237c4b592a6ad7b0c943d656bb8c664f3ab5cc63122255ade020803f06715ad63ae9540ad67195466e55418fc25502b58c161221d5abe22087e30eae4bd2961d2c310495ab67f28f41031639f2b55c74d0a3d5aa61ce87a5106d21c63a78870ad4f1f8c7b351bda37a465ab52c6e728155a8e126871e90e31b9c43886a8ad4305ac32293990bed5a7e3238d22ad3b24648cb547385c251cab4dc5270f2d5a6647e9602ad2f1d0438f569583fa1aeab49c62110395a464a691c726cd5a3e3a8968d8a121e023cbc7f50f2d5a2e3209316ad13190499d8948ad0f1d348d455f5abea184ab42c96521ce55cab41c5092c7e59a2b40c7450e46147aa77d4ef12c959fe3ff875322ad59f6461967c8f2f1e2c3cb894d246659f64bc95208f171c143c5487b90f62562b3dc75323f159e63229316a2a31d4c8a8567788ca17bab3ac731008600f4b3256738ffa1d748fc56718dca57cab37c38d0e3d59b63738780acd717143e79206abeb150c2a295f50e3d59a639885092b414e562e29394accf3a5c7b7818b20115996284966388f212faa5ec527238e213ca5e85fb268233eaac7c6e52b1d598621f92f4acbf0f8496555098fa25422b2ec7550d9551263e7944923394f9639e93e4acb718cc46d56598f7a595e39a86b0acab467463655a980860104358549fa93e56a2b29c4132c9559465ed86c117d94bbe36a92eea48f1ecc46f88fd0fe21fb436a878d248e1aa2b27c35b2909574629295d0a78b14949e2564d88fa1302b25c8df0aa159264788492a7e71a5c9f956478b8a59168ce9643aa4a1542b20c6e7277158fe47484eaac7b014c94985ab021158eeaf486a8a27b0bf43db913ca38b0c0c8e25639805200bc11584870ce2437a3ecc7b70fe614943ec56378e0a1e4c1bf56358906184289ec525227958c60b58b84ac5f0824963562d8e6e12fab15c75f09d958a621f9174ac4f05042a942a980920114154513d8fba44f2b12c53d22261a0ca79562180a2014c369550f8e86543ab0fd61b12d62022b0dc7d12c3558765aa910b16e5586e17c94faac332f9c6a5961583fa24cab09c189030a17d438382a68d731d0c36b87cd0d71583e27d80d10ed21bfc24b4da385f2368ab05c7370d51581e079810cac0b00dc01d8554ac071b5c3e687eaac031cdc35655fd8f8a1abaafcc1f511491f6634b87d8abef120c3258610abeb094c1278030abe702d40bb4da39b4653eaaf8c53d0f5957be0178421267946763d9919ca90b1ecca4253c18a4a4f02aebc7b32bad57b63af921eabd7058430855e58ebe139a8cec7cf2339577646185fb2bb71c0c4a655d983e256b40149500a8f3091ca3c947311aa0a3a3ecc7d912994e8e4548913054a1d9c0fa93a2a6d323649dc93690949575e34b87cd2779575636a93b8aba71d543ef86ccaba317142a9551f8eb652b248dc7f9122a246c4a692330e0a0e1aa7dc7b32a3d40a63278cdc9cd740a473581a51e490a56387871d052952b623c94fa881b1034ad644a5848e52b439f824711b207c425254ad8e722364a5695acab97010401e828cab8b05ac5c155bb83ea1b32adbc48d0ed156a6a5295a90d5556d6014802d02ed56c60c98e7ca78b1f3c9e255ad91b24ee4ad4c4670859568e28395a188f213020c0c02d0301563e05a8180a7bb1f149ee51558e624552a02c7d128095616af486ac9e373fb47c6819b1e25398673081a51e35560e78f81a51cc9397672e8f17034a400aab7ce671e420694813405daade01747b2556f831e062c7484895912a3fec78a81a51cb5225644a8f55032638e2ab6ceaf1da2069471255679c0637540d28de282ab0554a37553784960c041da839aaa6b2e6c5cf86d7172954b60c98e36aa57425c0c78f46aa3b07f49e1550f8dae1d9aa7dc50709d953a61288398a383553c8e0839a825304a483f53438f8a4d0aa6ac3e1282153064898768a97b149c23985faa96756e405954b186a622c44aa54afaa02023c14a54ad88161c7aa55c70b0e2a12ea21ac435073552a63a38766a9473a3c800818b1ec54d0e39b86a926861aaaa4fc1e900614bbe97786a8a9334cf4a0b842ca37700a48dd548b97422de4a42c7cf0b8a1fb2a3dc6d503a61aaa21fc053087e00c2480c90112794ba63af82c2a1531c5c38e92e8a14b42a4776854d214951e614995cf058151de29385faa8e70a4cae793e8a8db57a4354946988c250d2362d5590d8a1aaaa33d175232b46542df518d8f7a1cd4a0b91e904664632a26c30721f20e72a23c0950581511637886aaa86b53c437886a8841b5564106918ca82f4cf403f8467278f) (ReplayFast.packedGroup 6 0x2836506930117554f1eaf7915500621dac03493c6a4cb2e3c03083af0a921f14180839702e620044f6903b266a1f443d996b918931f14ad48bab276625ec4bb892f109e499469c8abf18923552932c9ef17da312662493429757310c5d58c3f07ae4992b30c72f10020944af656458e6211f4a2455e1acb631b2a24c8012cf54efe6188c3f0a4a1a5c87e53b387aa5a1a62cc549267a57a429e87b312f225dc47e884f18b20d7c7d092470daa170435585bb273f07cc03d812c98b332049538c58a6031f8cb3050fd8b8a1eccb224d5385be5c4a19ec6a92bd24c02030c061067a329e41c8b8e97df1cf4a3c406197de2cfc0308ca70a4e5a825f7cb3f00c22dec3e587b32df927b629e939e80c3018459549eb87a255ca360c47d0c425a4c3ce860c80c32cfc1e587cb277e0cf43d9854900c20d7c3c5839f07421ef439a969317122b8cab9915328f225e436a86d711fa1aa43558b87290a57a433c86c116dd1e2e1af83cb05fa1f2c3fc967d0f16586a030cb15067a1ef49df8549077a5a4cb9280610a532364ad693b903e243f4014807704725b22030d3bf167e0f2c6a9897911fa25ec489892f05fa1f2c3fc87b32e162fb45f789ed13d61a5c3a4960327661b5c5e3944906c60d8429486b70ece1fa43b285cd01b60184af05725867a0ef43de96930e6a1524b9288d92b5a07c4a3c95d92bd200b4017871725ea1e9498293dd06e60472b92cae32e172cfc1e582fd0f964efc3fc85492e4a1794b93957312f25c2c5b75727a77e2e22b92c24317121d14b5889629aa755cc8e98d52a8f30b7ca3c570987960bf430686130c660584b848824ae4749441a88b8703fa2bf2b8ec1fd118649441a8570f8a4e1494691563bac761b3ab83c02b02ed5b4e36b87d1125a23f435c83430fd5596e3238de6a77f20fc19e51178a7a1944b83910e867b445c9df833ca9cf25ac4b2894d23e24d9a1a2c7d10b8a52141a28590a77f0f245954cd5ada6323634b8b86867b335441d911719a6335419e8cc7191a1f443f993bf2cb50cf63fe8c8d0fa21fcc3d9854929ce179465f85250b8a20ec668972311b61f7c31981271dc2240c4738955290a0d7c19e8c4f129635dcb17c7c52af3533c09954e7ad6a550441d8c150eaa334466787230dae463ca9d927499ab323488b83d719a94c3629e861529ce45ea946c24f2c5d445e59f928d0f664c3488b883b2af234b459587f905fa5b4a42bc84710ad5b4e5b78b89170e1b5ca2455798a7a5ad4aa086530e2a18540b08b2b2af235646aa8c432c831b5c926c909249a49d2abcd6d312ca44d44848afca22f4c345959117171e0bf43e887f90a9217945b78b872e1655e288bcb8d222e2e3aa73c47d0c61445e17e96d10a7a211498687b315c62e1c3a491d312ee440c42792a716a211f48c791170df20e7c1d18963162a058446c81f12e4a184a986d30d11b6194c3198b2b0a9217943fc96f916dd4c365c6884516562e3c17e96d10fa21524a7385e50ffe1eccb20863121865c3c98685c50e9a5c74618564185fa5b443e894e70f665c3c986967f0df61d34b7d85251861539e59587b30fa22e3c2a494e72d714c368d4964112ee1be498654e785fa5b443a787ff22aa08fcb2086f3279e18cca73564191a60e8c58a964115c55c9625b8950ae471c8c65f87b3199e1b5c8ce9721a61a255ab8fc3a70a3d5c663a28890ae171eccb85570f8a9217943d98bdb2e1e5c62b8ec48322a15c6e33c86ceae332fc45ed85252df55c5e8a382c2ae27091ca7a4d2d8a92179434b8dad0b8a34b2946d28d0f6615243158db12e262dec2938b2b0fa225344b58b8d2df65b4cb8ac83b171d5606ac08386ae272cac17e8b3eae2348d4b4889790df62532b2dc5270f66334c6688723231e25ac4b2894d27e647c43818ccf2cb617d2b87c5c51b595b4612183a52da248ac1bf53bf8f660bf46698cd10e46463c4b588fd277e5214af18cbea77f1ecc17e8cd10e46463c4b6892f067e0d0435c8ccf0fbe578c9df570dabaa49d2b85c5250b8a36b44a65709a20a0e1ab83c7e3088253ccb82d48d0b7d5c0e3808386a8e71d4c8ab9472adfb1914b7e570184620842b7fc1fd0d715bf61e482fd0ff2149c0b5891b0bfa44ee3838703227625a2b7dc7f3129625344bb896b28955426a848964adf30bf42e285250fa21ecc1e48ee11b5a217a48dc3c905fa05ac48d56f78dae1adab7ac7cb12715bce4a4912fa25e22fab78c745117d5a463fb882112f25a444bb564f8f82593c19a54498f661494a2456ef879a2562b51c6212225591e2929646abff023caff5527ab5257a4a3686a9087e1afcb51455791fa237c3d995270aad591642e88f912aa5912b76c3d923515a4e39d9692add70f4481552ff8c8e4bfaa2dc3cf0e9a0914a2d56e98dca05dab73c2d10ecd46f63a68645237954964bd89791226237c3b395250aa92f1e3938725178d576e4a689150be950560b587f927e2246c46195db0bf925161d2894528295b963fa8d47250e149c0b59399104a17f4aed8978adc71c5c14956e18e5e1aa2a25d44b231d5b7e2108410adbb1ecc2e783670fd9492691e92490c195b6e87391352a415b668c7872b15c54c2ea05930b29e55b5e3998292adab502c5c346bb8e921aea9a0d1c7109e4d04a3b487987a20e8c17d886710f25392b67c72b279d))))) (q (q (q (ReplayFast.packedGroup 6 0x5b644b6896b115223f455f8bed06be300c5db8c7f18fa0f4cb0a4abf8caa236a514d5e3069910de030834d0caa4622207c061069a20e43e887b30a924e5c1809177072e1c440b08547081e28a43e28393157e07bc21b935506b630fc4ab94bd1862351a61fc7b30a921fac5f686d50fbe0cf2207c54700c20c041cb816122ee095c38e8711272e0d3441c87b30a9228a431587c52d6e0e4c0f7843726aa0d6c55f840f0fbe2fb44ab8c311aaa310ca8e8d589863213c9a08d3917c92fb6a42966b1a5d103e400854f016a103a55fc8010fc202d4a314a2980c245dc38b8301072e4e5c1a688392a8228a447bc8f7188528a61a6806122ee1c5caa0854706020e5c9cb87b30a92283446d88370f320e4c0f7843726aa0d6c51487232e4259aa514c5471711283632a834c8a8f20ec1a6440f8a8e008c210840f268612ec235943491ef0d3441c83d314190d361a68b8e886f03e447188f7023a100420ec07505e90e4e180833901f253da1a6c34d00c20e4c1d995050fa220043d98549107e10dc39e824b27f244acacc8f4b05ee1e943d58309103a30c455f86292076180c30383d72d2e46a44bc890511fa2e2420e835f1f42580c36a833d170d10762a48a292bc200c4a938411083a2fb255fc1610fa21eccb498abf155a1f443d9897717b62dea618c73d103a56645f782df1eb6449c0f680ad097212dc25396090eb250d4035846128552afe6208d4527662f6c4bb4933815a05e221bc06107260d3441f854907661fd4a8287bd0e6a505c99e843712660e641cb871704ae0bdc3d287ab06122afcaf492f5288a01ec09685ef0b76335255fd5a92bde3202499c06107260ecc1a68549107e10dc39a87bd2a0a4cf4209845d282e2afc3d287ab126618a430196c517db57a4b82950c97b7471c29385fb0e064ef255fc06107260ecc1a68549107e117439a87bd2a0a4cf4a0b839523361c7449986292bd2180ca6b8008926701841d9883f17121ef4b498aad16f6149c4994aad87ae55ca499c161155910de3de83b32a0a1cd4a0b845d100209448fd9321061210dc314921f091b1d648c6820d25d110de39a87bd267a505c251871f0eb246341069447157d0d361eb839300c20ecc9cb8437266a0c043e0883f072e466c8bb8257069a24cc29381610fa21ecc24693b3155b25dc8e389ef8c8a17da246c301072e0584b5b87f50fa2283c62087452ae65bcc4bd897912ee30c449788fd238e4f6c2fd87e30e0630fc4a686b9067e580a1a6c54900c24cd4a828301072e45dc12b871d0e2208fcb5b93970fea1f4440086291756181430194f70f5a074c1a687910a4a12345f6874d276625ec450891317121c943848c1f13de2f6c018843b1559307e39282d12b6e09b25f6c80118621f8ca368aad89e24454273448d8fa2307c67c8ced27661f8c4bd8cf7125e5bfa1a6c061272e4cd48bb823f0e2215241808397265a2eac1eb94f70cf20d343fa87d110021ecc189874d276625e4482894d27e62e2424682d117da27b4247d65b17b5123637a95251b2e042c1fd916c869b1fd43e880610f6615243ca879316a20d34189874d276625ec4bc891311be2e243928709091e12342a887650ed2171436a86d705a21aa4af49650869b38241a6833f1bd24b4c70849338f825adc3e88621155a30e45f28d4507aa1d349d9872705a225ec4bc88a9122623f4499876703ea07f436a8d4326861b3407c87e32c9e348a930cc1f0c8a4b0a6d4c3a7221236a4a84511581c644ca1c9c393171d32066408abe87270e4c3e88d2dacf22e32640d6210061316621d841098934eccab98c4097570c240b98396957f1cdcad494452bde01a40184a0d8a9217948f293951a611b163e8896b12ca241487393b32cb630c21c9cb7b108a1cbc03088010a920e4c6248b8f157e0fd41d89661175628343a786c504aa487a506ca0d171d2eae506872f0e9e1b9cb464abf908a0184894854900c221141c98c491a5a54145c78abf141a1b16397874f17561e643628c5897571b9c3a7872f25ea32049334abf8a920184696903b2a0a1fd439787d10f6611f45d583970f3e0bdc3d583092b5257bc30a9115006218cc9df8abf13de0f54b674bab8fa21ecc0b9911517564ecc4bc8977120a23f442795e12db20d7ca428d30a22b1cbc3a786e7222a1e6436295a92bde1b3c0298030a22b5884366867904161ab403891149a5b5414397880104a259ec99094732c8a121c3cf949898932e3c0309397075e15243e28301072e05cca7b867923ca45dc38b903b266a1f443d987f5189218c462c87e51756153c1ea93b30a4634b47b7905d24c225da62cc72f0dce58ea624c72f0f8a56a462486e70d9e014c9a14393908a1cbc03085492cc249945c7839307ea0ec462c8a0d0e9e1b9c3f192670d96320633c958498b314f4397880108fa28343a786e70fc61c7c9338781071a19e430984a90d5928363e887b317560f549d9897912ee213cb6c8c8106be0be4b914871a83e25aa1c9c061207615241c98631141a21c400c802102e6438a506c72f04960bb4147829303da02cc03a80e506ea1002438c0610a925414b30872f0fa21ecc506879f0f4a21c45d58c5927650e4e88780610fa259843d9912902e640eca82872f100228343cf83932b524f1a506d03b2a0a0e5438b8a0d276625dc42796d91719) (q (ReplayFast.packedGroup 6 0x33b66638cd319da33dc5d18cf91a471c8c3d9918f12d623f446f83010f662de4a45834519f70d6c085916c99f31f443d98b79163e049c1af82f92962522a67bccc719a633b45d18cc70c921ecc3918cf7231d22ae12588aa99ef25ac47e925112da24bc29e87d10f6633e458f835f05f2580c3f68353172e170467b4cf98ffe0c049cb87c5062627b4b7f8b9699db33b466c8a0d16ed33b666c86490a7a55cc4bc88fd24a225ec49788430fa21ecc889868319da2c741af82f91f420d4ca9a8cf782461f8c2dc4ced8ffe0c049cb87c5062627b4b7f8b9499b31eccb8c4cd39086334c1eb8b9c99a7210c5ce884319a6335e5068b7299a7210c5cd88430f66333a641c6492c4a320a667c5812c3a1ca48ea9117172132ce6638cb307ae2d2265cc6492c4932ce6598b48996f1d0c8e64cb38f66334c65b957312ee213cb8c8cb912f224144bd892f2cb632cc66783e322261a1c24186490ebe58942738cd9085e335636b891c999f1c94ab9897911fa25ec489874522261a2c8e6911719b132de42187d10f66337c65b8729279e47543198cd72c4a333a669cb4922161ecc6698a0d2e32330a669d10b1086333a659ccc3254e32ca668c4210975333e5068cc0998f01845954cbf8f66591a65ac5270c8a4ce2653c35f275d32360938f82982b1cbc601c7c5293d2f1e433851e8d8b149c5f6448f92ca1c0489a9198869b1b5c0fe88a480c30d340308bc7069a2e3c41c87b300c20f143e8848f16f6149c620834d091e2e3c41d8cd3182a3342247cc03069a01845e386c500c2123c1ef83c507ce0fb441a882f0ffe2e3459f89b713662bf45c482fd0e465b44b668ae3162a07c4a7a9489049a09243e2952302ee437a63bc245101931263af93e498070d346534bc787ba2e3a362c83b091f2e3c1a6c34d0e6a1b141a6848f076601841ed87d10f661ef441f83eb178e2dec5c48b150a4e19143a282f92d212f1e03083c518921ecc18092c526aa042c5bd8b8915fa2b8c293874505a21c9ca9246c5869a1cd436248f784820b4413646c5869a123c1d9806107b60f1447b87bd2d260fac624897911fa1b1403083c5189225ec4898301258a207c5c48afd15c61d145e38c772dcd123e1a68735091e300a640c1f111b212dc146448f91ee0d3403083e7091d1b163d98b89162a1b1461c8fa0891f1fec40f806107c61ef4b49848e98fb1d64a8c4c498fa2312263bc061078a1b5461c86a90826592a621c7e30679123e03083c517122d443a295730e4a25ec4bc8913120a123c61c876509e6129424195ed0ebe0aec7ae4c398daa1b5cb6a4c038fa21ecc59f96fd16f523de41f834c8d8b2dbc58a835f2909129688b8b86869b207c1a68844891f596c5b7434d80c20d341ed8549091e18c43e887b3094a2f0c67d8c4311ee46f48898d46894b1f4403083c512ca1b1487393b324c2444c61c434d894a123c1a68d470a9218c488988f6869b2dec2478061078a1f443d98bc312ca439c8d48701125218cc89a85490c62444c1a682fd070e120caf54bc3a54e2d42247c7d11a5a123a252c5f1103e1f44b3c8c0319a5123e03084a5091e351c63b88f6891f2dec25287d117864ecc4bc8977120a213c63e87510f6647f469c848e98fb018463bc7510a7a1cc432891669787018425283db06251296252881f07c601825dbc86718ed12961728b7b171a1f4403083c50f662f0c3a982fd2da22edc3ff8549094a2b8a5dbc7ff10f2455c5db4bc38ffe1d4c1e2967f22aa2f0c15d872b279e18cc93e4c778a3e1c044064c6d85fa0e1a627c7d10b8a190c9bd4c4185fa1fdc0b5891b2bba560261fc10102652036406837e98630e948f54c1580c20f7c60a8cc70f661c8c8c7896d12d624bc47e96ff199e1d6c3ef8c31197e190c98a4c318fbe1d6c1ef8657281611041f383eb2a921b54369879d0f563e8433c8333189d289e1d68a271099300e17e87d100c20f143d996e51abd2fb6b7d86f50df653bc8c74be582c22422514c715058923de6988061078a23dcb2d8d30941b596c47bc647120a5b1a447c745111d103e3aa87df2b750d3665a8cbf0e52191c9e7406180c22caa1a2c7b32ba101861a68839171a15241a6883900c218ac2074061869a23dc46d806110761fcc1a283b1075e0e7c3d996d912da25ac49788fd141a31f463f8a290dae5ad4b2a4a0d86be3234b0d440f8f660d1403083af07625b644b6892f12d60d3447b88db0fe628341cf883b07e6103c514cc7d18fe5bfc6014a0d869a1d740308251068a0ebc1cf883b07ea0fcc161840f03ea31f435c8c7e91ef01841a2834d107228342a4862b0fe60ec41d7839f0f660fccb6c896b162a103e3e8835f1b450d161a68061068a4fe43d28cdd081e01841a6834527f20c248958179013a20c403091a3068910de3ae922e881f01841a293f90f4a5acc1a6434580c254141a688390fa21ecc2a4840f086e18ac5c687f32db225ac4b28a292e1e0d1447b883b17ca05841cc83970e2e0bdc3d288370c66539a5f2c5490bca47c447e87f3069a1f443d993e128ee18cc38188db280a21741098bed18da0cfc2e2906291ef1fcc63b8da917c90d16b87896b11fa24141a687d100c21eccb2f918905ee18cc4a694e71b620d14691443780c20d3421b83970a8f1e94b594437869a20e421b8a2911ee151c207834d0f66) (ReplayFast.packedGroup 6 0x171c5b18c4316b931ee41f884103b60f2c3e887b3198e172c3de87352d26321cab9897912fa237c47e8557248e21443f48cbf02160d6c1af86d50dae335c19a87a5067a31ec5a94cd78b961f443d983cb2ae625e447e87e90dae2c4488b8b16990f1ef439a8cc70b961ecc3e88c8719ae234c4bc88fd0fd21b549dc8ae699af1ef439a85cb11a62c644bc835f248d321e1e5824319ae445c64387491721321e1e587d12352258c4bc816111be23f48878cbf16e531263fd8c4898f718fca6e4bf388ca15f25f4c42f0d9d2eb617e83871212090c5d6481b890a13b23c5c11901011616123828e83b716140ed839f19f2206c57583bb1639076e1cf83cb05fa1f44b3e88fd24a222bc3c5835f0f6a3e8418f831d06a60d4410e81db10ea004a0edc1bd03b525fe2e386648b0b16141cf88c1246625fc469c63f2469161640d839f19f216145c64383870644148a545859a3e44e41cf8cf90b0a206c4698be902d6206c2c2839f19f2347c89c88d317d21f4417e83cb070248cc696897f2ae648d48e986331a6214d42ed94f3190e0eec5f94be998f60eec5f448d3873e2304919897f246a18cc12188d30e921d1468f913919f2206c66f86411a6214d42ed94f310863582698c8431a75337e1cf825b19f2206c4218cde9a5b48cc4bf88c7123214b432088291a531bfc2fe4d1f90361e2c1cf8d2919f2345c4218d1f0e8a234c12183bb17b133e63e88cf89a53206c3c5839f0fa216146338cf98f62123a2c2c7b50b0931fe31b928297ef14d45fb4c058a6e33e25fbc5db29e5076e44b81da90370e7c3c583bf077a206c3da8d2d18fe14dc694481b877a0efc1cf83cb05fa1f44b3e88fd115e1e5c2918c0517ee1efc63f835f1f420c7c18e87ed0daa042c0e985c10af2206c8c34c7f908220fc56a82431182234c919874512fe31fc63c863724692fde1cf83bd077e1e2c5fb8d2d9762090c4698745107e318a602c39f0fa20f2c17e87970a4659f447e88af180a187c3df8d2906be0c7c488c7ed02162442694c61f077a0efc3e88cf904862b5267cc4832e1130161cf87d107960bf43cb8523077a0efc3c58bf71762120c12188192e112fde1cf83cb05fa1f44b3e88fd115e0d7c7d0831d0daa074c8d34585873e1f441e582fd0f2e59f447e9251115e1e2c1af8fa1063e1fb41a980f108b216140a14bc78f2217ea5dac4410b7d1e2e40f8bb5178e21145da8bc700c21f443d985cb073e0f2c17e967d11fa1fa436a87970a4a149c2918d2d0a921e2c1dd8c050c622fdc5f48d290486502c46987491a992fde241911317ee5c22602c7510e6214241fa87808f172ed45e380610fa21ecc2e5839f07960bf4b3e88fd0fd21b543cb85250a4e1e2c6968549180a31ec63a875305ca33e40dd85092d712ed65e380610fa21ecc2e5839f07960bf4b3e88fd0fd21b543cb85250a4e1e2c1df83bd107e34c44bb910326de23040b08bb3221e2ed2698d57323a631c4a058b90978f0e7c3d98d2d07961f4417e8bc71082210c69883bb2d36337e5f48d4f0486337a698c841178e0e7c3d983cb0fa20bf4b4d87b31a5a1e2c63d4d2d8fa2123a691d65b16ed33e61bb83c2980b1f4417e945b0f1630125e3c7b3073e0f2c3e882fd108621043cb878b0a4a123c5e38d3b18ea1d141dd88d317ef090c5f14bc78fa20e7c3d9848f1082210c3248bc7077633e45fb824311a61d24b128d6099f30f2cab9897722065ac49b74bc78fa20e7c3d9848f05fa1e2ca2d87ff06ee0f0c60282470e7257b2247c2fd0796219c403848f178d33deb8c943d17d933b65068c7499bf1d144694cdb8fc61d643664cd9973654d48a94cd380ee5842666c27104fe1c7a665d289070d32de3a786ce989f2574497927490f3207c6638c4f10f22e0c1e58cd910862dfa43cccc7103e313c43c8a0d16ee28341e588430f665c645b948798c920f2c42187b3196e21e4641957312f223f4b128b1d2a6a3e82662d117172933061e5902b1639320e4218b9a90f30f2c42187d10f6621e4b8c910b18ba1ca48ea8c82996f442c42185491982331465b8ccb2b5a007401195b52c71332e1e5864915d62c14b12834d172932de4218cc1198a192465b83eb22261a0c343910f0ebe16cc026809502ee00ac00c830501fe03e4a1f8799066932de65b868b222532de1e5957312f223f44bd89130e8a19243ff88430f661524b12910f0ebe05844b186f9048632dc9b48bf2998b210c5cd8cc187961eccb8c8cc099871a149624cc18796333a02dc74d00b528361eb8a0c996719349cd4c4f9966331c42187b319a633046668ce119ca3314391918f12d624146274cc18fa21ecc66087451996149cb3c8cc30b8a190445f8979120a23f4903948506825a42665cccb07ae3362660ccc919be5a2c6604cd3998e210c3d98cd307ae33846728723231e25acb698cdb0fc61c8c3d9918f12d623f43e8864d19da11047d087e90fd6314c2e0835b29e648ec8ba85b70f3a4a52669ccb3198e334c5a44ced8daa1b5ca058cda99a7210c3e887b319a65c645a34cd3999259e466f4cd18e6e46fc66880309967331c6598cd319da33dc1eb8ba30f661c8c691918f12d623f43d98b1f06be522a67bcced198e334c1eb8ba3198e192429e83c5175640eca8287b30e4627544ec918f24920f4c4b5868306265b4c9659629172d))) (q (ReplayFast.packedGroup 6 0x196c3e087d105fa0d7c29589790e0914ae3da865b115e23f419087ed021617042e585c716d22ddc3e18535231614aa488c2470e721f1e3ff95ec8e0b4a1c91a452b915e23f44888320875b00541e587d105fa1ec46aa83ad19b22b842958ccb15b514ae6aa8cf9130e260c1d18ad50f620f2c3e882fd08fa2fb443687050f8e148c30e86f90e421bcc8c091a912c6172c295897912fa05843e285570fd21fb4428861506c60d84319810d2232199443981b308ae4832442c74f2cd91c161e582fd18f50eb667c83a30f62076c1e587d105fa0eb4643870519ee358444286f30e52336c8d44d6199962c3267bcb5519971ca4442c4830f8d1c1664387ff0e0a0eb43d881db07961f4417e861d0e7e332c9dc87c503e2236464088852b52538423382ed23d209344e08b6519ee1a144f647c797da148c9e7918f0c66259430a90e7226a1f1a665cc8708fa1c1430e82fd07961f443d88bed0a4621b41d68cf9074600540ed881f06ee4fbc58782ed0b961fb41ad967f15de1d3402d81610c2a18cc1f193e72231321e3e8870519f2005432d87c10c5618b488683a30796332c58947058f6200541e587d10e0a1ca4466c63f279d1c163d883cb0fa20bf46438705119a2d2c5f6852522262d32466c705190e1ffc46681db0fa211f46a382ed29ea08fcb8487ab0f464f7419792c49a8f005432d87c123c11c1664388cd075a076c3e885371a8e2d5417681f129ea52243824d47a21a2332643c8cd075a1ec400a81db07961f446a3910d10da321c5af85cb2baa1fa2643c3ad002a076c31b8c8716ca48d44bd892f2772354c36a86e715ee49d45b14d4796aa2d3c31b923519b725ec49793b91aa61b543738af524ea2d4a66cc01507961f44665c16b2759233667c83a30f6200541e587d105fa2c344668b1308fa31ee5f685232e12183437c96ba919b33e41d187b107961f4431b8c8726222c3c43685231099223e98f866490db255c4aa884f21ce512a426c7c3254a10ac36a93090ae91f1e8d481612e051e5e0ae84008f171d449ea4705847e5c222f9c637279d0eb63d8837d87965c6200ac7c1103e17cc3b08015108905be024804706b105b69dc950b29e900561e585f31ac2223c12d8797002a0f2c2f9957312f61f040ed87d105fa273c4e5870502de05b41be8b1d221a354c5ac8b050e4a11cca2d8c7b075a1a6434d884c86fb05b40b789cb139e15241e5957312f223f492888af0fa20bf41af87b51f420d4c3f686d50dbe1f0c39c92a50d562d640e9872508e60c8418e814300260df48a4886d0d324dda382c7c103b6016c58287051aa62c72382c2fd079655cc4bb9103070e1c1402d8b0512f223f492887610fa21fe41af87b51f4250141a88cd90daa14b40fa8cdb16ed10963e385750af210943c5488f879617cc6b08797079617ccab9897722061f0443cc2fd1a8e2baa3cbc3cb0be6358400a87c122722e0a00ac3cb0be6223c43c8d610f8200543d98b68802b1f04665830d04b62da41e5957312ee1d143e087d105fa149c9de8797139e272c1d687050d321a6c466896302de05b400a4ccb963a1ed43e896fd16d121e61e585f30f82076c1bb8879199635863d8971899971f045b4488f8be61f040ed87d106ee223c3d996fd10f1223e1e58b690f62460444745f39b522e246d48ccb1ac233e46aa87b103b61f4457393ef0be6354c58045f387960bf46d88b7f0be644345aa4db180b6058412285370c2e483cb84870f0e3a12240f895009b5335846658da910860bf43e883cb0f6217cc67c83a31aaa2b8c58a910d16a136a66b08ccb108633e41d18d550f62076c3e88b7b15c62c541768da92e262bf2252c647094a2dba6d4d3b300b625dc0b0884f241e2f0a665cccb0f822e6a6d1d5a506e919d633a92ac99971f044218b8c8be71ca49e792a717da17cc4b290e7226a332a6b0cda31b520f2c3e882fd0f661b146b04da98f82076c1bb88791b472d846cbc84316c935863e08c83198d357e241864b0c2935561d28cf89a9f1b546218ce89a87310c6894cdf8e2a130a643c7d10f66321a63dc7f90e9a091438447c198f61f041e58cdf1a8655ca513c4f725de1d923e0cc7b03b61f0446b884116a211cc66f8725079655cc4bb910312f223f44bd89130e8a200c17e873525da2dbc61c8767059a351c5718a2715fa5c4c58a8d4d8f6a3e82513cae316a21d141e5957312f61c9423989b112ee440c49781db0fa20bf43fc8299048a5bfca2d8909126e2e1c0b7816d0f0a1a6434d96af20ea289c0f290809a8f090c4b44c7b8796337cab9897d10a225ec489874503b61f0442088d718f62dec5a7872509ee1d9436a86d716fa502c5b6863b12fd337e420883f19be2e2431b92351a8725dc8e39103274d34c60f894ed11b1347e12694f48f830f2c42087c11a3e55cc4bb91c7220634c49d38b609a631f0463d8b5e9a3f1f0441f8b648f83210463d83cb0fa21ecc66385cb190e347cab9897911be23f43f487ed0daa1b5c1af8b1316fa1f0439a8cbf1a5b502c5b64d1f8fa21ecc4208cc7190e337e63d883f16fd330e44281f119020934a7083fb1985321e17e87f90c6e149cb884c7b83b631ec30f845c98f720fc42081db18f6321c66bc7bd2d25321e1e58b652ae625f4428897b12261d143de873516c22d2c31f872509ee1d9433286d50dae) (q (ReplayFast.packedGroup 6 0x313e31e8ee08e0b1c142928c4a944f1884477c73b09651c163d980150fa20bf43fc8705129a31ec4b58c4e8e0b1c1403085cb02de15242f280150fa21bd438186fb1b8e211440a8811198221e44778941180a289c5ad4cc182de152438285e500c2172c4228dc70e06312c00a87d10c4221e448a8943170931ee00a8c7b1745321e3e2852e98f71c1403087d10ff20bf43de87350a5d301600a8b9c8a5f172c3d9894b0a5d1c160b780150e0a2ed62928b788e0b1ecc00a87d105fa1fe46028bb50e0a25ac46f88fd129a581462585c5290a46742a8836306c2114c643865b0d0e1a0c3458dbd18f63622643d6050cb6371c34686911b82362c63dc0d913ae4962602cc050f6600543e882fd0ff211f430c8bb518961714627896b11be25342a88dc708261a3439b84ba989f463c3918b9c989705bc00a8b78976b00545da4be587920e1a44cc8df11fa32fa0b7c16f10762f6c88b8899189601840b78bdb0ca61f849a488030a921f44627872329b225ac4b288fd226a495c36b930d17ca2bfa627c7b31132312c03085cb109205bc5ed86530fc24d24401854905fa4c345c88b01163205841e389092da22314573892f2e19312e41e816e988f1cd4ad44bad907a331a134c62104d122665ed816f0ca61f849a4883d107220ec0308bdb17362c144c18cc482df22640b787b3002a210c03085cb175a05bc4218061113200543e882fd17460f24b688aed07764ee46a986d50dce2c1c92b8c4f172d2eb65d18849163d226641f816e89670ef4259416f8f6600543e882fd02de01842e58b9d079222645d1872310925b44a6c8b1f175a2bb244cc3c917b600543e882fd0b961524b518b5b0e4a13dc42a8b970f7a1cd462186d524ae23f444c416f97b6005488583c9176a00543e882fd16b61ecc9538965226a25ac47e87f92da22bb40b78b1f06be0e8cb1b961a82df1ce43d98549077605ba42ac7430dae21525edcc0510762f6a620c3df2bc52f6e5ed8b7f17b6301441e80610792172c3d987d105fa20e45c196d10e462124570918f175a2c4a602c01517b62e125f6c7430ec92f6e3e887b30a4e1fba5dac84117452eb69dc896b0daa23f492b49838fa21b5cb7f92e524ad258e3fe87e10f5a16fc8ba891182a2234ea67812c9133250449188c30cca1d94335870103120e1a43cc7350f7a172c3d988df11fa13e242ec4130daa4ada42ad51b24ad21263e8835f074651043f647ef879231023e0c2fd24d51c168c792a70e4634022c8cbdb12ad14be42e895711f213e6b219256875b1f8c5da41f9a1ba076e38790e482df07c49dc88d92bb214a484086d52bd21c5c12387eb25ea0d6c98241638492082a02dc7c32ad500563e080150cb60eb40b1870507961f041d6816312ee016c88188791705059e3a884ea82c70eb43e087d103b6058c9d98b0482c70f2c1d687c100b6076c4bb9103175a05844bc890502c6483c5b4910f1a45058e1e583ad0f82016c0ed897722062eb40b082fd0fa225e4928816f12fa2144482801513962c145ac910f16ee18ec2e386650cce059c0b1921d09ea13e497f81b103ee07e442a852f109114ae27b91a0866b0b44147c4f70e4a1da20edc01511a625e447e87ff075a00543e087d10fde495c5b485371a8e1d4c0ed847d0c3a260cb8441db9a8e1ffc29587ef1a8e1f044bb910300b60eb43e8801512f223f492b8b690a6e24144bd88f107960bf41c3919902c22bac6608b590e5a076c3738b950e922264237910f0c2a2ddc31985c7024e1fa43c3859083b70eb43e08b590e5a1cbc3e289d1139a0b943a9801503b61aa435587810826108c0f484f3066a158c24d8265212a443c14747ef8daa351c3a982e50fde1cc4b4647ef9a8e1fbc6a382e50ea61b544bb910312f2237c02d83ad002a1f045f68b690f66172c5758cc116b21f1439786a912c6104c488855097db0bf41e5897722060e1c0b08d4705ca1d4c36a897d10a225ec478805b075a00543e0853715d633045ac87c50e5e1cb43548781082613cc249846f221e18545f68b76866b0b943a987ff2b9257d426a871d09120b1c018868507d6045c19a4bed8c6625fa5ecc7450ec9260e11f915492c70b943a98977220625e447e88df00b60eb400a87c103b60f2c3e8879d0a461eac29e89630f66172c2a987ed02160d6c1af833519d9258e5ec872f2d864c8a488c2fd079625dc881838702c21b544be885112f623c402d83ad002a1f043fc89831222258c379849308262f642e5863f0cc92f665ec872f20561aa43e28c66930713cc397878092c71e444be885112f62444384872d17b214948878be2922311bc30a86330cca172c2e3910f1a111fbe3ff852b847e1cbcaf6428f8b8e2dda02dc3ad0f820a3c2958b05075a1f04ae2805a8a570a3c488897911fa0eb400a87c10fa214ac3f7896327721b5492b8b6892c70eb43e08b1c8fdf1ce414789110a5625e447e83ad002a1f040ed87d10f8656a458e93b903e2236436a8423160a091402d8c0502c215c488793dd06620d6c1b987ef12c6171c554496391b24ee4233868505ce347a488c3ad002a1f041e587d12ae646a491a93b31896311c31d86e7281630da295c7b506be0eb400a87c10fa225e447e87ed0b8e2ddc58296b100b50a3e1d687c103b6354c58e89110e72076c12382df051e074c14983ad002a) (ReplayFast.packedGroup 6 0x191c4144c038a86151429b870f1805126e4b2880a892b126c37b8494a417482c0da5447865215f2979d2f312c9208e41194470f125162a23d1a90f06208aa20c3a5118150fe1e58d92a87b1c8c40354318fae5482a15c789100d49a61e387c103fa49a41525231848e48c2a0fc7c50cf2082c1178332a7df52fc1cb83990f3e1e9418487110e2e095c99e92f5081200c29f3c30704aa0e729f2ce8d1ffe062c7ac53d5884615f2694d0e723e214b43208d29117d4d8640b93610ecd4f1e08f9587286148c63ae9230a77f0ed4a9b830127ba4b148868154a6774cec2fc53af8ffe57c26aed3af100d35069728d5d0b8635029dec7c5008200fc19b53b38f8a0c04b5b9532865f1f14199832f0671300e244847d18054ebe9158384a17b198485e53ad87ce578a9cdc061165d4e5689a91f1274d4dee0b593e30f2a17da9bcc52d02d617f29bbc3912a9d48de3e7923690fb1ccc43e536f81b652d23f8c1b103660da22e7c5cf2c4e1fc29b4c1c704b14d463e6954ca6831cc428c847d0c3212ea98cc96b25d54c5e1d7839aa623210c5ce530b80c22cd2984c83b165d4c063ce87990cae4682604c3d71811305e1ec83d1182d47ae47e91eaa5e7439c8ee52ef9976005464e52e7a3e24c62972c5cb198d4b7623992eca5b710ec27352cb802a2cca961c3a516714a7e2e38592a53b4e5c1895295a8162d0283ec3d10e01416631f93fa9d1f41f4747829d20b14a260bd946504960a4a3c7cb0323ba2cc2380c827104a1c043c751958f3a1e648ca85b4a50f0f5cb8c516987a245a2935c7d52d1549963a288269103049c4405261907a2e82917c643251548b621e92f4a43f19548e6521d8cae4d22247c7d7091d0e1e3ca83869d1347c489a8e88a4371f2c902c74d2dd947ae3d7879d261547362418614a37b1c8ca6c51a18eae55228cdc72323a946661ec9718a31b0f749928717106d462e1d78396a30f4b5c97551818e6251228b3c64b24e1455e3e692e7125545563e687230dae55424a4c7230d7254ec8c748698c8221a44a4514b8f96514cb7a5149967a018459450fdadea43ae27b9130a12b1edc2e587cb264d418e3ad84e69f431d149164f5d89ce3d2e22f84429dc30f7cb5a4e11812a05da6e5c2ed2dad3706394878d0f064a749414db1a35a4b7441289190f1a31fa490c921123e471c8738c7f0f1a20926d6c925236e4eb441389190f061bcc9794da98c761f5449c4da18f724f3a6cac5370c2e18326c7c3bf2a61362e12787c69ac318dc98b4d5585f21eec4a54d53904e20144bb4d47887213a2691c027005605fa156c22d03960ab41054d1fa54622fa684c15322bd3406184839c99f311e428484ba8a0703642814cf7816e4cb412b839a99db1fdc957852d25b510c6225843099b7190c94f4cd984a2486a661c7430d6d330604980b681eb03d49f940f181e2529a384c4730e110e0e1e88382990f1cdcaf74c7b84aa5132637c7ff22a904ae033812a8ceb19d46ca4bf78c9a2fda442c72f110919d63e1867498d70eec6a94bfb8ffe27b235dc7d30d752f6e398966486231ed4188458f86e2163a2c2c2df0b092ed639e90e491f71b9c95248dd827e529a44bc2fd2e3a1f02424c52729ce201c37a86f7129a24548754705805609622c7c2370661105e3958c3083bb20d47c2416f87422fea030c8490b1e077429285270e0a05bc3d987d105fa105c635883d107601846388723231e25b44b589651152494447e913524ae1b5436b8c6f0eaa1f7c36681f50caa236c9a483c518020d641228747240a2422424c58f03ba1e443d987f906be0e8cb0f44178b1e200c0ee85230e0a152441e883b00c22f6c34c86310caa105a34dc3bb1985105e23e858f03ba1494291870502de1f441bb86150f662dcc391918f12d61f1439b88fd082e495c36b8b708d3319549a8458f82de07742928cdb0e09105e3fe87550fbe59c20eec70502de1ecc2a487d105fa23ec4018bb519b201842f285cb109231ec34b86f50d321a6c6e3918f0c6225ac24588df120a23f42a892570fda114c36a8361082e237444b81dd1b1e2c442c78b1698f71ecc3fc894d12d6312e8c7872310762c625dac7b30fa20bf447d880302de152466c80610bca172c5da86f51b8e463c318896b11be23f42a8925708261b549bc4bb58f661fe44a6896b231e1c8464348fb8e0a05bc3d9854919da23ec66c80610bca172c41c8cc1176a31ea47dcced0df61bd434b870502de15243e88cd900c217942e58dc7107220ec3158631189611f42e587fd0f6634dc69d87c50e6e1d5467b86d524ae25744ab891311f61d942a884f3082619542d994cd097d33de3ef87550d9a1aac33c83df2d6533b63e887050ff20bf43d9894b120605bc66c8061189e336e41c8b7699b320f43824ccb81ae583a5dac835176933063e882fd0ff231d41af87ed12ae252c6d083eb18f70f246d64c4b8e0a1fe45da8633106a5be25dac63d1b95163e3aa87df2cba1b3421786790b1e18cc9a4470582de00545da87050f6600543e88c4b18f633044248ccb12d6237c47e85510fd2104c36a872f0d521f1458f4ccba54e2d6a625c7050f6600543e882fd0ff21cc463d8c4b198221243d98b1f0f8a43f434b86f5172e5364373896b2ca61aa2660ccc1002a2e8a662c2ed2aad330641f870498f71c142e58843198d)))) (q (q (ReplayFast.packedGroup 6 0x1560ec8739008a23a47234003808a391c0248f3b05620764388822d228e0154001828d01ba0234876400380aa07641458ded04b6012479d80451c8e0ac47a482990006015c16c405580923cec11691471e5e011472382b11e92015413188e91bd9015602a822d008a391c0248f3b057a07643858f7d13e227d413989fd106e1f844fc916f0dae3e2a139c049009646e202ac0491e7608b48a38f2f008a391c1588f4905320764387800300aa015c6bc876122a21cc4a128ded04c60b6a116c1d90e5e3df40248f3b0d8e3e2c0228e47057a236c7b882b11e9208b43b1827189a23e02116ca4b07ae2b220ecc0451c8e076406080451c8e07640718f8101ba37b40708f4900ee012479d8f7d0416084433c81cb0d921b1c79782911f161e0413189f5000f001c3b18f4883b33df46bc80451c8e0764271913283b3011472380491e763df46bc82b9056d001e0248f3b008a391c6bc8f7d000e0ab415b40078ec2012479d80451c8e0ac411680e105ea001c1fd8f54800f0a0c6f680451c8e096c001805500ae51ac7be80071af2096c13f82b704e609c40ec427f84b60a0413f81d99eca3cbc18a81d898e731cca308d9085bb1d8c22b82dc865b50e43e2832c81fb01ec03f8121023a1f1407e455d8aba15b43d64699aa462d82281d2cb173d0d9e65c8b3f0d322d2431f8367168657b41b38b430ea21f1458587af263625dc281884f0daa44249538ad9166e1ccc28495cca6371a645a491eb968a1f2c8f588248a0732e459f869916922d143e5897911fa495ca0243678d322d245a287c516161ebc98d8b410dae140c5a2931b16821b5c34c8b490e8a32e459f836716761ebc31b8b3d222620445a3872322aa463c32e9538a6371a645a48cb9167e18fc1b38b3b28161b5434c8b49168a1f1458587af0a0757bc8a5436799722cfc1b385c716890d9e34c8b490faa32e459f87af06ce2d0c6d4897911fa2d143f486d716821d5c98d4367968a1d8434c8b490faa32e459f863b0f8a2c2c4cf89a10f5e57c45a0922112f225dc4be88fd109e21443f487ed0dba1b6c1b387bd0f862d1c59c92a72242140c84a55f18ea24c6aaf6c83f168d4c6e65c8b3f0d322d243ea863b0f321ef43e18b4716724c544b5897926365362980c7d71641379e32b94f28d332d1465c8b3f0d322cf43e18b3910762d0c3d7879925ca1ef45a3872322aa53645a0896b120a57b49a49301164218e46f38b3aabdb1d6c3198657262a2cea34cc7c30d3154f632a92ac8d332ce465c8b4525ca20ec5a187c516161ebc3ce869910222d1c590872306be1f44a9e94d8a59f0d7c9674cb9997220f45a44cb9968a32e4a02c7c3167147ae1eb8b2099731f2c3fa87af2bda57c459d87bd168e32e459e852710862d0c3919405231e2d048f5896aa80b1a5c3e28b0b0f5e1c8c8c7940512d532e63de8b472be22cec3d7910b19722cdc5a08729254e47544b5884316865b4c59055f1abda1f1458587af0f3a1ef45a3926b167a49c459b92a712d623f4a4295ef86be2c82af6d5ed1676283459055ed8f96192459e96792bd721045a355e19a9a2c82a02d405164157761ca817aabb3113490642b381c20acaae8c0f3294d57361768780ab77112c92c55b7964e005459d55999612005458555859346272400a899c81e304dc0785581908606e2aadc3a5100d15562928554aa9f19fc0dc468f8d1e03acaa6c15b0371552607281b8aa83055c23485ecaa6b159c315553381be06e2a93c08701a6028a159c2b325b10436079813f021946ce3b391b32879339617e82431019322e58f8bb997460e8c5a4416f977233940b78c8a98a72bb45a483a517452ee65dc83a7074a314a907c3191e5140e618b83192071346668c8b8a89771874907847d0e6212ec261851b02e14f6e3e296b727b554965cb8ba10dae2e7268cccc71a3105f6234817ca37348848dc86baaa47331c5c546a18e161a82233c4670011546e3e586370f664b94973955aaa334b943f654518a5a51429e6c7290f621b5ca9c92a6a7771ec48aa52158a7a4eea840c75100a6013423c92149b2b06143334a5f907e297a6acc7550fbe58826a2c18d030e3c32697c45f08d2139a67ec75109061ffc3c0850109d5333e02095cc988b311431d86411a89311669786371a4914a6a808529173a3114667863f1a29333e319848321ba18fc6ac4c4590822e6a4f6c73903ce4202294cb432a022e74a8c85292a35254e02780530b7d14a63198b2f07ae548c2418d950a524f3466745298c6636543ff830113da0f5c8858d1d188a33f48ea8953076a14a2622c3d70e524a9c8ea896521ce47749cb8c44aa472cbc3d783d7199d548617c835f29f5546e5ce863f1711345668a8cc717315466a808b9d0c8e2dcaa33c7a528cd543648e8b40aa171cfca7e550196860f74af19500aa1319748025501aa0218f45b95501907a2e22a77c7a319b953b61579132a9c30f44a00910524490c8e0298322a9bb037ca5eccd3080152d61eb83d91821462e180918aa9630eccb49879f0729220617e8880a7eb053c9fa549f820a05e2a45d1e51ee149a63a59268a8671cf41dc824b28662072a44c72b2e3d44f61e5913ca70f0f249c3547787ea46229d4c0c525b24ea2a39c1851d31516623c962a9b1f1cf46c75453a3a646e4495544d85f61ee4406544b8faa) (q (ReplayFast.packedGroup 6 0xf5436248e18f8a00fc01e804111c20054495912313c2254452e492b87760ebc4f048e1807a01045cc89f70776254245fc9390b13467c8c84587a26a439c31f907c8a9b25ec4898bd885af010402187370d6109c63a2876681e30f2c1d28ce481bb011c07840558faa208445f863b148244e45214033806624ac4b2913501ba09c44e28055002a5bac50c4055806624ac4b290e712d623f4928858704e227cc4e287b100aa010402189810d5e1ab43cc879d0e161cbc2c4854d05ae28622a6c92b12d623f413889f3138a1ec43e5854d230e1fb22a6c9f301ba0e9c038806f00660dd4495896b0b0e09c44e287b10f961fd402185c511c20c7e457835f05f253ec18f854d1b3916263e58a3b150e287c54586cd06be0be4b7a81f50fda18cc1aa85c1024616242dc8a7e930300cc495896b11fa09c44f989c50f621f2c02a86d50fd226042e28a3b1a9a287a4c0c92b12d623f44f989c50f6209c43e586d50fd217043f5896521ce25b4489858701ba1cac037801b13020d7c51a8a47147e09441ed86e70fc629243a296f5258e18cc632923a930324ac4e28271006625948738587143228ac37382d7955a28b2019c92b12d623f44b6891313e603743958271138a1ec43e580550082010c0388073061a1f149cb94a50d5e1cbc36a86f10fd61fa41ad85c1277a1e943d5803314ae17147be8a588067052401980151476260452485cd0e8a1d9c16b915c925727cc06e872b279227122c3c9f301ba1cac4e287b1261e27cc06e872b138a1ec48c7827113e6271406e87cb00aa1fd44b585870d2e010402186d50dae1ab4357872f0f8a29245458a2d074e54822c3c96b11fa25b4497827113e627148e992210c6601bc3d887cb00321fac3f4891d125617042178587068628fc09685b681bb29b406e898494db00f40208a7b14da278253dc271138a00f4020801513be29b612382df0e720a424f9c007139926462a690d080ab015453d89cc80ab01548528ab5197201543e2806f00da01c4039899104e22ad44f980550f8a29b439687af1aee259489a96ea9aef442440383a514352ad612880550f3e42941ed839d2272006400b817880ab29ec4e2805522de28c43da8a7b00aa27148b790a5188e2ad468f8aa704e219046bb82732296210c563516fa2de09c202acd77214a311c4f989c514da1ec402a91b92212506451183a5272e296a8dccd77214a311c13889c50f9600fc021896b11fa1fa43f585c106b615ec3d593bd0559015613887b11a3e1f2c40f803f00864a9c4b588fd0fd217042bd852300aa4ce26bbc04100862aea68fc03f008614d42ed857a93e727cc42190a493e729b485282710082010c03880730da21f0c35886f10e7227cc3a28c4713d24b745fb89e6988f00fc02185370c2e15f253dc841214929c63a292dc94db429401f803d008629b46238a7894db42941388041008601c40398d77000e1b443e189b314f61b543788a750f621d14046861714e251445fb8a6c811b1f2c01f80430aee02342be85c114da14dc3f48d1f14e1465e1af82f90639461e1af8998a2df294400a939714c93df603780191ef945563c68938a14b09c440f8007136621127f8c7cb007e010c3d8937d12d6259447e91f10fd248dc2e0857b0a4614dc29a8c7f152d3f2627b95389efb110497b4f2f8c6e5bd26c8c3a7020535de01f803d0086311e3118577175b1a3425e49b38082010c3e1872f0d6109c613889b313a9217e296885f26e52b46132902c955701bc01f804300e61e645554ac98b8e1f3c3f64abb8daa1b424d9c3df1366196c55d806f007e010c03995e30bda2b2429b857b0f325aca564c03f008601bc32d80730bda15dc401804106ca18b206ec3b101b926ce41e89b2957720e44e64aab8f461f842f6857a952b488c383937a94d3067c0cb8f2294a739a40cd8e3294973f2418d8ff093fb1eac2be49f58f321e8c2be49f18f5615ea4f1cf9128423c6216dc63d2a8909fe0b595750bed09c613f82db04e11b263f0945485b709fc037801900e626a416d8a610ff220ec5cc8a4d05fa20f42f78abb10723104566812f15461edc8de85250fba170c4b5894d024e35da16dc83b04fe26a416d8a5d00c2292216dc9a9175a09fc4d482db12d646f441c8a5100c2299216dc9a90b961ecc47e84e30d921b544f187ed11fa138c3ae83df188227c452382db147d27c6020804300c20d7cafe8a1a93c71b543e887cf11c3291ca058a3e8d931ecc92b92370f921f4490e8a3e89c71f3436b925684ff09fc4ea42db91b61f7cb6542b78d96083a140c7b12aa509fe140807100de4e5c1ba88390eba0f84128803f008601cc13f8399073a0e7c17b883d07ea17bc16386550c560adc549827321490ade4d487b7007e010c038806f06ea01cc41e85ef214a1fcc319803d27ee25948f884d5097a0ab4424919714721f4453c42ad9482288c1af8ab085031d741f0825100de01b4038807311b651dc470427f8032005c32a817884e72944518835f159909c65298a9515a20184534422da30e46720ecd2e522a9037616f95ca811b00fc02185db0aed015632286431555001e3de8c468007076439b81d90e5e01147238f7d04e2000c7c58007137d000e04680551bda000c0ec80451c8e012479d82310d3a1a7c7bc8f2f0922278c1318f4901c20bd2046c73903b1) (ReplayFast.packedGroup 6 0xf7402a803f006601bc00d807104160dd44ef835f07a60ab202ac03d0082015245ac7232d9901ce00389cd04e600fc00e803300de01b4038807306ea262c39188b506be01c4019801b0416005c03680c5059a00f402082d1112e27841e9828d07ce0ab245ac03314025b3451a4897878e411a139c27313322e640038ac70066284c00e803f00de01b400b801b00e203141058a4906ea0be41af87d1055a0f7452e83a327fa225c46188b513010ab6742829d209d09ce4cc803314260f4c524401d807e26640198273003a0f141568a1307ba292452e8c5107464ff44a788c31302494409387dd06a622de1af8b98855b09cc391801d007e00cc037806d00e201cc156898b0e460f143dc90470e8e00cc00d807107ba082c51a835f0fa254748788b410daa574a156c3c50066285482383dd14c100760208043003a1e64039899900e21f7c37886ae803b1d6c00b803300da031466e86332d6640a4af1803f04e61ee44cc80410086007454f8aa3141228fc54c8a970e8e4b3c8da8abb14fd00760378019025e01c4019801b041600fc3dc82ad0a5a007401f899900662e645098a4906be22da00ec01d00e61c8c8c8896d12ca244c8f885f508de1bfc8da87690daa13cc21984ea855b00cc50582ad116e290228fc19103463c4a139c00704e6001c4cc8ac7000e00cc50b806f0032147c32b8aa7025e20d452888b787a6049c7a083fb1e99147e0038017006601b40628a170e8e1d6c03780190a3e0f141ee8a51025a299445b8ac30fbe0fe41f58894916f1f6c45b451f800e00cc50b883711b62b3441e8aab1586294455e89831525018e18c8fc6807f018c01989ff000e28c401f8a33133201bc00c801b00e20f9c1f683dd07d6572c1058a19025a286c28f924b2521018e01f8a33107a28940038a31125628bc4cc8a2d0e4601bc00c80732bc628842f6812f0b8e18f44d487df2d66288c9509553143a1b5403149a9802e00cc03680c5145e2664516807100e628ac37886d7218e3a9c0d18f86934b4b5c6a6499990761ab24a7c24524d1224601982450486276a406c7cf19d91ab601f89d48a3f28b416889dc807f001c01f437d8082010cad486af0e424af218fc7c5224500fe01f89cc81e331fc3c690f6811b0beca2d40638082010cb00403f807e023418f8063006603c4501837d140103c601f80f0863f1ebc16b403f811a0c7c01988e1130a00fc4ff83a70e6e147a01fc063011a0c7c4708985007e1c8c3a286ad1476287c3eb83d513791ab6031808d063e261416887450082010c3db87370d59147e01f80330a3e281c4f28a1f0f72203228fc063006601bc036807100e61edca1e896521ce147c4c5880d80c61d14020804305a21ab68da86d50d59147e01989e913b50c7e01e804104960ec49b5408d811a0f64031851f063e28e4526968525d50c7e01f831f2e32018a28fc03f063e018c3a2889114750c7e3d887b7151d023601f80630e8a00cc50387b7011a2244500408d811a238401989ff00c6281401f8a0725d625ac47e87b7003601040218071142a082c500835f2da63534a428a110daa28243f186cd0e161ab2046c03f00c600cc0788a05140e280c975896521ce0232078c03f00c603c452b8a350f6e4662078c3cf007e26a403187450f6e22444cc408da87e280202ac3b1051900fe01f80630ec2200c8f0403f807e00f402180f10aee2eb402180f100aa1f0c0318745008229e43d88abb011903c602a862313490156031805501e21ebc8c840f180aa018c3a28c4701e24b748c887b1156103c668f92a70f622a8a02ac96521ce25b448980630e461d1402080430da21f0cad486d51a3e311c39c876701e20b444f3806323ba1d1402a40f180c61d140198a0925ba282a031c06301e228b43dc89c5254e259487380331426477452440f18066018c509874d01e22a2c4e287c5063e347c6238a9f25ba2aba18fc06317321f140788a8b138a01040218ab915763fc2031c9c50e5203c4019880d00c6253c4d9831f151e281c4f283a70f961d3428f83d5147527a68ee89de80c7271424580630032005c00e89b318292036406804311b1203601e8041101a0e7c4a8480d81e2253c406874d13d22714394851f0f961f5c526494f8f720c7a406c9e9138a00cc4ff87b90e661ca401e8041129e0bb49398a0305220bec11f880c93d30f44019803d008227a44a78a0293d30f544f48a34938b03c44e29675136629aa4f4c03d0082253a4e2c0f100822a2c1b28a7490470e9441149bd8f725c7a495c7b10f7228ba18fc9b3143d03c64cc89bd00661f5c3fa80f1142a00545018033142a1edc037803d0082010c038894f13b623841ba89ff22120e9c1af896b063e4e4a470c03f00821f141d7912281e303c449591dd12ee213c975803d008623845ed8a1c91c31edc69c88e0925747744bb910307aa1f5c9fe8977109e442401e8041125629844a789f6925725dc42792eb12f223f43db804306be1fb49729341134903c6019803d008203c449589c51416288c55891dd002a25dc52d884f129e44244f449c58fae35844219522925703c43eb87b70066284c557892b14592606019801b153e5abc560492b87aa0be436240f18f6e238439580f10fae1edc019892b073e0ebc50183d52d5524ae3e287d70f6e00cc01f80412d6e448c17b8a0314b6))) (q (ReplayFast.packedGroup 6 0x3aca173c00705cd2956003923894a3001c8a64a4d800e490a524c00721c5291e00391d6948b001c8e14a43800e46fa29cc0070a71290600390de8063001c0184081800e020251fc8010ffe05ea51dc0070e6653aa434c74d10d128e6149824d049605da51bc7fd2d8128d600387a906120c1c125878a94670b24a404a318f461e9c3ce957881fb03f403d81ef024122061e48880945f196ca8d4a2d81c25372424c7f3109128ae3928cca9123056c448432d82ae0cb2512c30127b5288e1d1944c94431eaca334a1f998e4bba490c637124121a63ea8868943b18dc6d849f38ea227ca4f4c71b13d115be04d856e9437200466c4a198e56556a50bc7b327812856321937292931ec44a44a138c764ca24ccc19513312846079959e8087121402140418f8a0102364c6530d9114fe29f8c58941f0f7c918443787be10da505c7c526a9153e3e2854e86671f1419943398f8a0ce2001c0470005282617683b122fd281e0c39612940b1c1c60f4a03879a5052500c6e522b521563e688548d8b1edc36249ff8fee539a4fbc7d525fd27ce23c968293d31c4485449df8f6a41d24eac7c5257514163a88504938b1f8c8d049b38a4a313a1c9c7c5072521ee3dc887a92c31f2c8a948e18f8a53da21bc247086d1f661d38b1e8cd3213c88182fb29ca1be41bf4599a5e64a9a1dcc3b908b9008e026805309d2008c32c848309d61d444e089b70b322764029804d09d218cc334922112ee213c8c888e10fb22742470c04d00a6276427486690c6648844be8851136519a64ec85990046014c02684e90cb2120c2758757153a36a44bb884f0cd24644562466993b2014c02684e90046196424184eb0eae2a746d4897d10a218cc3348a730fb31ef4470459993b2008c029804d09d2196424184eb0eae18cc3d787830b322adc49c897712fa213c42887d9158a23843348a728fb346f43348a89138a29ca2ccc78913b2008c029804d09d2196424185990fb22a6c507896107b225e492893d714891f663c189d90046014c02684e90c6624e44be88510fb227543348a6e93ab1e0c029804d09d218cc4ec893912ee213c3d780230cb2238455491bd138a2a023ecc78300a60134274863313b224e44be88510fb226ce4d3866989ee19a23ecc78300a60134274863313b224e44bc87af004619644708789138a26ac3ec89d091c3014c02684e90046196424189dd09825a4c1df89b28047444c4d7802313be01ac470842d2226019c032804d009e06e493b958b134e275493c89e91f7612446f948e1936e277c4ec804d00a6277447089f3123225bc4fb89fb93a2269c9be89c893e727644ef89b711c2013402989dd09d218cc4f991b70bf211cc53e89f7876643924f9c04d00ce0194027816113d206e493c49e9809a013c0c189cd830a3912470c04d00a613a431988e108e6279c53187cb139a24844128669235a13dc52f8a6693cf05ac9cc922291c329540b596a127324eac47049e58fc658824efc9df13c311e495949df80a6013423c84eb0eae2774840911313b213a431989c1136e26e4260922112f223f44d584e3156648844bb91c70fa6358429393e12d420584032801f01622744a1989a293bb1c2c38784ea93b706440d18f1c8cd301340278f7f1d42062c33449d5809a013c8098e9b03163dda4e6c3d707a228da4e2c47d256526f60a381450fd926ce032801f016126a61e8894493330134027898b8322063472348eb8a0e4ac427488eb292926168de919f1b512606aab88848adf001c12a856e92e703fca9792d8850f09dc1438966837b06f4639496789ca137438f43378f8a0cda4a9c59f26d924ae0a7812d026216c4a67450189ca1402470c3d10f1a1e54a01882491ab0994a934891a3da17b22aec1570aba0cb23e0c0350192212a356c8010602557a351c07900ee1bc22fdc7cb0fa6352a1bec7b10f72259a16bc8fd24a21f441af8d4d06a21b5420742ad812a446a139c29f053a4172129ce811cea0a6c74b418189ee4abc31a91f1123e25fa097c2df27d20b0446a86a281871c9c12082d104d501ce00387a9247247e2038c029030101be00387a50f56254c62c803080db00e4a0d40558f8a0c1419c404384a6030c04f4041876e448a01fc8c7246624644b885fb0dee202a019c251058500761f593f88037001c0279262800f006c00e8a61003600cc00e8a030086001c46c89e1008252943978a5d05a21d1c3e286af0daa27cc3d891b4803b001c02188d9000e010402194a5003a261201ec7c1245643ba00ec03d13e60e9401f8055127e01b403787c1246625c400e880680df1cbc524406d800e1f143a382d106f901564f99103109e1f0440387b1149900fe00387c50066010c16b88d9140a276c44889f3074a00cc500897313e60e9401990ef142900f6003804100861c84a52401d8082010c00394a50e5e27cc3d88b988037238400340199c523b6c1518ee2802f37840c58dd2800f1ab40198007002e2852003c01704e60074166803f000e0b44566872300325b34530401980aa27da00bc273003a01cc00b82cd000e00cc50b82d100aa27ea00bc073007e0074166803300de006400b83dd00aa578c4ed812f14120e9c884896b115e00fc3da803300de00f4038837514020be41af8127063a098c6f2401784e6005c019806d018a01cc00e82cd05a2) (q (ReplayFast.packedGroup 6 0x306618d8ad4980f01e403f82f497fb2cbc1eb83c9054233825fcc63f0c7a18e4695493587ae0f645fe43c7926a0f1a5f5c3cd07b2323a5e6cc1907ae301a5e0c1af0ccd2ebe3eb8350974f3fcc7e683191d952e96787818b1cad257e15d84cb0e3d25061ec8ba6878f2f041e38bae926b0f3c1e58ba4886b49d457243b78f8a0c041db8434925b1d442d949238c7e499248ad03521320c6477748ff87a218fc0b58dac914f1ec494348558a7a28da35bc7e12691160e3e7892d11fa4fcc35b85830fd10a8649b8841054114be23086f0854320e42978b5b107e20e41508b9c8c371d2cb4a42a198e614bc30d8629076620e430d894105424e5c1808b8f10aa092c99a9537003a0fb45059127022e50a242ac31315da13dc392874705a209043b4893f238e2152406c7b32a310a8641c82a1163d14be1d988d7107234644a082a10c7220fc5d087d1163e4e5c0be8b6b173a0c4c576852725ca0f4c3a382d1048221e4453891512460a9c6ca93e0854320e41d988410542235c4a087f7166a0be468c87350f7a18e45d08b6b0fa2149c43c852e854320e45e38b3510722d6c1d988390c36210441f82a107b60fac5c7835f0f6a0be48be8b85101a5abc5ce83132a3a2e5a406c6390cb236944068b7891631d5cb5791d1281600bc12a81c50dd24584358452f8a5e24549b345918496449a150c3b30f7a20fc42087350c3620e4a82859111ae2f1c45882cd07f6257ca3c87bb11fe2fc45c28b35173a2d6c18987f708e60d7c392874720a2427c6cf8769054224d247fd49b00d623fa4afc83913b20ecca8287350f7a0c34a0b8591116220fc11986ab23d24cf4211845d0abe1fec4af87ad061200c412b8a5c92bf0ecca8287350f7a0c34a0b8591116220fc11986ab23d208e442088d729361e9435e86c326420e5417a871d145a13aa458c7350766164446b95050f7a20fc420830d0c3620e44af824b04a2095c99e842311620e5c1848bea91631ef418695050e6a4cf4209816117e222c24afc7350766164446b95050f7a20fc420830d0c3620e41ca83990612257c893933d08462f345f8cb8f173a13dc5ad4bcdaa0a2f345f5c9d900612f363de830d2a0a1cd499e8413282e05843fd80950dca083416088b1979a2e145ce8b5b062611cc4584bcd97d62fe45e68bf10e4a11cc249863918a1319662385211b4603ac200495fa8ca57fca5e48ff988e03b4a4d8429256d164641c8ba107660c3441c8c692a0a1ef442087351282319429392e50b224cf4209855111fe257c59a86f586be1f443f64591908231941d986f51282117430d862910720c3463487bd0e6a092c89593f9224e058417b84b70d521b5459a87d10b223532632c83916d5250630d86fb90722e1237ac61b10722e141ff83fb059a210441c8d190f7a20fc39a8b6b25ca2cd429387f705f20d7c3e8852f248e2e7437a87030df6361448a89410bea19843b44bc790722e8249bc839166922c639387f704821d1c1688769127e471c5e3893690ab11cc3fb84f70c721da4941893f0f2224da30dc3b308ba187c41c861b16d51eee8e5820a8cd7237c2ab878d0aa5186e310861b10aa20e45ad8b8f0f7a1cd441f8b9d174213dc9728b350f760be41af87d1248e1fb449189550cca19ac4588195031e0d4a4d9d275062521566438839128e21545b54947907220fc5ce485590722e8441c8c651082321c68c8cb90e4a13dc42a8aed163e2e5c3de939706020c4c5fd8b350e8e0b445bc87691366241c4a34cb982fa2c7a643c61f18e70ecc22e4c6590722d6c41c8a27163d31661f5833298a346142fc4c4f85a253044bd4c4780fa4d5a11dc23704760cda5f6c72509ee2fb22c4c5891b512fce5f98578985f1d243a293ca82c7091c0b14c1f81e6483a60ad35d08590d2607482792b720d225d6c7cb0c6e2082566c39b297e0c243c54669874619a2563c0d90fda1fa44de9244958b1bfc37d95da9587579c24894a095831bcc31b9312957b1bcc31b969c95770ebc5124ab98c6e1bcc412882712324f4216ec22705b92ade09391de956b0f3ca114ab384a20f6c1634ab18fae1bcc48c86370fea149c2fa86ff0e0620a46aa89768de718dc4be88250c6e25f49328cbd107e18dc4be940d12de1bca3c1ce1704ce40fa379c825104e24a43c186f3231e32ba557c3bd16312aae5748b1b20562d12554c455154f05241b44aa388e630bc95344f98b9613e254fc46b0a412a7616894a88e131fdc3844a9b8846045c0184a99823600ac0f94a97806a00ec70d8e130fce3862549c73710021c7c8d78257190e00c2547c3db073900e639380388aab1ca42aa4a8b811e05da544c309148d23de323812723b223da1dac7b7076a237c98c48f78c8e45022aac0350076503a1dac03b006e15520bec73904960ed4a9b81f1277e52ba01cc035007223da003c00702f92a1e00393ee8647001c1914a7f800e4d1a53ec00726ed109600384248f17001c3c54a7b800e334253cc00723811a6e003869a94eb001c9244a73800e5a9a537c0072be929b6003963c887f001c21f4a6b800e4d0a533c00723891476003851c8ad3001c2b4454b800e152a342c0070d09175600385d494cb001c79a40ed800e03b2531c00721c12986003933294bf001c99845ff800e17fa52ec00728ad296e0038f6694b3001c9494a57800e) (ReplayFast.packedGroup 6 0x187c37388d70f6a23b45918b5106be18dc64d914b0a5a1b5436b8b4d28162d4a476c7b505421d1442083b308ba187c373847325da212c5958b6f06be23b461c896091db210459583d70541212e23987451be62eb2373c83917022e14594837716f60ecc41f8b7f0bc225ec4bc892f11be23f43738b130f8a4e5c47a96ff16fa212c5b685c70c761cd422e90fd197e2d3c3128b5e90974e5c18087c5135e29cc87c96ae8dcf1ed41af8b7f0fae2dec6a696030fda1b545be85c71a591aee7848f91031639422f9c5f3033a061c0cc8e328be7278c0c281831c7914ae2388a6903060624723447188e229a452944719c963c040d28f98880b022c41f8471080a2cbc00a8b98880b07c4238832501161fe427f830305ee1d142f9897b12ee23c448991030d762b5c59882430e4e0dfc39a81ef08ba210459584050a562c8a35dc08b08e200542f98977220625ec48988f10e8a07c41818ae90e4e23044208b8b0e6a07bc35d8b570a5713dca8987690daa099429586b48d77022c23880150be621045c589772206471c51393a7170117ce238808b09fe55cc2a3d43f166111c649b8bc70e6a022c030883f06520c943fc87ab0f3e20744208839171e2e745b586252a622d6c5f88b8508e606045bc81f115da090c238857b0b82151c48f86390cc9151e9ca8b8e88e31c9420986a5092623b4238940b172d14ae2098494880b1f2c3128621164a2ca43d980f58a4e18dc562969081170c040458b4701ea20fc5a140f5860203d459f8b21168a1f440458b470f3e0ef441c8b490bc225e446f88fd0e6a101451388d7167a13e459c440586022d1459087d101162d1c1de80f5167e1e9441c8b490bc239d436a93b915b21c9c95b841308ba1cd436b8b4112f623c43cf8b37067a13dc249861f08e62cf207ac3012bd6022e180808b167e2c842a38b490fae268c27f80f512ca439c8d5892923a62d0c3198b410a96144499581c38c8e2cea07ac30101162cfc590854716921f5c27f87ab05ee03d40e18b390d8a459c59e41c381ea0c040458b3f0f561e7c31183650856511a07ac301166e0c040e1408b81160c0427f8b210a8e2d242f08977109e25e447e87d701e90b3e20f803081eb31ac56c872b29b22ce407a92a5166e070e9be8b4481eb536459c86d5168a1ec49be87e90be62cdc2e089311679022e1808b210a8e2d242f08977109e25ec48988f50a562d0c04586d50dce36545a0408b86021e7c1818547169213fc59085e112f6244c4bb884f11ea14ac5a1872f0f761d344bc9251125e22a43eb87f3133e26843d282f724ce4ee41018b4115b2074c34b81fd24ea1aec3958241038643cc1ac8351054a0aac226840512b604ec167808b2886212c42387b101e914ae3a68723237a2ce475086d5254a4ee459b852b15b13a8654e951315b2443459b4547860220f459f854716420c0c3d2883510764d245a188f5168a1c8c3e887b1231e25b44b5892f120a5bfc5a096af11362cec21781270c7a4a7a2a3c3010a8e20f459f45478eb60c0418284ff0a8e1e9441b8ea115b2196c4018b2113461e7c32b81331676049c7b7869b0c593a8632d880316421cac32b81331676049c7b7862d0c562d1495286d505013a6e3d88b449d0307f44a44e7592f625e448988fd2a26495c59b88d7167138a68cf8d389bcf118c29044ff9bce13fc1e88e1b87922cd227fcde71336386c71484ff079220e45994e2987924c2270dc3c9107a2caa4cdc3cd07922bc227fcde7078a0c343d2875d106e18cc1e283c9132e266c59895e3164e1f3c2e387b1232225ac4b788fd10a248dc4bf87ed0cce1b7c11484ff028a0da26f3c3c506021eac3d28b2107a60f5c47a8b49107a4d2441d8839167e18cc5a18b47168a1ec4af18b3b1bce061c8c8896523e236b432a8b3c9c333c347088e449bcf1ec48c8896b12de5b4c4288b410cce17042e38de7167538564d183a513a1384e1d282430e5650ac1bf4c298dae4d42611c63f185a1f2cb7a897b12f225f448988fd10a2384c3108c1b09ee544c4bf86d50dae308ca058c289c2730b439a865b222611742598c230bca0fd45ff85c712fe1ed43f487632121381e31c89e788e6279a6f9c4f71bcb25ec6e9c725122623c4249885d0ec936c652191ae9b5b14b432185f69b4b091c6d1c7390e3d208e12188229b3f44d487382fd079650c26cec7c52d7936569da91dc9b0b14d42ee857a9aef03e4a144007809a001a6aac2791a97071c0f945758f3e1eac2ba4d498e261c642754d33812a026c16344f98a4e1ecc27c48b7916e2cba534c18514d1107603d841c9a57393c7c6818b1e05347e3ee8b349a23170c6d4863b2261343e2e18da90c7643aa665d03d21420c6477b4941804e332a1e3c3c7128133b60e6820e99cb2c8c5ad83cb166d338609192790306062c72a44479e863dec7ba8eb701ae012c22395d0978b098c0de494192822f1266ccb3f02d62dea568cbf915a234cc3218d4899a3410c85683191dfd332e012830a997b247c3334cb99642326e17c87d72d21323e8829264990f0144118808098db090c6364c1981c64b641ed817a8a27144c286808095a31914b4f42619c2a2b4413082671c1d2b465688e068f073be4858903f0f0630625e8cc9b1a1e2f4468896151849317e83b85f918bd31a6114814524160dba628c3d511e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac03385ef0ba22a445528a4f0b8614943ea88f68ba3013c3e591a912f224142e88a81147a2a0c42ec5c7142917ee40088b080d30ecc22e802d0c4249dc034806b22fa1ef441f8735288a50d489584b707da16422e8d2e515a2196488c8f8503063f0224ac527145d0cf601683b308ba18848be87350f7a0cf499e84a9054220fc5cc87cb108203c468a8b2f17ea18fca03897911fa17ec36a91a703e656949b18495116e1ed43f68ffb0cc6429a24ac8fd11be318c27c8c78867b0a841d9883f17321f2c42080f11a2a11740168839165e2ff45fa863f280e25e447e85fb0daa4adc25b859107f60fb460e90a2805b083407883b308ba1ef441f88410e6a20e41508377005a12545cc8b2f17fa34543e5895b0a5224a44bc88fd0bf61b542e88c43067a232c3d2801c8ba32cbc294892912f223f49288b990f96308460e880c89c70c245104495805a083407888410f7a1cd415085d110ba24c424a89df05421cd43de884101e208342e8893110ba248c4bc88fd16ae1f2c92b880d09c61b546218ac093bf0a8439a87bd108203c4106802d0ba224c442e925f235612544bd8ceb1836324462a892f13be5bfc6a749319716548c6308c27193a277c36a86d71a851256150849512f6248a24ac2a10e8a244c24a8931051d174610680f110820a842e8885da96a19ac42e83d907ae302a42ed52325ca29ca335c3d91811174601680f110820a8433580a10b220b3442e874524be46ac4bd8979122649445028335051e1742502cb8b051e33aa42ec02d07660a8442080f10cd602842c883ed2716083417593a907fe1794a91885d140a2dd242ed2e5200e3a540c58f6c8cd71ef439a866b2a462174ab992e512f625e4923849511be23f465f8c9306be315a42eca05194633bc31f9407092a25ea335d25f235625ec4bc92510cd62e2c24a8cea8cd70cd424a85d18ba2339a24ac91311e213dca89885d0929174631f85c721fa32445438c54866b318464e8a871a0500b610680f1076611743de883f10821cd4150802d078a0fac2e888cb066a2e2ca918c61193a1f2cab98d03024e0d7c92a43358e8a19ac92f91ab12f625e44899251066a294c6488c5519ce2a1e0938ca694a7244c3a2872509ee212c3b48a5305a22f3c5394a539846309219acbd719d60cd4616466b8e8a19ac5028be1194633bc61a863f280e1c9c27b8c4e940b18ec6d487d51a2225e427b8905156e3262335c7450f7a1cd43e5957325ca1ecc4bd8979248e19ac450891311be23f443c8cbf24ae1e4436a91a703a6294c62b8c0117661c9450290f294a70d7c18b8bbf01863032465c5e506ee2e6459787cb119624a44bc88df11fa34545298cbf101a22dc6384a5397322fd46318d05116e171c85548cb8a5231122fdcd4d24ae318a2e8c20d01e21ef439a8801116200b41e2820d01e220fc42082a1185e294c1c785fb24be46a44bd8979115249444c18c2116c230bc92f91a912f622a44c18977238e25e4928891302c2232c5e886370ba1232e6178c23150e2ef45d888cb17a930865978b9118c6232c6154a8798461c9c54e82d10dae1da427b8ce893072e645eb8c9f185a585468d45fb82c230bc3de95231512260c454897b23521f249d785fa93070584a918a89185e1ef44c193af0f9246a44bd89791142244c47e8a8718422e64a8984f70daa374c8d381d3062628145744c2191fa548c972880d14e6307645b8b18950f2a1c4068ac109c622dc62e4ac198b60d7c64b4a8797322f2c67f8c992c2a30824c1d523150e260a544c5271581260e4c18cf2950f548c6178abd0bf646a44bc88fd14d24b944068a73116e31e2539c63f21f929a66558b992c3230f24c1cc1d19ea32544c18cf08ba32f4462f85f90bee11cc3ca8ceb183632442e88ce894a70ecc078845d1082443c314402d87661cd43de9505107e00b41d59445047221049b1402d81e20ecc22e8841005a18a2476d4b5126a1ed48a545338fc616ea205d2652dea52d211cd5a5080208cc11c86aa805b0ecc22e87350f7a541499e80f12932102ca0b95e9107e2104301802d0e2e535c273402d876603c422e86030e6a1ef4a829499005a4cf4af49417041a20fc4208395144214cca4d805f001914ce39a87bd01e20ecca829499005a1174301933d2bd221041069417107e3194299848da88a01dc96c84e8841b03c41d9883f0e6a20041ed82512a0a0834a3c848c841b0ecc1ed950504a211743de883f0e6a2004529933d282e128c38f8759041a23b2529c8012995256e1d980f108ba2104314448d8f7a1cd499e94172932102c246871e926f46c4a894931859a02842c848eda88a0b8c97448cb85f217461af81fd175d14ce3ab8801072a29743d2962087570e5c1cc83ab0f4a1c5cb1043aba3f644ac5434363863a5aba1a9c36306a604f43f6431d87b64c8450d9505151103c61d988d708ba187c41f884105421b9c0788b3117162e645ab863709ee1d142398de523c503c642083b308ba187c373883f054223b458c8b89165e18dca03835f05f20a841d9883f10822e2431b87b511ae2d5423987cb0a92200c1bb897912ee22bc47e91c71a9a1fb463f85f90daa17442998161234e47ec0e98b01063a0c841ea80f1021e232c1d548ed90820ecc22e861f0dce235c15088ed161a212c58a48ed85421d1442083b308ba) (q (ReplayFast.packedGroup 6 0x62c7a048f788da17b2476c7230f6246ca472cd5903d214e2468c14129720dba467ce231d7a062c75648cb9d9a3afc0c38ef491630334731444781ba3c74785813f088d116e029845b010121de75b81831d7d087e75b818d1de9004670280d31fa63c94702821f04c6004406e48758326062c7c5479b8326062c75d4783831637b2337c18b03223ad22f3c04b2bb117460718de68b631164acb45a99d5a061c75a4591831a38aa26fc29b053e389a25bd4972afa11a42bd448d88020f7c4224415828252ec08944039da60374792415b8e6233e202cc05902b6363431c805902b6363431f87ff0ffa2e120adc7ff0ffa1fec32d84b7027e100c32f866102b636fc315862d0a92158c2458db5147e35fc07994911b7210540c78d750b462db431b8b78882b18ec31a8b84880712dc3ff88010ff6196c6e286631b9a373c315862d0a92158c2458db7089e12346dd8403082a234443b95bd0b21123624687ff1002137c2c8c17b1b05137e0c18d78896f1ffc3fd865b096e37146b686631b9a54d46e744b78ffe1fec32d865f0cc2056c6df95351ad5123622f85a3042f05442f6415b8cc2370a02cc21702b61ffc3d3879b0ff6196c1ff83ef07fa0fdc2468dab1b9e18b425b8153147e557402c42178b22196ca4787fd0e261c343fd846d042e21120adc59109be1c64389865b0b6219742e8815b0b5117463ff87fb0c5637222d8c65b0ffe1fec3158dce8b5334bc2f340599ace36646d38d831ada36cc1328317028201622c8c4b70a071e9c3d0814d02b616e225bc7190e2612da26fcdc5091b1ffc3fe87a70f421c643898bf9091a16e40ad84b789da196ca99448d8cb60534a9984078e321c4c2764379889e101a1b1c7fd0ffe196219ec7c506521eb219ac335067a089c10c9054867b0cd4822821d20e10cd610d8229044a4132173c21d04523f5a130cfdf04363ff2106c317063640ba078c98713420e944e740ed8b5228c2057c503168d027e0a8832280d319bc2578c4680b3581c1bc8875119e0ea2016c3b305421cd4420845d01e20834016862122fa0cf403480af00b208e404f80ed07da0e640b0836304c1027e15083b3041a1ef403480af067a2104078845d005a18848be823900b21cd4400896708f25abc38f84df013e0584130c2e704c20a82173c2a1081625dc8e393e10dcd027e1cd87ab06125b7c01880a7013e12dc99e426196c6102c4bc88fd12f624bc5b38b250dae3534b7f8bfe847318fca9186451a1903b603480af067a0ecc22e802d0c4245f410680f110821cd4150840b12f624bc0768b8b2a46309c64e96ff06c6344a076c2a107660834057833d081625f44288977238e25e447e897b1152117401680f100b2188441f8841047210bc13087a50f921f8c2d0839507360f141f78161066a12dc2c882e701da50ec9f086d713050cd63de873528d24ada173c59101da4f845b140ed97a229a492b92e501da1992130c2390f7a01a405783b308ba00b4310917d107e1cd41308a5b0f560c2452a8a93066a16e4096807d05cd0cd6016806914aa0ecc22e862122fa1ef41848a93015e03c441f88410e6a117c2f782e780f60b9c2c884b7015a10fca1a42e7a88a07cc35f86aa84c30a841d9820d0f7a02bc19e840b12ee471c22e802d01e218848be88410e6a20040b080b502f2023c2c8941704c21eac1c782e72b1216e4472840085cf04b40a7814d0801098640082608473016405783b309c60e6c11c82a1076608343de80af067a102c4bb91c708ba00b431088411002058405a8a2104c31eb429185f70dcd08e602c80af07661174016862122fa08343de883f0e6a1e943f1839b047251142c884b12b3a13a211cc07729e24b6425484e880b31ef403480af07661174016862122fa0834078883f10821cd440087170e3a095c1258a9314b20c243d687e3288a01dc03d9363018a048411c8391021229b42d88058815f0ecc22e802d01e21744ac386211072210432c8ad10bca01a419e917d041a1ef439a82a1081625e44be925111fa214419a88b1015e4cf425b82e704c208cc35587830daa52d449a87cb24ae35345924261880206bc9b1866703e609845e742e787661174016862122fa1cd43de806901e221042f285d12b0e22c4057933d0952505c10688392376196441f88010722534c8b1848c81db1d8c84986631fd902be8f283b308ba18848dd917d0f7a20e4400824b1eb607b407693f907de0fb40af8591096e02bc05692b7010200c437487e5016903b61d9845d0c421ef439a830914aa05e4047859107fe057c173842725be03b425f48b18766117401680f10ba2561c310883910821964568833d22fa08343de873505420d6c1fd83eb2b4a334c45893f90b220c2449948b183e605c435587830daa23b22e8c3b308ba00b4310883910821964568833d22fa083407887bd107e1cd4150840b12f2494419a85d107d656941d5912b28890cd6a918c27193a0f5419a45d1881625e447e88df0f7617440998131004a0c2403a839b018a092c99e84a90019174645885d116621f2c65f84f9194117462f285d1116f4b942e18b7491632c945b385e50ba217ee2e38b5c8ba33e14832834721550cd65c595230f960cd2034c2a1067a1d141d9845d005a188410680f110821ef439a883924ee01a41d583c50bf61744a918a848ba3) (ReplayFast.packedGroup 6 0x16a053c0ef11b9016e8b2958e802f028c2b286830ffa1d8402d87df04ee0a5446d8017016a0fb4053873f1471029e3ef828a802f016c14a88db04ee028c34192fb0bda054409a948f059215642b2914f0eaa35643ef85630ace152412d87fd0ec21364245873f26920fb4899828d014e072497a843d006203bc238852b126a2854063810f10e62194054801689b309dc051805b0d060a5446d8559107218b41f68c250c290a56051805b04ee18042ac8565229e1d542b187fd05be0a546669344852b0a5426c81c91135254e41c862c8c0320d413b80a30d06016c97d8c2a84ef028c341805b0eaa158c2b287fd10320f9c46d87390d6209dc611860122c618b2066d1730199016e05186830ec2382c2b1805a903701fca4e445f8caa18b2193c70b0e2e3674148427d8aba0c9c60e40a3907a1d843fe875b04fa028ca66845f0e7e49ec1a4836488bf0b24519881b016509f6051875b0ffa09f40ab82c92a8217b422f8d2f09d21c3c4a98c2505be44ca4a9c75b014609f40ab85ed1a5e1c3caa0845f09d24bec03f82c90ffa0eec08d802b041e283c899427d84fa11e43cbc73f243109f616480a30ec228cc13e828b0f321e8c41787df13ea2fcc8e48a4b20c61c3c242947901891bae58a8b8d07462cfa280cb9f168a0e8c58d428b94660b243ad87fd19ba4d241f68c2509da1ce4899427d8ec228cc16480a30eb61ff414587990f4620bc3ef89f517e647242f68a4b20c601ec387871d274209f460d9132807b2d445c68b3f15fa00f4595428b81460f9c66e428397162e045ba8b1b0c6a334213dcaf509ee2bf20b1c75b29ae418a051c76102c620d4621875b0ffa533414184790e7e1c7c13d82750802057455b80a309d50a0e1648a3301661214adc84eb05160a0c3cb8ab6850f3c8480481991f2d058e0b1815d1871058e4a988350eb619541438c430ffa058c20082df0be61ce42804287a1f249dc0bd93f90612291c8d141638ec220b43ad87fd07ea316c2708287181a382c37581630da531760c3818d1e21316e32a83b102f620d4627cc430be509ce1398252988b11e49084c438d22224261cc8f70bda119402d4c2ba91e1e5c2f64c2782ae45e4a3a855c984b1c3c9ba4c138e165b8a2c6c539182504de2c6813682c71ce40b18290984709dc9a64c218ab612f260ec1571159306e46d875d2e2d304e3e193d5006130363e194b68513291c275400f8512003a605c0310a721042036c06d1d863b1c18a8ec897ab302c5ea8ef1063240da20acecd1fb63fd48028343082930066008ecc80c73b140318fe098172f5418b83151dad3026391953917fd30067fa83191f9d2ffe3dc943c97ab40c4775831b21352f46236920894e74adc2368a72979f1cd499e47c1806e00ec01a8dde8197032c3e04bc9831a062c7494137826e3abc09d8ec68807100c0c381831e81100e7d1818d1e0503363e0902108060332468c21504220cd2065c0d701951f0606580db01a637fa008c8d122e6033400887631bfe3fd478e80d30f821b7c06e40119fa63ff47f78ed3063200425dfc661219206347c44bbd871e1eb25d8cbb1030606247c54bb19e22063c7e24af38ec6256a561c4e908be292a560d00d0ec64012468d173019a3f9c4688df6956f117c94c4aa5a94e3ae40c68ef6952306340c38f0a8d773ed40c18f6e8be71aec2f949fd8f3e27f2051c46901450dd60ae837500fe028a543cfb103063daa542cc07083a17b2541c1991f1d256e4ad818303123e02009cf130ec63c92002c1b5111221bc00980050225088e02382229503064c7184a5b839a00c2201c40314b529ce37882372cad276e72089db1ed5292e3ad84ed09d2120422149e381b2115c92c495b9f7a063c7854933808e292a435c0d7126517ce4f185f31c96068c78040cd90d63b32005c0cd1265001618b800b000922c678181891e91218e0c1818d031e3eda42ccf5503123c122c6c13f12b5033606d88b08147578c2f64085808a021401a8859017e218c16880a2818f031c06b80db019a034c6ea8dfb1bc637fca40848b09aa1344701858d1bf92816372803091a313cc06a8a0490d73b143b18ed2880713cc201876314091f068b98ecd1f9e0c6446840bf8f8221ac05f4a5ba042037478e4a4b8096012479c42238092011471a4221831e06340c58dd9106a3772036ca4b062e0c647e5405780ae115c53983191eae062c745405794b6015c110806d1eae088c793406d802621cc0c58e8b00da39b2110c221045229ce798818b1ce1296e06e8a5b06323d4a52dc0dd1e59294e742818d1c711fbe29687ee891b1234ace445b88b63e8c0d18f0288b706740cb8f4083df07bc22d4923924638dc4c3818d106a39f251ec3eb07be19e419848cf947a233a527c0372b1916c611485b085cf113c5614137828204fc09b8f1484c30b9c130421b84363f5251eca3d030a060c7104a3d9d5e065c71246bb8be61aec0c8818d1c6128be1e48c128197032c06880d91c19032e6fb80d51fcd03260658a2f0191277e4ef8e62945f03540678dd4819337fc0648e628197034406c80cb1bb5285629588ce940b3f9c7f78f1308ae03724efc9db2009261e0c5818f1d05256e0a281391d6116362c6959a926b14ac695493397922bcc73f466f8ff621122c8c66f0b223882498ce591e2606947f649238a3e))) (q (ReplayFast.packedGroup 6 0x20f413b8043000a11a416480570a41012e021883d000a11a43b082c90a4209dc1f38056808720f400284690bda05743b082c90a4211e425382771886206c00b8655106a010c0bd804b08020bd4b39932100d212ac4fe404ba1f205ec16484690ec2148440d83af03e60d92021c00509aa20d441e84690bda0544627400584ee20f43ad800502ae15ac2f688f7008634bc38792b8808720f4002815704ee23dc2b687fd105a1362002c75b0ec2010c002804b02f646ec02d83dd08f2236c7ae404b907a206c164875b0b66120c96c84e71a5e4d241ef87df1e9616b402595b480b720f440d82c902f643e41ee88db02c6083c025d18904a24d4a002c01704ee010c43a8c43107a206c164875b0ffa1d840258011000a11e493d84e7009a0c8c0ae848d00b60f7c41780c5018e00a40138025012e25047a5820b14ba0cc434f95d280b720f40218277002200143b0805791b600f670592a4802314dc8e64005802e20e413b8c43008621d43b0804b107a206c16485490eb61ff4316800507d60fb41ef83dd26da058c00884b700ae031489980270d3e082c141805b12b6018c33086eb0079018e7e181831f11016e78d900100b6099470040578a56043a008c3ed07d6574c51e95590021001641e883904ee18b400b8c4300861d8402585490eb6236c41b8e0b26da1e643d18bf30bda04d40ae805712a6256c43180d9177e21642d482290009015e3168140809720f440d82c9107209dc3ad83f307ea0f9c46d88371586382c3d287a3013247341e18337254a1d6c41b87a30f32236c31681630afa306c8e4871d09cd010e13b8c43107a0b2441c875b002e1ff432a8835105a010c0b8817b24ee43e4025805708f2031c3cf810506022a4a02bd0f924ee05ec16495b30c66206c2a48761052a018c09a815d0802282c17a81f306f24c8418e806d17aa1e7c4fe80d9142a164434e805680c7206c16485ed064611944fe8395264227a2025c65504ee010c87c817b107a0b2400b81712b6620b441a86331886206c41c87fd0ec20fcc1fa838b075e07cc06382950096382c2ad87c30d6228544ee95710d8e0c4c1bc806304e6248a031c063174d031e61085650ab21eb2025c0170caa09dc02190f9107a206c0bd83af03e620b41c587fd0ab61b42021c82d106a310c41e881b05921d6c00b8761019a05440ae80c708020bd40218e0b0be6138415886d2808720f413b8655107209840638017107a09dc62180cd02ba20d4200815100ce20b432a88390ffa27843b082c910360bd431980b9008617cc26e84e105620abc0e6804b064b351435d41cd8ab6108c353868506f201b46a28cca818f03340ae815100ce20b441a865504ee310c41e881b059220e400b876107ea031c70587c3039a1564316914f06ca0c9498141cd8f8627840e684e10be5073605c875b0ffa1b4c0e689fd0afa10cc1e183370cf2010c47241cd8ab61a740e6833512ce0ae4899433589d61c7452382c72a8d031e1fa80cd02a220d432a8277188620f441c80c704c315942b18334818f004c4a980c7080503369b6883d0bda119497d84450592206c19188f7106a195413b8c4310721d6c00b80cd0bd621dc4fe8397088a15243b080b90be602ec22382f507f60ac43e18bf30a76012c35d8187031a3862025c7c104c2012a223c0cb0026254c20182270ec6111c10f40cd906a195441e883907e60fd406685eb8aca0cd6b05862c819b15243ad89fd08660f0c18685eb066a24cc066887788f258fc25e40cd826e02e406680cb12a6100c527876310ed10cea6a89e90739031e3b189f4813347dc3ad80c7018a20bc01480270132082c697843309cd058e3ad87fd158644cc062870f005234bc7a58162818f1ff48fb96a90e2244ca008c0c70021292e79081a31ccd285605a942693eb3eec0c18f7e92a731747dc81831ee5004e00988dda00a3c740cc8f928027004c4588763158206647cd48b19fca06647c6487591d21d6c276927b1981072643a81c91c91226e91e91ba8d1b2f441b24601860233da2f5d14719da0cda26cc56b184e1b4225bc33122da1a944fe44a78d1a5502246c3dd23122a14200445fa0fe3f8c0c78f3e86f32c6c5868b1316224a8458e406380c60a7c73342cf94860b3c60543758546412214ac6030c590a2e342916c84ef20f42f24017907a005a13ac15728dd07260c78eaa837b0c0c19b417f80f201d42f54141a012409c0d38f20821f338478640c797622bcc0514017802e1792051c8b1031e060c7d2404b9d9e38047fc901d1f2e404c80c814100960de202dcecf1fa23fe47cb81bd1fb9005e05186830592005c08794650c3a129c39f82770aca016c1f5817f1056031a0bfc08f0ace1a0c3fe9165001e05fc02a837480b71d6c05186830592005c08794650c3a129c39f82770aca1ff425c805b04ea20bc0e4410f8eb60a54051810f0c4a005c25382770d06206c3b085650ace156425b87fd0972003c13a845f0f4a20bc19c96230515117e3b0883707de0fac246927a852b028c00b810f094e02b4341881b0592158c2ac85650ffa20b441887ad0972092414a815d28fe17b4191806b18150a5600b8275106a0a2e13b81c998861002087c01701461a0c16480b301261564087861512a5043e00b80a30d060b240598093049a1ff4418871f0e7a117a063c7fd0eb6) (q (ReplayFast.packedGroup 6 0x350468585c70b86348250ac4830c2512ee25d85d9083e15ba502d0b30b163d8a4fed103109e384a4fad0b72002197c85d49cda16e400433190b48a37146c4e6865f0cc2434a28dd023204e197480e45178a36145c0404249849200c24e6d0d70cc64362307c537091a183a4c3c0f92dd1257e3ff920292b71ffc24196350ea2183408396e883cb079419749539c3a4cb47df42e9822e046401882e92591250640c8b42926b39a40d18f22902f1db440b49338e66476a43dc87b174102de33090c8812723a405b877d012613b2498c9311731131613e84c52b1d24c65a18c05165d248e19a8b8091cb4b2c5d148d3971e233e5958015167d232e465829b053e3932465ce51053a3e7a26fc4df1dba0a74715487b96d64c2c5a4485389821db438f48198c7e0f4481591052819205e3b9871e8ec706740d18f0c80e3348c03880ff14090c9639583248e3311b42348780864b090c6ae4287864a0a1a371c6e3031a062c74b46e39ede064472246d39f02063486046c58ea213c235dc0d701a2383a2f7c3cd10f517ae3e587b50bc20d7ca81459d8f6a1ecc633459785f21b122c6c04d00a613a2177cea9030a3f0a174c2e905de02022bed4950f0114ae398968e89fb4b9c48f44dda20a2ad2253c0272e0d0abe23c82af28b111c6391885288cb55bc2f58f8903163aa2004c3f50011116e328817a882b067c72f440588b61b4a13ec70d0e3212fa004c76104fa00221c0ca472bc90d0e2958471174a063c54042ada61a18aa13ec819275a2112130c5632ced085623c9062839f1aec6c68d7b0342361a05cc2f7011613fc1c0401381fe50a2004d113275a1d8442283b302f60f9c1f983bd077e205c3fd82ad07ee129c1cf80090a92177429a85df014e004c130857d0d4a073c05c87e311a60eb205cc6f101724edc10a86e30685073e3b0859f0b36165c2f9813711d2259c06595a1080a073c8e8893306161bc4077821504fa2fc420a8b3f07062dea20ac4f709fa2a9467294a71d9509f620a81cd95222a1a009c02300261192053c5ef171e19145bd4013a81615242cf859d0b36165c2f9801304fa23a44b3840312a6032c20281cf012e089c0e687631266163405388ca801305ec3fd87610d3217bc26e846d10c201ec0a886f10be61d5c8e888e92ab21014ad086b112ce002226ec4dd08c917be31c863f170913763fd84dd0b2d02e6351868d017109862b5827d0fc60982253c761119e17bc1f395e307ce248c3f185df0a6a0fdc42282ad0ff6129c47245ef87ee11a42f7807b188e054439b83e70de2578c8e888450ff60efc1d9916302f610142f9492388d21a8c3468520919f0f9caf183e7119e0fdc3b08845055a205c1d9817b124615ac95c49238ec221143fd853508d2248c2ce85a10b4a17cc26b84cb088a535a491c5df11cb234c2f984d509a256ba467c3f708d21d842f7807b02a2502c1f395e3108a0ab43fd8817077e0ef41d9817b0be656ac6a593a080bb017472e42f5a6ca0bd2295c1610a55193e3938a9c880b025c202453f8c9e547a23dc47b2dbd1206240853e90ef1d1c9d148758f7a4d82435c02b14d9173e3d985ce83b31ecc0ec48598c722a5216ec0db05b921263a193cc8d371f1434d48138ffe29ba371cfc31dfe42b470f9067178a410a1a1cfa51dce41bc8259089068640b236ccf6f1f6a066c86446d39cfa38dc0cc8e4e8d771aec0c481951af91aee6d981871b05147eb56851f1c6e063472c45a987a216a234ec3d907a22f322f5c18f032639122d6c18903263952253c4a702f516462c890888b53323c1c04591ab623f922b6c75b1089081610282c28ab71c4c38c84f08ab32ba456c801515ad119686b90970ec6436a004c4650011137695b91a708ca4e1498144d98fae2c2225bcb8b143e3462253c80127b1123632c84832bbd111e22b86e2888b1f0ca6d443393a6265c00a899e882b300420a4405857245aa1e1d58513b10de68d591b104e10dd6ae7950b11d10d0e1a18c1e866b2ca400a8b3c864f0cc4202916c85eb19e4109830306650ac67798eed062a3b62156c81310890a4602995bf087a296a141d4e30ed109fe895932f0731018e13f80630312063c786427f9f2e3c840cd902684ef37bc6f1819b1c0509ce07192d884c311b4a1a42538c5a18c4110c5370c29073636f86d9172507260e48e6a8397257c89941718922405a0b1c7230e4a2d620a0c931130e54b47a440a381463c6a089cd4b0e3d043e342833881ab1c5c3858291064e5702067c0d501b6033c6eb40cd860e00c2063c1cb041502963db884881331cfc14940698e16337a005c86b0015016e2968a0280af1374a76404b809606140c18e36809739640cb8f12808714b413f403d821e33844e69278802f09cc1298375210d00163b080170eb609dc41e82c91036310c00284690a4217b423c815d00864ab401e817b21f246ec1ee848d11b60fd41c68f4b041e0ab497480c509e100f641e800508d21d84164852104ee1d6c02b83df105e012c26880c5004e4bd401e404b80ae0f7c1f68761002e20f413b8c430086001423485ed02ba012c24682c90a42054409a848b094e206c2a487fd00b6382c1b2873722c64cbc0e381f304b20c3404188cf0a5611c449a811301ae21cc43280a50442378202dc761107a09dc002846905924a9429040578ec2) (ReplayFast.packedGroup 6 0x1e5a502d0bb1dfe28145084a15942a287c502486982fa21a250fd5631f122dbc0938b2a940b282c5028b2a942b42ec3be824b142a457c03a94651352372c1898b89171a2e3c5b78b51162a2cac1ea87250faa368250ad0bb1dfe284658a8b2b062e42b4502cb6f27ea53fa3bec77d171928061258dca8f07380c3c18ddc939b3a647b8818b201526a6400895b85be234e6128c131b4918261ae860911a658d456848d386ba42ec00b860906ba1bac7e1806319b2558ca9f886d94ce45b2304c17b0c122112307cb8f0c8e2dba304c16106ba005c304860f10da2e2c68c8cc71a2e32ec8b48bd290db2e2c68c8cc70c8e340a307c73312b518269ac835d88ba005c304886d11a60d7432c8b3f16de2e3c5c6860f16c244f459548d394921962304d1e5002e21b44d486590c1213844698b8f16de2cac1eb8127139a3dba469c8d306ba2dbc50290b690d32e345c78b6f16f62cac3be939710d22bf24fad45116f526a68f2801710da26a437189cd8cb205cc51f88450e5e28024d4c6590c12234c1ae94a291a70584ab1935d171a2e3c59f8ae313522d82436c659002e21b4469497585be0312469c8d3171521a61ea88688dc71b8c525966686bb2e341ae8ae291ab1dd4200486d8496257c422477d962a0e9c57145fb8bf62d9a09ec13d10d9003e00784a181d212843be488f95d2171c56f486d82923c5209cc14502723d4200bc017111e21b446a83ed03de2fe47e18187204d2356447886d002e25d4a9f8bf92ac627d43bb8fc3204e373c77f90ad142221cc432818511aa3aa4a668e1e930313fc8b644a1a65e12824bac86d111e018a4a9cf9903323c8a447d1e5111d2546287851522e1223e00b886d15a23e24813888f031a07ba447c51b18321192436c0170cb11f663b088448eef425c848865f1fd5076e0ed95de8e0b2d1c58e83a115d5184e5a18b9b074a2b9a2d8c3d707a22c820f7c1ef21910b764cd82dc802f117400b454dab6e2dd216ec8f507b20b7225dc7d5078f1f5c593437b874a2b7a197c7230e4e2baa18ecba30fb22bb215bcb1917360e8c5a1423d8a9a499200bc017108908be0c681911c8507be861865f201106ee5178bcc82df05242d8403782763c7a00bc7ff006e005c28d912902de1cc40dd964c82df00dc52480170a3644a40f78751139a08f4a828a5d02de0c4c990831d04a20b9407682c30f4a1dc420084e1045e0ada0b7c16f05bb0f4c59a423d82c20f6c1f6831302de287c576895304ca42420f7c037225229243ff84bb006e292400b851b0bfe0b7489489cd107e07bc11e42dda6420f6c17293970f3e55ec20041ef82c20c4c0b78aed16f22e843ec85c70f8a254c81193070af2099413381191912410417987750ef607bc67e416f82de0f6452e423d973e2ddc2e38b7723ca32345994017806e29240b987ff002e29942418816802f00dc52484d501da1d4430587ff062605bc927872f0e3e2a543bf801682df1d44397925a81db09441ed823c806f1ffc076851b006e1cc4b26816f03771cc43a889f32b7226044ba416f8ffe03b401b87312c9a146ca66847d05da1cc43a884eb110a25d201bc83f01da273428d80370376294462982e50c661ffc50a88e50f3a05bc200892b050d06ee01b80ed147a294441f89cd18a6146c3198a150a4606ec1f183c714b906ee3fa8b9f168e2ddc5b48c17149e1f2c2e387b312ee371c7df837b129500de0768a3d0376146c30587ff22a20b9414c8609107e00dc3e2883f139a314c172851b0c6623940b78a5d09fe1eb444287e482df0f142ac872b074a03c652d8b44806f273462980f102c2146c31995870a0229bc3bb816f212a172c6448efb12a600dc09f826505ba2b6c1168ade837703b40dd883f139a314c1f18a5d03d70f441ec88f4837703b451e82ed0e66146c0b08633139a20fc3ff8751037656d4b7486d501fe56b428081eb19160df43e5832f0b96495c84a8f83031a21b20f5cba3160a2d1c58e87cb05f65382076c50903d6120cb1a861309aa03b401e416f8f6e05bc38285008eef4b0c56e47058f96172c447432f9a0e2bdc5878b39074602320f5ca3d0ffe120c3a8851528ca07ac43e832f247a18343b988170a8a1b941278030865f20fc26a91e511ca21ec2ac94a325860e945908b45141a2cea0f5c51528ca1d442418a3d0ffe1c140f5923d0c1a1dfc3b988170f561e8c2a28a3b0dca4da419741eb8e0a1454a32850f0ea2120c51e87ff2b6a07ac4a8815501f229b43bb96e892a356d43b988170dca4da408741eb8e660bb451c89510dca03e40f5828b06e6570a382c75109061ffc543870494df29bc5d14a87947a143cada842d0a2a5194ac3875102c213cc41f873305da28e44af895112b603fc31984cd03da570c0af8a9511ca21ec3bc956b0d9e0d9c4cd8a8707462a42528c75109061ccc52843c7878e0e945e68a9d87a62faa54ac22f018d2a461be8a91281a48846424a9192ee25f44278851254e315c8908c54950f44041e5912515e12a161d28558947b28f43074a81874a0e9c5854a3d8a6e1ffc3a8872f14791c1639786e50e3e1c14b744a6f968e2e7c5758819163923965a388e5173d29b62008773102e2804372870494bb430c85f86632011296e3d88d62949f2094a0687d51a7d28f6b7480f926b917f63a2912f0bf928063a88a00943f)))) (q (q (ReplayFast.packedGroup 6 0x4a1c8cd896521ce55cc88b8cac958700c42088461087e0e2e96891e90801078e53f838b071a181c3248a7f02ea11fc240911718ce07462ea97010de2078c0e841c38daa18bc41e8c65045a12ec3a28c630c962b0c0e18c79015e321c4b290e7190931e653c86050c0e31e20e1c74509760e7c1d78c7f235620841e881c298ff25e44bb88fd109e53e463f4ac38f8a0fac1f38a0b22da21b43d28ac29913213c643d1910f6e1ec45b34c638daa20f41168c650e8a12ec6318c85a35620841eb8647164d318e4bc897711fa213c6318c7f973e2da48ce8b76845b2e645aa8b9b16ca08b45b94c79a25a05cc2a7950500621f94361841098cf1d7c2738451058530d63ea8c348c1f065445e4415882a183c0d081950352392a307c4150c1e3e640ce8e68882b319c63c84151f2131e60c481931ca1319e307900a98cb2e845d18b7916b608b45b54ac38ffe02d4ada8177013602543508ac298c74644a6f87b7161d308e70d8b48856b0ad41f14ac398462b0a1bac50706e917f632085fc942305845084c618b9643f21c0c58d0701275661f89d4896f062425b4be585fa2f924d4c3b113512ff631e937e946b1ccc51a4a01876228022cec7b10b391c4e8d68dc11271035638980d490bf1f7442f46e790821b9a1a9c7d106a52b3640f8bfc8dfb1bf4b484ac590022b3237ec6fd15890a463d2829094e71ef453948238e56208a62fc8cf171531761f7839495cb2d0457283a51729316e03e926e844b0fdc8b6421b844a086a08ec02100ce047262bc0292c1931562f28016989f05eca319176837b19e40de820a8b17422c2c58f428c170d8c3054c45806a05ba4c3c7170e361c444c34259a6d206f412c4c398ace1792615c571095218c2613c0f707ce0a1a606c07d00f61bc2541c59b02cd22c6397933c8c17480432c4403880622c478944c9813a182c0bc449f895e127c606415f8992205a09ec13d02be2a0c78b415f831a061c783413d9ffe3d640c18faa8273177c0af4037827a04e401b8ff6899b1de42668cb698471ffc241942c983b00240024c018a723072299c4410a650a7e14f8c00864714d4ad783230b7130863e595170fd912b625695e8983f14d436393810b6d307621587c30af530165f382d1187904860908c0498331bbc95241218a6a04822ddc5350b750a7e14d829e982f415c839829d1d193036400966e898f131c2db4991ab0e43d23b1c541061204221bac4bd29560dd4a5646c78f321e742dc45a19dfe264486c44598b4249b222bc45708b2435422990ca88a31d8c36386a2889f113c80d8451201d113e22a844f2021115e22a8456827b051c09e4457889e115c867445988a211648664c09a8ca0bac996420d841a3b5418a8ee8853f0a7c7394c05aad255dc2dc433b88aa0cea095c5db23e50486090811f287204aa2ebc4550bad1cf6125873d1826309438f4c01aa9639ea251c579094615ea5f9c15311592fc611b81138e6e044a5f5d2e7197927fe296863513fd1bd63da86f497ab1f2c3d888be95e72bcc6644bd3862225e25e6c42b06ca0a146224bc587ea421a5dfc8c92afd12e639f84b9052517f629685fc976b009c0128a91023d240636b890081271d44474927d01252ec634b874b0e112e9e69f835f19492e9611a801a96c31ec48c842eb85d652f2137c72705a209041374af3802a32a2561d60d09d12b063d887e8956f1b542798c08956b1f2cb434867859a543a24dcd9f10ce126a16bc2f905ad2406b7f89010c9d160eb01833f0b052a4639b8a9094c34c94530854e954b045c0844a95aba607d41aa4a9188561f0c99e4a8791b215c49ee4a71877e2ed2537c633255929b636b88ec94cf1d740194a6583ea283a528c7b1289e5062527c49f102d256636a852a89bb0f3c26e8958840f081ca634a4ba46625c4a7c4a3d84aa0c1c0e84a3ba14628ec7b840bf808a02fa51dc34720bd254e14f82a3209507e630f81f883b7187c0ed47158ffe1c3c38a847d296523767c7819b1e2d0d764a9835d201522f625b8f91034e3c023b1c461117a321a18ccff91d9e0c647e841cd839a23720cbc7631d2e3dbc0cb8fb48ec71d8c72a81991c8928e6a7493a8943f1f0c05a4a11942226d40cc8e4685b3089416c46ef8dde1bb404041c5838a287c8034a2f88c64c8a50fc1c51f2a06747324a15a04a061c8624a11833a26d2503c047008a390a502c70f0e2a1e024a9c35d12a526d674c8fb7032e3dc2470cfc31f12066436c4869a18a3e140cc8fc08ba7139c2e984e88afb1cc42be4829a0fe3a4414e905a897312c402c84b88c1f183c0c394728c1f3edc0c88e5686bb0d74307479785ca017a307c8631e1e065478446098e221c5c3c044b78336068478c435d830e060c7b841c5838a3ecc0c28e94838b061c0c88e5281af1e6c7174017802e035c1ae84b70c121a64150883f11ae0712304cb8b198e07e45b044b7907e12dc46b81f9171e07165b78b8916a229c45bd40d7802e183c304835d002e071452491fb171e2dbc4da89b116562dec18987d50a5a1d341ea882912f625e44bb88a9120a471c7e1902721b217d40a38707024e061450385950556035c10c95ba838b18241ae801702c242ec50a8a050f2e21a450280f902ea48f49569563006223840aa8f89038a42b4833834716551e5e07c877d2b0e4ab48be8a431aee) (q (ReplayFast.packedGroup 6 0x5bfcb01950f04ba0b620dfc8430a9207ec0df8645089d06fe19d81bf089d0cee5aa8b23114e2d5a0dfc713037d07ee32d8ba316b62e8498889d30b0207eca798b968137211c19d809b0e8a320a19dc84702e2210c19d484783c6211a19dc4bb10da0cec4bb893890db2dfc5cc8b9b28a22dca431c64516f912de3e587d716610cee42791c7096e4df419d444f889e2dfa423cb7917462d6c5c292a117411af63fe882f177916760e886070b3900a6014802f090e29020ddca9d03751a7e6a886431a79174e03c85d28d3b120caf2459da4de01d42e9458f875e282a2c1c3d71b25155647a90e915a5151e0c88f4c86770cec5a745318e561ca456d44b796ae2e049458b7489232a0456c83a315a9000e421800288ff1ccc1258ac488af20949fd940d18690d661eb8c0e86a72bcc6a8433b96b651445a641fb8f6246444b588fd12da244c39193bb12922124a8796030092086427d833a828711cc39187f323222a8c9c4896c8007050c5cd81430006185c5bf8b55107a06fe5cc8b9d0c8a514499c91ad16e6148c910864d29e62e420a1c0030c2e15240fd883d17062e7c5d186452dea25ec3a2816316b211cc4bb91c70bea1e4438485f90a621e543c3816902ca05844bc88fd24a2244c47892ed0f96272c4e7865b16660f5c1a98671028628ac0c181b506b2221c0df884683f7185c0fd844f107a2e12227cb810f620ed69438b2883f720f430b865b0ce2115c3d8919112ca439c0fd8b5b05cf1914b7a41fb88ae1ec48c8896521ce47c4917847103f62cd4322871283f7152422b8535076a05ac0b4816502c21ec48c8896523e248bc4b688f10aaa11cc4b588fd24a2244c49787d1250e2d240fd81430342066c65394f3163e54945cb93971365050e22785f5204a405480f853102860b9c7688e0301ee573c1a141fb82d62d244eb87d102d205942398189145626f40c381830bea06d465387950a62221c58f8359108e1ab40fd8b96876b11cc3d8919112ca47c41c985f915461e3429894f3076a2e5a238c1e32dea2de222bcba10c8a2d5c3898ba088a31ec48c8896b11fa1fcc3a186d70b062522218c7cd02690ed63d8919112d623f44b6892f2776212409a9603029210c2090c79f0f4a048493f433b82920cea1c9c64508e10e2e07c9426870f1c1c1c343699002153c45640d781ae55b20f1c17116f2190c5c241718c8a191c5b6409b97062d6496e8b76800718bc0b8800316aa026c41e8b9c81372d945cd8b99103e1f2c975896521ce192c90281e316024e5c4984003800605c4ac8810b013618bc338883d17422e8c5b58c8703c625b44b587c5125e237c357834506522de49d78bfb0b6e1f24a928b97085e330a188cb25002a2ce20aacb4507962cc2001c09b02e256443a2862f0ce2000c29e89910b7216dc3e487e3085e047c8d4897b12ee24bc4278c87173e33545ca411f903e16c49cb82dc800718bc23f8c87000625940e890e70b62047a09ac7432ded032606495830326063c72140c9a69e4092001d59108ae03e4a37958702aa01d409a830d28ca0c4444a81c9019208a41b48047008a000c5038e411c7e374432387e7092233ba1b4c38b0f622a5c943836887170dbc45d920d151a2a841da8a7686230254a614171813620f40b88311047624c2188c171107a026c188823b10f50c460b8809b062208ec0578c8706fb259487385b12ae50c7e4b290e71f410c465cf8c8712ca439c11d8547168905c6317883d02e22e745aa8b9b1a3a4a9c4b290e712622cbc1bb8529280d05c6317883d0cb619c40b88ba117462c7c643896b11fa0c4429e8b351a9a53cca9243119746321c4b588fd0fe62dac4e989d7174231945bc86e10f9e14942e296dd062236f44f18d8882e3026c41e867106fa18bc2288171015e16c4631417188a21f2c2ce81630c5e0744302817302ea05c458e8b3306be0be41eb89612ae61b5c4bc838b172905c63a28c8712da259448990e72dea55cc1e282dd063e0e4c9969287032a2c8c59686d7109205c470244518b3a1144643896521ce3e849438b2686fb2e7c1be8481a50e2cc223fcb9f08a32da45bb8a0d166510fea1f96d316810f1e40f869c87271f8c946843f18f90e2e3f19506863f0f6c9cb83b1181226a211dc3af06020c7c8b6823507d6007499295050e221ad2116c4832c55047e3a291ab28960f1a04dc62f013619c41c5883d0daa08b4338862f18ca12ec3a2811f047602bc643896521ce16c48d4411f823e561c2a28d5e8717564429e85b90b6e1f8c23086f121ea01eca3742c591ba06240c78f0684771f143ff83af03a20c041c98c790c0a181c3d687e50d3e1af47af41e3823e561c2a291cc83a329e41f38a7e83870d7425b88bd10c63c2205ccb45079e2c0a04dc83d0c5e070c324853d0172443c162846103a221ec49880af013653cc1c541d1838618bc32480b9221e181c896847f071e29f41ed81d081370f1404d8c62817318bc0e18649073e0f9c1f983f503c6443c0b0887b126202bc6438965226a16c463180b904750b162da85b70fc63034937423b8f8a08ec19b8bfb0d3e1bc4a36807d25e1026e1f583ed07ce282c8b6886d0b1e0f8c182917502ee1144230809b012a1bc435f82c488ff14f453c912d02e654143038ac283a3192423f8481222e07420f1c62f0c92078a631c37d2322) (ReplayFast.packedGroup 6 0xe1eb7a89772206471c4bd891307a22bc45a78a7d0bf20e1cb504af1aa26489c36a86d728162df2557cb7f16862e747038b5494e3108c1244941907e1efc4a0935b14e2117204bc09712cd29c61fb8c269283117441c889300122e645388aaf173a2e244a08ae69587037cac94aa79fca39f40c28fa29127224c180802c912731cc31285350f7e1fec3d685a70fc60ecc1cd83970e22094441f83eb154e27a46f38893256d2a9e41f86a30d531efc354802d0ae2163a467c83f12610e0e553883917162e3c467869916f62bc4053838311ae2d445c58b8f23f62bf416e87cb21ee26445714383971e0e7c1c18ac295e320e434c8b8b02f605845bd8b8f014e1f2c639862516a211cc569933a95df3d940c1900295a70f5c5954857868603dc42b4ac5a8ba16e2488d34b285e1f84a6745a5922216949b64aa78d32363c5534ac387662cfa553c69926be2a9c41f8b88954f18cc34c861f17162b8c41c8b8f2dea25dc881845d077a0ecc58a96eb167d2a8e381952891631f0c018842311612a8623985fc801f003c38794b2952f0534546c0f72c6604b2540c06500d614840114a7d969e05ac59b4a77962a18fc58f45e78452179a533c0ff269528ae2ac8aec8717180c1c54a17a1560c5c77e487784820b4443b40c78eae474438f91cb018d281e251949293df3e04853834720c1273e09683228c4f189c01e48c7824e17123f7c7dd0fdd016e321805a8def18e417e824521fe1e1c31c816b1d1248944b288c7231e246437b9222939711a4a3848a3a3f64c8416f83db1a66527a135c72b257e228c13549b3809e4a124d4ce031bea061c70b499b8916104caf4849308de174627885d109cd26460be802c91eb07d41668a6691cf1ec43e5968091bb000c34a48bd8c7e0f441d185870cd225944bb91069177149c31b8bea915b1f2ca06857fa546495a2aac015161112e65c98b2d00c22d8a238d39b16c90ed648c8851120e55fc3338183240d0c4e13d8b07115a23d213dc8f515e20bf445d8afd062615fc4cd83b5107620e45818b01160a11c429a95e307ce20d41f6883304f64ab457d817b02d618e47e18555232212e44b2823f226a25a213dc8bb15ea09ec42489c515fd0ed61da800525c10ed658188bb15fa2be42e38af1024e0ed457f87df117a5acc41c8b0511762bf457c863d0ffa23d41f3883521723e141d1962f15dd22f645d8afd0c7a23d417e87f9062615fc57d817b02d6360442f43b596061acc41c883b076922ee47a883d160e22b657880151605229e3d5856122d921c63dc9109074e21c2443cb7f173a0e0c5a148758976347c5bc486d83a621d2382c7451b210926126824889231244382485790ae3b44712819f1d79215e42b8e2f030a3b0242bc1930312388a423c7b12aa11d06b188b488cdb19b4001469f8ea213b22d9c5b309d21d5c7a5469d9e961a72324d2510b890d761ae869e8c1f042c2c7435d8c8a191c69241bb878e06ea0e1c35d0c1e070a317c73322c9185e52392db00610e062a0820907010d661ec83588b9f1104995923b09d21c3c03a9132828705ac0a145c58fa2329a2cec6d50dae4a520dfc1bf166d133e392872d15cd053e0a7926f072d000e420800288ef0d7c592447195ee23d40308af0876b2c145808af915fe1144578433b96ea2c9c5ae80611675035606a8c12805356d40144311899e33320b2c91302c9000e343800282cb1c8c5ec4003800618640b28b83107a18643118b5f0f6e210c5bf83b51709059641e816483832dac0b4c31116cd059600186230ce2210c19d8ba316d22e7c5cd87b30f96149c4e589cf0c8a5bd497386fd12f625e44bb88f9127a25544978905238e27bc2fa816902ca1bdc23b847116ee4e0c5ca86b90dae543c0e085cf17b21fa410c885688e317144fb90248677210c33880030c32188c32d859d067612dcb3c433b8a4e1edc24589d313ae2e845ce8723232225b44b58965125e244c46f890511fa47c48738471270654945cb85cf0e861ae49dd950f06761d92238c47103c617149e28dad030640922cecb6b16ce2d943e587b128a246445ae896b12ca439c9c191ab16c65b4c592455f95da442458f449991fa1c8c3db87432a1e25249dd96030dae4fcc10c80490b9a1d9419f849886a70d4c5cc449981b62a9a19dc2190b9a4dba153c955158d021e16882a6800720f400180870c5e57a419d887b09321924a8887c9015e157c42189308abf321c4b290e70b6246aa24cc003010e18bc19d887b2bd219c442180af03f6113c4b290e70976120c27387410ebe07ac8d4433b8006021caf4862f067619242db862f0c9257a42ce862e86770cec25d80870006104c338849916ee2e7c5b485c5142e191c81288f921ce239c412818d278912660018087067619c4af4862f108607ec0e88607089e259487384bb09ce1d7c9028312889f463c6438d1c8677000c04395e90c5e104c5b58ba316b62e8419d8b790c9254442db87e3166a5644975884303a225aca92817311fa3534969858f163d0cee5d087b317465afc50b41fb8e461ca45aa41bf964600545ab409b87963142043c0030abe185c2a484130ce2026c0fd81bf17062ccc4218b9f1736191404342d992022e52043c74502c62d6423996f512f625e44bb88f1125e244c47e91c7093217e494180870f0e1e44a798709172a))) (q (ReplayFast.packedGroup 6 0x1a2c34188dc9393532c189437f85fa0dfa4e0c46729250ae62f2851a803f007c15c40cd803e03324dcc01f15f926de00f8a709367007c57d49af803e2bd2336c01f0cd922c600f88b0935b007c55d48dd803e2372124c01f049100a600f80288007007c001447f803e11fa0e8c01f03a10a2600f82889357007c60049a7803e31524d1c01f1831267600f8a608ddf007c3774951803e2542174c01f05d1005e00f80168a2f007c28b4071803e01c2145c01f0515043e00f810e9333007c60542cf803e0b3a4cac01f1b61263600f8a9a9313007c5494877803e28d22b7c01f0add01ce00f807290c3007c6014813803e29fa3edc01f2765109600f84248f17007c3c5474f803e29ea387c01f14f11a6e00f869a8d8b007c53a46c1803e204a358c01f14d5147600f851c8a97007c2a54685803e1a122eac01f0ba9185e00f8a628bff007c512458d803e297a2bfc01f0bfd157600f8a588ab7007c52b4539803e2952289c01f149913f600f8a4889a7007c523448d803e2912233c01f1485113600f85388787007c5204031803e00c2040c01f01010e1e1c390c50cc643021c3c65f217902de85f80b720110b2e3e287fd0fc2215469a862a850755fc2fc8473169904d63a186d7026a550c3b2421d8e4e21da0fcc3e722d9076e0d18f0e836315748b6411d8fca153a042c18f1cbd01ae3a2828280cf13f43324065870e1232029d131104101463e58bb6809f1f54b44404d84822ec2011c2f913fd0086b7a87cb0afd007e01189d11082019c03281b90046274441c89d9136e18fc4e480530042007c026804f00a20d0c0bb9277071220fc36081f900d62702028c02313a202141d9805124ee180c22e405180a602141ed8313133a008c4e883b3136e27241e2883913b218cca06897b125e014441f89c12dfe04744dc81aba3a2196208ec02313a2272441c89d903b64474035c9ab18c2269a029c02313a2014c035408580462744035c8390785014e026804f00d6014c2f9406b80462744033806500d5014e01189d100ce0194029806b908206e2029c02313a249dc15083b3107201340278841136e18fc22e802d0c064e5c16e89cc8047014c16589d908ce27043a2806500a2013c0358023078a209c4bb884f010a06ac93b899d023a26dc8de89ab07d64ab44d3852109ee27ba0d5c04d009e0fbc1a1411d80460b2c08e898d07b60f0a08ec0850046014c1658051009a013c14c83e3023a26b40938e471e760fbc1f6829d0281047616589d90fae021423389c10e8a014c01183c5104e25e447e89b3139217042ed87b10dea1fb408e899506b6163a042c085035619344d641ab810a0b2c4ec84671382014c32589af0e2649ac4d391f5135502161658467266d008e02982cb13b2019c0328021003e01340278023134605dc1e885f32a9e26d2029c2cb13b218cc322863f0c8e26bc4db89ad13661634340911280470134027802300a627344cc893480a70134027802314220b2c4ec846713821d140338065035e06e44ce81ab135a1a444d9402380ce0194aa782cb13b2119c4e087450e4601940298051003e013402785f302c249dc3018513136e2a0401184f309a6267432891cf0b060f5c4d680b112f608f412f8127122606cc0d88e3d1e6e3da46f48769043a11340424513809a013c2f9864b24ed119e16589d9108626dc233880300ce0194010801f009a013c0dc863f068605dc93b89c901da1f2c18983d9280227344bb83e707d60e3c427899d112a27ec1af92ad132a04748b64467859627640298051108626dc23389b9196e1d3c36a89c913ca1ec44ce89ad0bc24a8c91b44678c660b2c4ec922112ee213c401908113f50b2e165883b13810b2e4e48d5913721d0c4018051009a119c4c683df141e1d7416082cb13120b341288e1514d9119e4e48d5913723a044ce43ad8fb6186a15cd10f02ea05cc24186510ffe1d44397871f143615bc12a843b0c2e09cc36240cd820a03340bb42099cc2064c0c78e3e81831f2ca2f9572800f119ca05846d23a208c43f187572c4208241d681510102001c27480c11389001e10483ad02a2502c43091d10462001c2ad87c30b490826a05853510c215043d391d10fc61d5cb1080750572139c52382090a25178e3e88a508a27139c387913309d10ae6a058779018f1e9c3ce91d10eae311c23c873709e21c7c15c80c688cf502c23691d104621f8c3ab962117ee4ac42f185130102139c27484670e1e03044e286790f3a1ac257fc94f17252bf63d68afb060648b22e8d1c90ba10966505825894e329c446c440d881a236257bc47915ed2bee3e286850f592be683f907b0cbe3f8a57bc73f0e3d292e12183a514960dfa57ac7c5049a09248bc828a95e71cdca1a4ab395c22ca44808b7c955f4324833829b212d08568e484a90429279e31c8e8893bf0bf43eb94e08ce723ec5cc466d8ce619b248bc637122e25ec8aa85f493b7405474e818b1ef1273e0d0819b1eb125064ef8bc913b5247e0b59227119231b2449c75f156514ce03c807d00fe273a249c841070f18cc88788931282189441f883907060e1c5ab8b81168a279c5d04387955e14d43df838716b62d245c2872509ee11cc913891723e223c4489891f0926199420985c124fe03dc2998b972a4a2fb21c3c7452dea25ec1c38b3d166e2bc623984f71ba5) (q (ReplayFast.packedGroup 6 0x1a642a4872307062c543be835f22120be4476896d12d6259443886d50dc21b7c489925121ce0dec3b491dd09f603745c7425f8daa57e2092cb8b0f6230c4595409bae2a2b4ca918b8b09fa2cfc40f809b162a0494a0691d3094a029a092c27b0f6225e44bb88af24a223f4427910915c6282459581d305f20d7c2e28d4d0dea0c84092812710fd026e34c8b8b09fa2cfc13d939706262cac8ee8977109e097c3568b6f13ea1a6413d8b8b0f62207c04d861d1785097e5958b8703fa097a27ec37718bd097e13d8b8b0f622ad4a2989770daa213c953837a817b05848878cd881372cac3eb89b11716317c3d883af272e1ab427e831301362dbc0b0874d23ba191c12f812712f225f40d7890511fa220c00b89bd035a170405e8c210b261fa40da85e7111913be0b492a5037d0dee5a892a50d310cee1688769127a439c902428d8e6e08e213dc383171908862a68b79044220ec5b9422184422dbc2a6883d16f108862778b7716ea15345bc8b3b044209ec1ef87b10e461ff41468b6d0caa236c5938b71186225245328ade851b05ac31c919112ca47c489a828310b2532c1bd422189de2ddc5ba87b1167608845b689e7232508862778b7716762dd445a8b110f8a15345bc875b05321ec439187fd0caa120c3358b710fbe236c1f683e7164e0cec618853704422b7c4dc81f1011e0a32335c4830a9a2de432a8b7516761b5c593833b249a058411044ef907213ba307c75b239d180638d89ae8afb0f4441144ef8a9a2de224ec6890005102e20f824887ab0ec445143598c864de21abc64d11ce53ca1a5c853093a15f212cc53b06121eb211cc479143506ae020804b16be0964420823903562d2a11cc3b30082096402582a116be21048be86990c6e20e4016899106024e5ca0f925f127225ec454892f06960c4c56e8b250e4e0b4412096ff07aa01ac277823916c50d2e5af86990c6e497c49c897b115245f49cb8301283e1d846168bd7193e1c9c168824107aa01ac2778983047302ec1a541ab85421a64043c74509ee11cc6e989168097012c4209522809700b49cb80410f8a0a8412c865b07661cd44c8835707d6163c0858239081625e402587cb25ca155a025d3970542096402088390cb60c041d9873513220d5c1f583330472102c4bb91c712f622a433c858f01ee0fbc1f683c50e8a06ac2938a890bea1c1c5818ae905a2021c05d804a83571d845f38c3d180a29a412084ef035602ec0a04357a72e196c3a2876123160d5c11c8161104225ec4bc8977115224148e393e106b218046558a6917fa1f6c693460191fa1f14972880d0aae0d6c30743578f9226b425d425984b22104245804105421a6441f806797322d945bf89bf13761f2c2e587b30c6e149c03388ba84b321041d980410c521172103c3db04a2081a020c3b311ae1efc41f82a10ff61174016917d0dce15c431b83570c021f24335804102c20a0c48c897d0de624e456640418ff60ecc3df845d005a180402093970602264439a93b107360fac38e82570d52096435286c3022e2662335c8390fc9180618087ad133a0fac45343578dce0a842b88637076645f401693970602264439a88d70f7e20fc3fd8d350d5a1eec3e48c2f104225ec454892f12260d5c578866b06262d4c3008bcb2c2a3262300c6d72dfe193c5dd4357854218dc41f802d272e30bc410897924a22e645978b91159a0c4c1d9845d005a01044c888d70c021cd42a482a103fa365436a86dd0db61aa41ad83fd07d60cac1ab8fd91c1238ec76e457190820e0a020d6590ae20102408d10f2226204440a967090c320e45a3886118822cea430cb45107620f43f683df167e2d0c59e85c70caa4eec46d8b408fdb1ec466d42a7824e0d7c7a74067a5ce0a9c03345cf9682031e3aa87fd0fc6195c2208007138a48ec06385ce8f2b10bca86478182ea17522fdc699116e17ea242c24d090a1c7a341ca172171186e279863300d5072e07181ca8bb75a843ca83d1274912068f7854310c215fc2ea40dd81ba2a521a5c4f308f20d2a23bc92f11521d443e9874904820f540fe861b24ea0aac152842f0daa02ec16689dd0f010d2e3ab81ab09d906c61eb88cc818320f442180c1108217045d08b9d17464eec4738b968183210c060868322250306060884109021f2c0d887b308ee20042ed85c116fe0d2c3f687e906b61b5c5be87e3065a163c58986f516510d2e5c18b7f1912255a060c84109021f2c0d887b30b8227bc5cd864d000e2e5436b80c10fd2455c4ab95d706962cca4f7c1b1196a12024f2d3bb165912060d88841173e1edc4218481173111de473847693b345245c048e78c9a001a23bc84308ee2e4c4208b9903622e7c3db926102aa466a23bc1b108ee4e6c5a1447788ee239caf549d190722d6a473c1b100c2210459944778b8211dc9dd8b4088ef176c25c85c1277506c62ed81b1107a2daa0d8c5db16ce1f2c2e089d110822da43d8847715ba27943f487ed06b6210c5b2874511ce1b5c4ec8823073e4b0c5b18b0f011620043f181b093cb255c4aa9103109e439c8848e13156a2c3c94e8b3888ef176c5b3884116d227442e08d970f621d140608c210daa4ee423b8b0e93b31ed43e5948893a3176c1eb8b24800f110400346bb8d763fb40698e028d0f1c5c3889114825f0f6c16f812f299a234a338c6710d0e) (ReplayFast.packedGroup 6 0x2c4431d8993131e2c6c3e581650b8e1ec498f86650cce09a426dd407161109a63d8897909b625da029c165052e004458d83750f6205cc58f87cb131e264c88b8b170e9209a453b922100a64c7c4bc89770cce136e47e884f26fa2b1a134d117162e0a5c0088375163605cc58f85cb161e1874586937d12ca439c1344165852e004458d83750f6205cc58f87cb09b6445c58b88bf23224eec36b896d0cba059226dc29700222c6c1ba87b102e62c7c2c48b10852f0a5c89c8b0f16360dd40b98b1f0c322c34975896521ce210c58c855d2ae50a5e14b884316310a5e14b8375963a2c6c0b98b1f005a566214bc173163e444c5888fa112ee213c24187ff2272192c58792eb161a141c1ba800d299a0a5a134ca772441076641f8b1c82e705cc588883d002218f441e801102e62c4458d85c70f9e20e458e87b110762c6439181d9161e4644423896f0daa21444bf92a509ee2c320ecc173162220e441e883b163a004458c8b1b237a07644b5875b162e1f7c31e931482e71f8432b95e3078a05cc5898839163a20f49a483dd00220c4c58486f7161505ceaf183c50cae443c0b08173161a09a458e83dd255a2c3c3db87fd1616251456a94cb0626136c9198971189505ce0b986bd0eb61f843fe88108d7b05cc8878161163a1af44b2913509b61b7662083128d7b4df458d44db961624245844173a22e2c5c29e910f2bc6195c3ad925b09b61af40b9880f06262c243d79195163a10bc953953b07591b6e23c92a506ca2f345f8875709f51b0e41e80108d531d448994543a0be422414e8e988823150c20844818f561202074c3c9123d003e074800e8d4b0efc5f744e5947e5ba202bc4e500ad0eae9d883aa88531f0c214468d8f6a465a344c48d0f011a1e3fe89108d03200439e466f8cda585a14ac66d05291276a5881aa85c71c6c343420785c6081a12cc80104b1001e00394f2857b1a0424e4231a81647441188441000e1d5c27882bd04161f8c91d80752b4d0ba639982e88cd71fdc42f40f58fee03d202bc0e100ad17b6233898880df134c03745e7804a21aa1a4c3490941166e5908b33074a2b5a2c9cb2116120e8c599442988521bbcb70456d94ce15b22b9c3d907a632c213fc79f13e107fe0ff827e8adb0e5c184934a841b083448a456791ca2a1462941998ace3d947d681992161159e4e78fab034e3c1a2aec3d71611150609681310a82040451b41e58d0a26cc69a81e50ab9109603f85dd0849135e26b81ca8a171e843d385b8881f037c0a9918b02360094184941101890d8e001840e8593119cb1640b182ba17b2055c7fd0cdd024e23c87c308564a948fa836301561e9c2bd846d0a162f6c284809311d20b240b380b10b36315a285d2a506c61f0c21580ab0f4e1a342bd40ab815601f403a92a50e6e1f0c21594f10a161bc22b0cb2d166a2b5c3a488228a172f6c99785d889f702ac03e87370f8610aca7892a506ca352c2ec86f081571cdc3e1842b29e24a941b284192cc602ac6aa8a910bb2009c35180b08993157c5d140ab88561cdc95287c329e202ac20cc46b0a160202055c42b0e6e598c47484fb0c4a47d4952847901561184376856c815710ac39b966306ca07a41b187c329e247d404080ab13560b2639b966311d211e457982c91506024a1b1c4fb0e6e1f0c21594f123ea0d9423c85610ace13245ed85090ea2024c47484fd09d6268c54c80ab03d21064194803108760d8c3d6882d0fc9132639b87c3085653c495284c909f6189439b842b23ea4a941b2966309fa1a8c4748479199e15b62b684ea89fb01d408c8bb5016113ee39b87c3085653c4952921302b6132623586f0894b1d846234451921e22721a7c34f08a2063c0c98de9299a38f2228c9cd299a385a1a7d00b1e3237e40d294cd1cbd09ee9b191ed029a0d3c9a54125936a02f605e819f033638f205ece51034a3c2204dc5350ae603dc8bc8ac48023037459f80110626091413d809b171202f45958be5246625c45b08b8a8023123c6208010817b02f4008c09b1712037459f827b0e4600440928ae280232dbc0088b7b0c8614b424787fd01ba2cfc13d8b8b16561ec43f687cf05fa280c4e48b50802300445b7848f01ba2cfc04d8b8904f619545958b8b0f6211448c88b8712ca1f7c89a9349070724241894011891e1d6c3fe80dd0706058466c865500224734b1a80290a8a18c41248af6891f2e3c06e8c5e817b037405e440f81ba2cfc20784c90625103e58a827b01362e2406e83830dd6123c5ff8965226a25b4497840f15c62cfc1ef8a0f171607d435c8b870fbe2cac2529370891f09ec58a87b901ba0e0c3758b3f091e2e3a264cb1504f6026c45a8b88891f123c595440f81ba2cfc1218b1504f6026c5c487231446103c59544a581ba5acc66c440f81ba0f2459f40dd81ba2b8c0be80dd15c60ec413d8b8b0f62026c5c48b2b162a0d7c1aa83132a3a2e1c2078b8f0eaa0f7446d933f22560c2426491a2881f026c5c48b8b04f61ec48cc43558762200409740dd96562e2c3e8827b0f62026c5c480dd06264e5c58a835f22120be44b5896524a223f48738d4d2c061b545c3940b16de049c7d08355081e2e3a06ecb2b171609ec3d8809b17121a644808b8701ba0f4c1bd9719171d0dee3ef832187ba267206ec27b01362e245c58901170e0b443a3825b0fa2))))) (q (q (q (ReplayFast.packedGroup 6 0x136e1cc918b1a951366a8284a68993177c2ee8512897b071c9b48031051603e48c54387870e401ca84900a893706fc5ad43a9a71e0ea219ac6170a9d0b6616c8aed0ffa013c23c875b0e6e10ac19a89e085b3076432282d915ce013c24d8aeb065e2ba495286d506ca10ac3a287cb2dea1ec44bd8979122623f43b287e9109a13cc2e0853b256612f42bb846709fa07a408d449b809e2ba424d87b511de010224dc2d915ce2ba4b7a897911fa1f2c95286d5009e21343f48535111e15c21dccb45074a2e7a0ecc1d906f7013c1bad1130ce90cd625084c283b307645c183350df507660ec83750625076657082d916fe2e0419a8b8503b20e941d38b3d00820dec55941d985a209043d881d904d50dd619a8b8506ea0f8463d939715210dd65c087b115c2126c594433597020b645bf8ae1009e0cd45b68375170605c43d887450f961c9caaa83b9074a2cf21bac8ef1082010400887b51b524a8c1ba4335970213245c181ab0669132640f8803256a21121dcc7b10e8a1f2c39388212aaa25ec1d3891300824a949cb86d50c9e0c4a16cc50913c2013e30e804f05b22e1441d83b88937105c59e43b98c3a0b6457086251706188c0088b810f6234e44b588fd009e2e145bf837516da31040638ab306250dd61ba923685b3126c027826907720b64576862300222e843d88d3912da25ac4978905272e0c4c59a885d16f21ab45cb837524e9126e13483b906f6024a1dcc04f0772010431284c9174225ac47e92a509271b546a68b34877309a430e83b8886b25bc31a87cf0863171c1da42d98c4a2e7c3128aeb009e2e8c134883b173610c4020939706f60c4c16c8b328863189430e8269009e2e8c18683b987ba31ec54842698c4600441dc82210c6a14b43128269168e2bac12190ff16650ee629a862504d2013c5d18657000e024a1d6d22311924f8a134c04f0c4609a41dc8b450f6234e44b6896b125e24140278b49168a0d9c31180111642217411086570a6a3104003896306262d0421783ac8773188c0278269051b004412183a50c7205ac8a18859070a24643c4896f143109a60088aed15d22b643d88ad70fde0f2456f86f70db908e60b58639283203c68a1805392ca47c442c404f809e014c31180110c3a03c456b823906262ca4598863717aa2c8440082510bb22cba11cc01116521d3459887b11c522eb2078c6230022013c30e80f10ab22b84574863717aa2b9c3988239062647744bd892f254a23ec36a843481e3013c078831323ba25ec4bb8913109e34e43d892a50daa024c327867281e3013c395862300a618741eb80f083b3074c1b240f18022076431b828d01e1076640f8b81014e296a027c2690c4a014c0ec8313173e18945a3861d1706188c008804f16ee2ccc312861d1706188c0088ab912f223f44bd892f06ea49d46a68b950d5a01021bac6d52549013e379890710a218dc296804f0b8e27dc33342698c4a014c1468b4683b318941eb8b3280a7189402981d91665080e55c897722061bcc48c85da83b3189402983cb0c46004430e8b830c6e48d44bb91030de624649d3405386ee207c31280530ace05961e582fd0fae126a029c6230022187447f8b2880974884596404180a607641dc837516160104587804b0c5501061ba8b0b00a60594189820300822c72101c3751616014c1dc81d910060a34316416582e62c7c0298b1302ca2c440ec874d25da11cc5868625163a514458d4165877200440298b1302e62c7c101826902ca2c2c0bd88ff09262c720b2c3b9002205cc58f8053162618dc0ec880108622c74316847909b21e1c3c688bf16321d448c091cf0626059482c44d98772014c2188b1d002205cc58f8b130c6e4ce458d443184d2014c0204269877205cc58f8053162609a40ec4203877205cc58f8053162607641018269961e18ac29396a100962c2a101c173163e014c58983b9002218dc29a8007162e07644c789931636080c2e0856304d22c7441f8a7284d348844be88510cce19943e98bd504d1080e0b98b1f00a62c4c1dc80110c6e14d40038b17244225dc8e3897b125e076426c85b90b6a10bc48e84310daa2c643e192a504062c3431692270ff62c2c2d594cf060e21dc9cf44d982e62c7c0298b130772004431b8535000e2c5c91089772206471c0ec87990f422c249d38b0b03562c743168bd508f210ac1b280930e6e53c458c8bdb1aaa24ca1dcc67103b3014c1ba8b0b03b206ac58e41d983b21ec458d41d983b22c640298b1302e62c7c8c8896521ce0ee43228938877305cc26c8b1e86eb05cc58f8555163507660ec87fb163a20045858053162605cc58f884305c323fc00841d982e62c7c1708b1d163607641dc959885c3210c0088173163e014c589863703b21ccc1ba8b0d143a46b46e083c52442208458b874d0626091c91f82e12b5622121bac8430022014c5898173163e18dc0ec87510a1211e48e7949316160c4c3a683cf1aa6278458741d983b20a5e421801083b3014c5898173163e18dc0ec817309b62c7a0ecc1d902cb25dc0b98b1f00a62c4c31b8805235a2c3c58688fb09f5014e3ff8b1b06ea1ec414b801102ca2c643a8805322262c442ae897912ee23f4427923726fa1b5458687312cd214acadc8cc48abb05cc58f82970022014c8898b110c76136a029c173163e0a5c008837500a6) (q (ReplayFast.packedGroup 6 0x469cb7a86d5126d051e008800f0c7e00ec0438735077a54c40a383d1281a25ec4788913035a2d9487e81550bf506b640f8c611261051e5a18c61167103a60e98011001e18fc01d881916863184b7a8b3912f254c4457839f0d1a2c82043c83f010d02e63c887930df9021e4208011001e00ec05c801516522104008800f103e021c49840b98076003c5a1884b167901960b4800f907202e401d80e900820a8441c8b49128e051c3b0848b0f7e1cd40078aed04860e84420801109ee06b411e861f2a6214dc88987c71b160fcc115806516f22f3ca0b8987182a085c51982a7166908f60088b4900820bec5c28473075906b641c800f15da251c18982d10e8e03a402082a11692051c147893f220606ec815400f8e6a0a8441c8b4901d2010417d8947028e363c4208b85002213dc00783130e8e2bc446293f0801f0efc01d80e9008220e40a3848b05421fec2c282df27d61a943af8b35001e0fac3a0817b06be3ea2074c839054221ec1de845d0e6a210441c8147054206b4a988b4900222cd457680e91709089e0c78de0835b2a1c698830507f626dca7a4147907227443fd873b0172189446b84b30db502e6150887a807720e45d08147007620fc5cc884117162ba41df8d8f16ce02e45ba8d0f19ae2d5a05cc14715d200ec4208b8b0906312418980b9127a439c82c40b9807620fc5cc81ad16ae445c5c987d3028e2ba42418c490626443c0b088411716544c36a899127722d1405c8b1b048a46ac88292a8835b5a8c01d4147807620fc5cc884117162cc40a385e112f623c448981552d462d5a0aac7270e8a13dc14795130906194416886d521ba0c4c95b875f1335051e5ba883f173221045c58da912fa220c4bb910312f224144bd89130c762cc412d8745007617c441c83d7024e2ff45b381d900ca2d5c0b0828f18da06b416682d1168a02ec449831280772f1c01d81ab02a900ee41c8ba1035600ec5c088411716051c1df8b5711ae2d9c5988ab116361a6c1e0414790822e2c0a38a8902d62d120a3c83f173221045c5863724ca25dc8818b6715562d5c13488ee807720fc5cc874510822e2c39284f7170218dc379824f08e6248455e823d123223cc01d845325da245c24b85f50cca355c48980a10f2203440a3828f0e120b34113823f04ba4ffc89389f88547232c7ce82a31c9d0a6e20c92b284ab0c5cab48ef8847718dc4914235876a25ba0e5c63b0b8e43f20e3c64d02bf110447396af0b6e531446e415d8ed61dc438f40c98e5a43ca040c8010996038ca2486a880f720ec03d8301272e1db43bc808107de0ff499a91772762282c199825711c612f44ce86790fca10f4367408190861dcc3bc877f0eda4e5c41f883b00f60574180830d1002005c0af8a0b0666493c0e595630cf2088c0e380810c5a2b4425484b10d7603220e3c15f249e20ec0ae884300f6005c3b9876d038e07443038f5e838f4e5c180815f066619e441d807b0afe133408e415f90760574421807b002e1dcc3bc883f06020dcc00e83eb06e2145c8bb93b12a0a18b42b78631038e254419c40fd838e00c2040c5110cb101ee1808081073601ec0ae880124de057a040c77f046a0fbc421824b060201ec3888255046a03f411d807701020a6a11dc24b06021c4412a845901fb01fc23584630d6a3162040c7171002092c2508251107e0e44171871d00f602041b88a0b0ef203dc08b80fd221e18ac89f823a853709441718235107e0e4403d812d221e142411dc62d007908d603d82350a3a1c4414d8779065608ec231845886571f1419586aa85374a6c927423580f601dcac0948683c3254c73b829b1d05071e21186b480f70dcc03d414b90021e2c08ac257006101ee03d815d060220045058333029604640a9811503c208d40e3815f902e057c26342358a221dcc3bc876d00f62004269878b0c5e1ad4af485b709aa1944a318629076e189a0f0c7730eda20041a487790efe1f1411a881d0d02078211ac5190ee61db440083490ef21dfc50082350d6a1ac46158257069508d60e38c6f22f9078652784a904aa1ad20aec469060207848b6815d067208d422c41e188d2055c0f084598a2a02020f0c30102ae1f1440081e10e3a095c12a84591396045c2b5899888b311a422c947c83c30c041cd80f910020dc4199881703c202742468178892b055c00b42ff8b62308a07ac5270c6e4b9c4aa88f90f664b94030849524ae03d42a9822905f60bfc79444c18a6a28da213c0f726b5093e23984f72c92245a032c61f00ca5722006d10b0c960032083c96b12f24c72006c4830ffe186439b956124e253f44758507098248f40478107084e534c3a7800d049e567229cc8f911be439c4b5931c8a5f45b450581050e5e139205ec0bd034e06a40d08e308527232c7d14247848e0a4c38688d2863740e4819831b2139077e7728edf053a38b2072c24b0ae222ac072824b2b8e14bc03d81df2a9222acaff808f01ca092c29c91bb019a317229cc7150aba49c2297c8ab01ca092cae395ff011e0fbca829335267e1e7c3d583090a72468c018842108f6582435f876b0a5d15c61f783988ac73e248338347215903260e480c9112a05bc2b1803b0411158e0e480c9188a1e0a1aec52906b9157689685d50c0a48f22aac6711089035eab6879b1c42063c06b44fda2b24b3427dc0fb072d) (ReplayFast.packedGroup 6 0xed4aae8188841308244ed42c5858a2bbc7d64009801215521dcc00907710ab600482ac8a1b002462945018012159a277c0090b35133e00485928597002416542538012094a266c00911c912460048490898f0024572431d80120c7225ec009191502be00480ae82c700240b144b380122e9a15bc009056d12c60048612865f002419744a1801219ba24ec0090a010a560048294892f00245dc449580125712246c009159511b60048ace88d300246524463801230da22ec009173d11660048d3e88830024671443d80122e0a216c00915d50f2e0048b32878f00245bb43c380122d1a1e0c00916d10efe0048b94877b00245ac43b780122e6a1dac0090c550e2e0048ba28697002465743398012359213bc0091a6d08be0048d3a844f002463a421f801218c20d9c00917c50626004862c830709dc0c18189044d060e6f681831be9034e069925c82470c24018410d9ffe198c8574021843e070c09180212bc62752010c009039e1054a6681b31352087c09193b10f8a0c340e180f705fe402c7db8ef901a2043409f887310de2194444959504b627540da85a5221e196c01081ee8367087c09187c5039e10540e180f7036627542d2910f014e237407184d10a1a45d419c8ba522d9087e10f822f032a06847c7422f9ffe06247d541b3838606ccaf1938a8367578c41e82210c7a0042091c009039e1054a6681c3045e048c51693a903661242091c1cf082a5334091822f801247ec4ad8490824710540e1812300120c4c16e8041145a4ea464585930a0217149298ab4843f42c47d68187200506ceaf189d5026654fc175802512ea1002077c009252e0a54337804f049619b451f8479069624cc42240a9802208bc004818d032a06cc0d78a3f12821b4ca668deb1efe0e2c14a866f0c06087c2458549009e509c12d80ef0152504c6b9422f801206340ca86631f0a08bc7c19297052a19bc301804f284e04149fc415382a612521d9c0090fb10eb68de896b120a2ff21c2cf850637479451891cc85630c6c15843818ede1dd4372431f8f620c7c8c8437586ae4744220864d070108d631e87b10f9e171c11a919086e718741ba4371811e0e24455432b8906192c195404d8e5a01320aac15515b50d668bc95c10f590d2e3ad8af6869318f431c8d2683cb00bc01381e4867700442f98603070d0cae308860d0a8a139208ad3e7022a0e72151c7b9254e2d5a149c2a305250c9e0b5863913ce25948c887870f124fb42fb425fa3a2097ca05429185221b2a153c3cb118244144944087810e3c5472d81a31fe50a86af4842d145e174a14fc1270c9225e2147c8fd115e3534a3d868c84d300ac01280b50785097648488c92a51093e1ff80e4847f0be43da87f70fa2049c29685c51166471c551894a847b19c4362423b8e1e0f94409422b8ce2444a01fc80910161e1c3c486f9007e0e1201dc03b0cc61984752421790c20c4a0f0c7c52be506fe17e83c9037d076e33488b30b8906fe296913b06b214b448d41ad82d62d7a0d5c29f182d051e0f08542824b284409281db1cad03d63ae91a481d30b8c3ad96a8818711b423588dc817306440c38e4e811b164404681a9032a3962046ce8303223fb2043ca530316151a033d1fd21f22652032c009108900ee751865f1d3d00b600480218c5a013c315400f8c8a4cea004c03b001e1f2c01083130e9a019c00480410f8a0ef4513884111ae06ac1e38169235203a44bc4009861a00b40048067001e0084189803b0f962104043808d073e235c007803b0f96004403280f52291021e42080110012019c007802106261d3401d8b3d0172235c59c92e5010d02e64208011001e20fc5a1803b00122cf4797897b1226228401083130e9a0e7c1df8ad905a21c9c43680c2801320fc0338021062600ec00787cb0be21884420801101720d9c5a19693077e0fdc1fa8ad903b20b443938009211e186c3bb40098012179205cc00f0e9a00ec3e583cf048a02348d4839f12ee447488181612551021e3da87cb0fea18dc2938bad01722f4a033c83f028e021c5aa80670daa00ec95b91a70e6a1b5c5a98021076606aca9895e90eae5c6a033c03b001e021c5aa802106261f2c0338adb05a21c9c1ec837880cf021c007881f1322126a010c087001e00840df806700590086010825107b612720aac2d915b9008601d806700821ed400788410022021c3e5881f035a0efc41f8931004205a431281d91e5e25e447e81550b8e088429a884c82ab1ed43e587e90daa13ba010c00f103e20fc4988745035a0efc2ac839f0e7600ec03380411082004497281552292188423e80210c6618ec90a822080435bd4010897912ee1b5c47e91030dea2c8459682fb04861d641c281610d8106b6007881f119e003c46b81690076019c02088410e8a055466b914882ab1ed400887cb0c6e03d42938cb880cf00ec00788410022021c3e583bd107e4e5c0a38a2711ae019c11d816922925bd4293887912f1051e00781bf010f1ef401d800f0f961cd404383b3035626440168841107e54c42679397023e0044189863f281a1d344bc80e915ba2d9427b833a81d31cd401d800f0f964b94923855706b6042c19340879082003c0088087103e18fc41f80e91262003c01d8c6102d2003c40f8d8f145503a6008800f0c7e021c39a803b028e010440c80e91686))) (q (ReplayFast.packedGroup 6 0x47d4247413b815e445c33a40af8f961c8c59c80af00224b94070c985108e16742a640af8eae1cfc659822124d62cf430c832a80b71ed402d8b370ffa1d84a65883d018e0044110863d0fbe1d54a6f896b086a4c5459e953d1671016e3b08861107a031c0088221254e171c27b863d251d011e06c83bf0786016c1e280af092e0f7c1e5831300c20b5c12283c111862f940b080470929016e1e182fb01b20efc18684910f6a0e7c26687fd00b60b7c12394cd086d016e1e18abf087a0c4caf183c70f9e016a06cc30d01b20c3435980e1019e125c24887b5278607d4507831303fa133a070c7b50e460384b90960281c30c3406cc35f099d033e1df86d701c20c4c06783c301b2120c36b939707b61d7c50d80410e4204a44ae8d4d079504a649789130d72543c0fa82cd0065036636b87cb0e8a10f4322882112f624bc48986b903ea036418980e19b2a0f2a06cc3db0ebe0f54019832f10cd033e00a83ca819719a44bb83a30e0248ac88340378caa03a201ac4f70e4a002c01a82cd062611745988b450e8e225c58d83bb006e032c4b6403788ba1c942458761089e53d446c81f113da00da065c9132baa1d92043c2530c21002e01a808716360c4c22e8b310f72002c24580cb17160a8c4b2859923e22e8401383dd22565accaf1816117020d2414140cb88ba032c189400b96ae021c58d845d006a537c4b2860f0015032e41e91991741021e0be8034808f14dc90f4037849a26dc4c68054806b2ba4000c00105a20c4a005d0e70f1e2e82000c0230ec2002401182010ec200041cf800b006e011c1fd803501c24ea41dc403584b60e7c0678b1b058e541401a8233010e0c5406540cf84b610741cf8a8d0dc5032e7e68f2b031639ba023c00b004608048434037801600041cf80230402096c393876107fe0ff483580650d221a4c0db8ba108ba270c4e383b903fe421484193a9096e0e9c067816f06f1002e1f783ed001500d61cf80348017008c1f18001073e0fac005803581ee282c58d83a708b9002e011876100ca196c1f58001006e3f84789813b01b219ec33b8fe71fd2115401a959d00162cc409383470bae3f54486867929063f1a01ac13b008e032c6fb803504ce3f1c33c8fd504360db206ccf13028256746fb82671f8e19e47ea8347166100dea9583eb00461d84032867b0cee00dc06c908d1e86062c73f84e10c9a162c5ba40d980461d8403286772122008c3b080650cb603640da888b1216000410087270bae2cc409387dd1e7a04a4246846d067211241bc4129836a222c45c83a7062631a41b781f711490006011820104b61d8409e83e70252019433d86770cfe0fac1f6865b20f241ec83480011fc603640a481b5111622e448585d70b0204cc79f8127069632c460881d506d504f63b08bc500ca41cc20e83ff030a017c010813d0c9a04c20c2cfff1d1a4f940c2926f1f550806a5a8573189904a61f383ef07da3f8c22f907f025225cc0c98e7a83af1d8400441d584821d1c168872722121ee44b6826b2d0222a448981d503ae1f4c152864f0ed2111c2288200858f0e9c1d084408047008c18982d1058e1f7c1bb8b3107722bfa163c02306260b1c41e8b8b2d6611741938b8080470b1c41e95e3168a2dd401396b30046462c4ce94090a9d008e5c58b1b08ba2cc45c091090f721f7401142c78ffa0f741f6883d106a0fbc1f38b8b06262d1422e82d1074a22d40208af908be0b0e3e285a4842b1954a77921e8423009c8c641b38ce257da074c0270b79038e01393de81730c14181868508120b3a03fd2d51a024b4a017caa701723e3455380b9033a3962013c83d0022009c03f80e916622b5c01787df0f92038c1d783cb165a2c24884896b11fa2b0436b930881d3009c0d985c71661038e0d9863d0f4a597c3f0882d105e43141cb938b1f0a06340d1902508ea3a9203fc7a5044d00be3f080052612009e0d987e1004e20b401791e50c7a53fa017c3dd105a009c3d281b30fbe53541cb93e704260fd4189863d155d009e41687a507ba118c01394d510260fdc0c4802f01d21052017c7a5073a535493d871d0e221f7c3f0959d042a12fa013c46307ba20ec0d987df0fc20e341fb83f3004e1d741fa82c70586306c03f80e31036083c017869d18f5038e8f282da80ff132c071849f0ba22a7c368821e804f1f848f283dd03661f7c41580270c7a116451d40278422084c03f8077005e009c63d80c50886181c278446387ba1e940d987e126424e2c31e81271ee211661e9831285b70e1c05482da845f1f843cc863d024e3e14417868723ca28547e0422787ba4fe20d9c1b30fbe1f843d283dd27f220ec1138ad717c22f745ef87b10e461b5c7408ba92cbe4e5c1cf8bb3134a201a113c7e116ea1f7c3f08b710fc22c9c0d9883b044e1f841174277a0ba2fd482f422f862624045b942278f621f843d2965f272e0e7c95f8b2700822dcc4b5835f2d3106ce3f087a508b20f749fc81b30aa6089c3da84b304ee20ec11742778fbe1f8413b846908b21f2436b87430e4e54749e190f111ea118a2a9c7e10f4a0f749fc81b30fbe09dc2348459272e118c41d8901045d0dd63d6956b26061aba0e3c375038d151e31b88be83631ec43eb81b08a870c14552451d8f860a3a042c1a5010914660bd8c4f01f2163a28bc0f70dc5145607b803c8a23) (q (ReplayFast.packedGroup 6 0x21c011803507962cc411a8b28806b008c1e58023010e00d41ef8b310b8e195446d89e4806b021c01180d9062622d402083cd0e462cc43d887cf0b8e4eec4239191165a57544b687550fbe087456b40238b02021c00280d905fa0f2409380bb0e4603841898043116a010401187b118ee0e7c02d81350caa20f495680110bf602bc7b64023810e02ec06c80e10626010c45a80410b02008c57483bb13aa1b0c09383c90c7a0eb45b386551ee24ab41f68b57006a3d22021c0d901c2021c05d804306262e0419386c28087036404382fd0792049c05d80e1062605ec02187230f62076c63b8041073e20f4057801080871c8c2c08005107a004402187b10b8e31dc09a8f6c81c302ec09387dd01b20f2417e8581010e00143fc83df107a0044070817b00861ec40ed85c7037e105c0208f6d15c20eec4ea4043802218f42c08b8102d6010c09a8f0881c30f7c41e80110c7a049c06c83c90b021954a4582148177049c06c83c90b02021c00280bb07be117441e80110c7a171c7b690c523ca3ecc32a84948177049c06c8581010e001418980bb107a004431e8655070a171c22e40bb848a0f2417e80ba810f021c41d83b6817710f424a864304ba25a44408473177e02ec1de853f0021021e06c87f9010e4c243ee883b17322dfc3d881be810f20ec597808706260f7c41e80110c7a160406c83c9024e20ec5cc87b103b6105c0208ae70776275432a8f70810f1b0c06c82450cb620ec5cc81070caa120c070808716aa2cbc0b0937d24562f92083c83b020e036209ac39f074627540204107879a2dfc37b8b2e81c32e64956847081b3041c5a18b4501b200441e180e116921f2c09a82210b3a193409d8b3d0c8a59e438996f516722cdc004897b17ee23ac4978794827703641158010826b041c5a180e116922d1418f83c2820f036414b40e18d86036606c806116921ff41b3810701c22cf432a813504421f8488793af04d2129c045830a826b01845a480e1167a19545a287fd06ce16042e3863d000a2c8411781272af23e12070c107168a01845a483c30e46038432d919112da04d411a8220826b244c49787610eb6310432b80c716821f3409a4107968a01845a487610cb60f0c2418479167a2cdc0c084f710c2088442485ce81c33a6c1e140d99686018441d8b4880c32d141e18061166e4df44b290e70c7e47aa030cb4501b201841bd83c3167a18dc0708b4317aa2d12070c0d911f604ec04940d987862ce43db93011ac22cf406c82210c76162429285c3263e14e48908107168615442798905082644dc21780e1166e1cc423e813b097e23a40b340e196720364110863b26020f0c3db8107120a477c5098729031a4f3a06ccb4501c22ce41e193011ac22cf43ff87b70cb6207c88b865122262d0410f87310276142456c872b01b2475415781ba81c34c04070413b80c22d12070cb3907861edc5a1863f117d01861e1865b0f96018459c813b25ca2d0c39180e080c304f4886804112f223f4030413d8f960f0c3d8813d1686151cb7a8a6f167904f640f813d167a0bfc55c413dacfe187495691130c6607ac22b413b8f960f0c59c8d61167a59fc189873f06ce04ec4bc81eb2d0d04ee3ff88fd1132495c11086d50ca2141429540d98cb62ce497287cb078625644234061a54a1b54af0405b81b201843d8919106fa2cd45a4850d12ca44d402d80470ec2036c18989090e8244e403240db98d6010206cc0d900c21ec402d8163008e010459084ef1646575406d83df06261d1c122813b002244e40a18b2882773f2495340db907a578c0088281044103660238041073e036441e95e30022088400289d5024e171c7b683c907a6085c59b40d98eb61ff4030805b008e01043e2839f0ec20f7c189883d00223a0405782210a6a031c26087e10cae258c26383eb0a9610ec3008da2815f160409385c70c7a00144ea81dc80c30f0c1e584cd0792011c020839f00c210b40578313069a0b44263883d04be00441e3800513aa049c2e38f4507da3db2057c3cb07be20f46208011078e00144ea938c80c313343ad87fd00b6011c020839f03e2236439c89ed084612144c6810e80b7016c1e183c100c20f2a02dc05b008e0104057822102c61d84227896b11fa03641cf8b2502d221ec002883d13aa087c2fd8c8c81b301848ce95d509dd02be02d8163008e01043e28761089e25b44978913015e03640e08855107a31045af8011064e0c4a06cc54b164a05a43e8887b0eb6578c32b8135046212e2057c1630ec2113c4b290e700b60e94023804100c202bc18284ff15ae55cc43d86572b5a10ec51040af80b6058c3b0844f12ca439c4b6891312d6011c03080af13d621ea057c8df0f621fcc02087c50ec228dc291883d2c0a126462080c71659016e0b1804700821f141cf808b166e2ce4975896d12d6259448988df11fa439c05782210b3a016c51b8217081a193c56c40af868a33eca42405b96921f2c3a291a911fa26844cf87b10b3a495c42391b517b21fac24781490b9a13cc06d915d038e10fa023c30d0f6a124406c804707460d9c5a0805b092e02bc59b813b16724bac4b588df11fa1ce465f854d0b3a578209dc7cb0276153488b8bf7167a151c008413b8e8a4b7459e913903960042057c30d0922011c1d180d91682016c24b87cb0f6a02bc09d8b3d0a8e) (ReplayFast.packedGroup 6 0x1b42bd956910024a947b082590f5a16ec03e830715e61afc2f6406d900214d41b292a50f862f443f182590f5a0c1c3ab85ec80134a941b287c3085601b400485c1056e2e6436a83b70bc62cba004c53525f215ec00487fd0fc20d62036c06d256a14d41b292a5046e10ac3e186f10d463614212832905960192036c06d06ca443495a85350fc60cf41b9802d088901b695a80aa80b730fc8f294d480af0f1c09383ca8037210c3bf801b0d320b941f683ff00b6015c41d816480af0bb4036802d0ffe006c038959100b61a641fa82e506260bb417883ed07fe087c301873100ae071441d83fb012e136c0da409781b22a74280810c80e3006c17682e505e60fb41ff806d01de00b410f85f30ffe1cc404b80c480db016c00d869905ca0fb41ff8a5d10760b7202dc01b05ca0fb41ff85e500b6167c32883b50dc6017c143405b87da006c34c83f505da0b9417882f307fe008402c827500be0e0426c83fb0ede14bc020823300ba0ac407f8151013e00b410f803108ce050a00dc3f5003500ee1cf8b79170a4b045ad401b87f6006c1f6803b1076132417682e507fe493c421848f05ba2974887802c803700ec3cb875105e20bcc1f683ff0036016c289806d08760fec46a813901f2139426c814a80db0ffc1f682f305e20b9401d84c90f2e006c2dd87a500da0e543bf89e880db00ec26483ff07da0bcc17887970036116c2db405b807613241ff83ed05e60bc417287970036143c21c805b13d216ec32887a52bb9006e62d80ff0ea201c400d86510b5e493c46a82891a9201b2038c75101fe006c92788d509da24b420384d300db5414038403b81fa0ffc011883b02a6055c07381b90076210c00b403b85da0fb4a82823300820b9417983ff06c60a549d483fb0efe060403681910075039e176815701ce013cb3441b980460fb40a980fd05da5414119883b05ca0bc4b1181b585ba06020abc3ed004654141cb83090732095c07e82ed1161054e01183ed02a603e427d415387da03f401184fd10860044172956907fe2354927883b10020bb408d815702a600b402781b503a2015c16e833a836b0a540b2c2dd070d03f617682f107da0fec3bd877502ca008c40095052316282c180838101f203f4199416582ca1dd43bd83fb05da0bc41f688012a0a462c2ff8a0b070203e407e930482cb0b94189877b0ede20ec1fd82ed05e20b3406c81b522da06f44c084cd0a021e94366856102ca253c5cb41b585e604642148512831b163c1f1405d80ba035e44a831701ad062e06c84bd099e005424e418586020cca0c0c20d06620102024c185029a06e406f83ef030201248648ea9033a3f0a0c2c3ef0302061434c922911c218e4af1863d16d906160c0818511c245ec0534185804600444098bf911c1060615683b50476008a04cc249013105be15988aa81c30624070817a82db009c66e416981be4d2c0b3c0250189058e8c1894282870984208413d8e221c2c102413b9d1e077c18b8e8720a60a74836413594160fa49d841118e3a28a2087c3a50649041e3e587f50a4a4f14a428341129503861c885d881b71cdcad140cf812a479a043c08715bd02ee5748ae128a22b7a058ca0d15ad016e2878d4680ab26f44f1402380460882024c0491caa068474b40498352067c7da4045808a3e5c733819f204d01162d682ee80872e841c580d90f62010c576850d04864afc4b29135166a0bfc1bf404387161ec4391805b01b1008e02a8843002201140118ba10b8e010c176873307161ec42c0887501b21fe459a887b05fe049c0df81db170a01043ff83bb259202c41f583e322a212242438048816327547b688910ea2100438c80b080ab008c022838b17421ec402180d9173a1c8c02a805b98d60c4c59a887b03760bf4886805b18ed01560228023173a2e841c5804301b2010425e811112d61ce459a851d10f50126018811705150116067804301b202ec18983cf0faa1d348d48977004613343348041077601544bc88fd12f6244c45482450b0227541f18671108624c4391908705a60b5402282ab0092485c59895d517b2036400a84330f622b045548960808b02ec189802300aa010c06c83cf0faa1d348d48977099a19a402080cf07c6210c498897b0ce2421c16a82d30e4625e447e92511226011414e93871662265c3d895d5158225845548bd8819f036405d8313079e1f543a691a912ee008c2668669008225ec4898043059a0bb449887232baa09c202ac04300aa0bb4008863b0faa036405d8313079e1d348d4897d10a225dc42780230b02133433480410776033c2fd81c117824bac4d38c810935033e021805501b202ec18983cf0faa1d348d4897700461334334804107760bb4065d3b911b207c4a7a86ed08460934174810e80ab004431d87d501b202ec18983cf0e9a46a44bd89130086008c06583bb099a24c44c28723038207c4067811700a9033e4db816c8197036402084dd056e011c24e40bb8046133402180d90b62191c06580da815f033c22e40878a922b9c0aa874525ba44e45704043810e010c01180d9126228ac26687450af9021e4218086808703640118aed07162e843d88042810f021c574802301b2140406c80870022008c5d0863b054e2cc2043c011004603642668a2b0a021ec495f89650b0e010e20b8b34806b1e149c840238d86)))) (q (q (ReplayFast.packedGroup 6 0x12043c761010d0026070800882cb19f400440cb81960022055c0ab001101ee03d800882bb05740044081810200220adc6a90011055e23b8008818f1d84063401f803e00220a9d1ff0011006e00d800882a31a7c004414f88fe00220a5c60b0011050e50280088273182400440ed81da0022099d13f001104be40b80088247257c00441219b96002208dc52b0011045e0ad800882272824004410d8ec21a8a084c7612a4903fe43e800881fb5a9400440fb910a002207cd449001103d64f9800881df59fc00440e9acd20022071c761286903768a8800881ab176400440cf8ec21bc2056c779001102a63b98008813f1d4c004408d8e66002203cc72f0011019e3b0852080cb1424004405f9076002202dc843001100de3d887b9163500be41d8004804f0194002c027000a0c4a013c0e30caa038c9cb80272cbe0c241ee94e9284e106c05683fb005d009e071883d272e1d741ee800907ea0fdc60e83f30762037405680330082556401384d5006e00b4067942714ba02a407c8318806f19540714027804e0f74b5983dd076220f41fb802d050e4eb402d4019860e048a002c00507ea0f741ff883d0532009c400801906122eac1cb805f01fe287c1da86e2803300141fa83fb00320ffc1ee8299004e023403c8c07275244ac01b8066811b00141fa83dd07f6006404f80370119027ea82912b072e0e641d582330f3e1c448f486aa811b0f7400283f505320fec00c83ff004e017c033ccdd005f518c1ca879f02f20274a828801106217b46d18041052a08cc28b82b080330f74013821123160cd428c40058012006401783f707fa0f7400282d1107a009c400936301d2019c8c5839701aa1e7c56b8bf307a60602033c3dd07ee54141fe809f0b1e07cc02082b10942013c14a402f87ee0f74113912b01ca0c2441880672bfe22aa00cc3dd004e337414c8009000a002c00c82d1107a2004017840112561e7c0a7402f804e0e7c1d883af01ba10b40208bff005e5acc570402f886a195c56f40198032009c66e85f301de1b8a00cc009000a0b4441e8299004e337426a800b003244ac0e6801109ee05542a48655076a0a1a00cc0271002195432b9427020a02d411387af00222b8456f842d086a4642002c83d001200bc07488350032147c20186550cae509c0028105044e03f200cc835107a0a641fb83fd0032037c9d44019a6c60a64a82820b080a06ac0468019013e282c020409f9a12027c4714019861a0c5c6848018811b41ac79e81a31cf100be14c80fb005e0f7407a808c805f20d407d829901ea00bcaf191e481fb004401396b3005a135484740fb87ee0f742b640f5abc603c6098813300ea059a073c7a50521035689584da819b0f44101401989be0062042c1a70109032629d8542815b0f8407a40ab875e01ea04bc4730e9a209c4bb91c70bea1e443c680c880fb1eac06a406d8abe0e2a01fc1210ae900a6321866a801300245ce803f00da0edc5cc941907ba20f401495e3002210d45b9403f80da00a42f883b7110e20f45a1801102d600fc31c80f080db02ac41e80ab0ffa0edc03683a3005205ac1bb839f0be201f45b2801102e605ec01184b10fc234d459781e509fe0c1437b83130eba0f7c4e081891f6901b604b80ab168601f45b2839f07ba54145cc87fd00520edc04f8173074e2b9c0369437165e0c4c0b083d3015a08fc5c896af16e502b659783d30d6607f41098276815700245ce4097801254045ce40918c8a249482c400981222cbc0148645076e501c8d6800916a900a604b80290045025e5bf80ab06ee14a404b83b717321ec45978d5b173902ae01b8b7e812f0edc0fd809700ca0244a9e8b7e813f009c1904097812e027c41e8352813f024400483b7012e33cc394883d1aa20ddc0148b2f17320d741eb8a5a812f44e4048402996fe2cbc014822b00c900a6889822b0ca6024495687e12692120c887875b00521b249378973188e13b2014d515012208ac5cc910f02c21d6c24183b70022194c01487b10fc24d243ff85c10aca130413480cd09ca025439084ed231e13cc4b2896f226a214433283830a5102465b2807d80fa196c0328b9927362d0c59783b700fa196c972854907ba578c2f2816d17ea430c319803707a602446198d25272e4b3c6384091876e01f432d92e50a920f74af185e502da2fd486183d30c6600dc5fe812712063e0c402805b187501f6048807d173a2cbc5068b9881232dcca91822b16fe01f45cc80910c8a2e72048c527076e4ce45ce407d907a548a036c3b1025d00268fa847900da0d9495282370012024c3ab80aa801300240488365254a08dc04f807d0de21d5c04b409f86ca079c8fa92a5046e10ac39b88f7083226ac056966281234a941b2823701221bc43ab91f508f201b404f80ab8156044a04fd2a506ca08dc04886f10eae002404bd1cf00450246036800908564a941b2873700fa11ac37496630126046c8af80fb050a09e41cd802280db4434027806c80e30d940f4842b0e6e1f0c26282c904fa0c1429d94cf021101b61b281e9254a10ac39b806d088a15dc3d3853b089a119c261809122c62f42036c36503d24a9411b81170232119c14d4009801201b488686ad012501b6004853506ca4a9411b842b0f8601b42bd80710f4a1f8c378807d1532457c12583b1073501c621585350f86) (q (ReplayFast.packedGroup 6 0x163c017839b00120ecc6a58059015a059202cc39b0e3a00242c6801901ee02240a880750b4600b49ae402b803200ac1fb83ef0ad901261d78134805700640a68049000e011c3e2802b0f4614d4a68402b811200640038049029a09ec9b191ed0ad2011c02c83ff026204b401581012abe083c03082c1028e0c4a030c3e907ca2a5a02cc0590f8a03dc56882c309d24d6c2bd812d0b56062401280b880b31f142a04007811220043d3804700b2001c0598048800f073c1e280590ffa1e9c400808900e2360c66c874100c2008c24a816b000e2e045be80650f62490453e40718ffa0224053405980b2004200cc089013a006402380a326c601c43d087a70ffa02cc02c8cd91ade360c0d28ad11ad2140c06f832281671f1494d868f023215ec064857880e3028c00c8047013a0224059807125361a3c08c815922da47cc13f80c989520622038c0b30146027400c804701120fbc1fe801d01be2b0ca66954d22da1e948f98071031102ce1fb80a3813a006402380c90112070c05983ed01d60f9c1a194cd0146070c071873f184a304c26b80d681d70d0c00c87a10f4e004402c84d10b7e008a071c343299a060c162826505b1035e25f840b0e3d02ce0c480628033006400480b2817b0f9c1cd40b380c60224016401980320fbc04e81c3003a037c561954d0ec6307c9ce81148033200404480b323f600641f680bd06865334455802d00c502f605991fb07de0066010801d00324ea2059c3e707ee070a04ec08900920ed4031408983a2120c30a853d004501d638b871d00e90216271839d00ff1c5c38e825100eb0b8c273406f8222021471e81931e31007605e81248033008c03a813101be310c07593e7032e0fdc1cb83990f3e1e943d583090e221c5c38e825706d200c4275840904fe4b8c10f401382e62732004c801003a18cc0c8802f00fe00641f688ab299a01bc044805b013a004c0048464813b006400e8633032200bc03f83ed115601bc125812301132004a6683b30ce211948f2822b002501be4008019003a18cc0c883ed1156533403f802f0496215c1a1839b297e042c61f879f0612138c2d2809d076619c446e812b095a0224037409d8322053a00cc01900ff064400e8633049d006603f8355005e0644200801b076619c416e912b27f20074319889b003202740c8835502fa0bac96c8085080220047b7956923ca52340c084e30622237203fc3552256064400e863302fa092c4008cd307f601fc1fe92d9115604440c5405d94ce34049a5401d824202cc0b7812107da064445581a302420fb40c8824b035202cc090811301ae00741f7819102fa092c02e9139278d017611591e5032205f4020864b00b900761c7801c81af0484059838f003a0d540c8917d041602cc6bb801302420fb4189817d0082038c07280d71051038e0c8817d02420fb40898355016635dc33681788167068c09083ed0322044c0be824b073652fc00c813b034e06ac07180b319a60652071c3090f561e943cf817d10021cfc4ca847b08420dd435f846101c6016a0d5c191035301dc0f690ec834f0644455413b900204ea0d1c12107da06440898801011204eea6688aa8113064409d83ed01120fac0cac19104960e6c1aa817d100219c43d2879f02f2216c28a41798082068c33c82b081133094044413b87da0dc2090c11322564fe4090866d0276025433f86e30c9a479209dc3090c9605e2090d3f906121eac0c895052256044c090823d02f10486017835505ba064485893f9061244ac0be8041012a093c0ca89cd04aa428a089c02f02260d541894113853205f4020824b100206441d9808d0246035400d81130242053c0c48d772512573c33c8cd30275058e1e58b27165200dc0b1880882df0e2440094cd02dd068e020813b06250656969817307d627320c8c3bb0762011a0c5c0a1069d05ce4c58934822302140ca81a91c65037673e81a11c9d014e1f3841480a30fdc7cc404781b2010417d805301ba04443dc83a300a2011c00888bd04722e82028cb8100a22e12023c04700b5044626680dd808e017a029c04700be03640208047019a014c2f7831280a7008c029804700820364066822b002222f400d8ba10f721ffc06c82fb05fe2cd433484170fa20d7c459895715da0d443f580dd03ea1b5408884d50285014e023804101b20334011822b002222f45d083a30f7221ec9568b5b254e014c4b540cd80be1332028c3d100a1014e02080790f860a3c59a4047808e014c41e80d900820bec0c582ff099a1ee43918bff25fa2594b1884b72db5014e0b680478046014c29e804101b203340b9838b0ca61f849a4845d06261ed402383cd0e8e5bbc46288c3125e23f461483bf05ae0f2a0b9c023222e02ba066c04101b2014c06683a30e461ee401182fb221e058417f92fc819b010406c88b506263b8401140538022010406c802300a603341d188bd17fe22d44b2831323e244d442c86b71709033606c817b0022010424a843d0c7205cc066838a82e7036401187e1269211741898047079a4f4a029c0d90082014c1d1804708b9014e319801101b2008c32b81732c620e2c5c2914300a62ffa0b9c2fb117a12542d4416d8456008a0b3c31305a210b203dc07b00364e5c07d811d05ea12040f48a3c81c30d7c02d880c80cb019428383b2804f1d8401340058ec2) (ReplayFast.packedGroup 6 0x1040138bff12ca439c2c18b30804b18fc2f0804a8043011c002838b08ba02bc2168025062600ac1898041008e00141c5897924a20f640178021078d0096020845d008e00141d9838b015e09441ed802507ea0f2ca6382f906be07d4556897924a20f5c5d7402ba3ba0f2a013c047000a009c01f831d006200ac1d9403f8012011a013c03f004e011a01fc047000a0104015822b00120e9c570831d15d2537c4b290e705cd00c602083a7008e001400483b315d22b7c04380b115b900ae023800500120c74057803100560f1a018c047000a0c741cf842d004a0c4c017c3d904bd00ae0238009073e001418e80af004a059c22e87cb065e010401583c523560a7c1e5402b8ce20e7c020804707560584015800d087900ae3da87cb0fea1904550852d1a5217f4b78806b077a2554237870312f213cc959894d07820c3ca424025808e0f6c99091fb0eb254143cf87ab020a05842f683bd001a0d5c21e8aa1078d008646383ca803b0cbc5c2843d17021c14570401382da05ea006c83d00b606cc89c864b03ae48f488887ab003a003447183fd07ee13648b68689008d003600e864b2272016c0eb923d03660034115801311ba16cc0bf92d8802709cc8f28012803b192c89c805b03ae06cc88887a3001a1ffc1f7801d065a564446e827308c9007602d83ef07d6075c006822b036644e4325818d008e05d418d846504e603140bf88dc801b192c115831b0ebe44e4006805b0366120c0eb923d22221e743d585450542007404a8e110062286c1ed932107ea0fdca648033027a451c35780c3019d0076325822d0d261192001c17b00050066ab38783031e064c6e8401380de004a00bc00700b6000c1f780190006005c01081a10336001c00e868b1edd007602383f7005d006600183ff000e005c010819f047620f400c912b004a037400e805d04a20c4c1688aed0c8a2b82012c019000e000c0db83f71471008600183ef000e20f40128017000619c4864819d00423aa2012c019004a00ac0cc40258006006400e80df004a170400b8007073e28e4023839f01b2008c0b5822b273a10f41d283fd258a2b82012c003000e1a4401283ef10d10096001802507d2001c001869101ee00941f2868300c20102012c00700061a4400b883d218a0674752802180420bfa00bc0190006009400e8017081e001c41e867105fe1b6200bc03f004a02240038019107a000c348801707fa078c9ce86c70b6e10ec2f38115044a011a01fc019004a0074003883d000606dc0d78fb700a228e417f402580060064012804707ee15b2012c003002e03dc02487c5007e001c00c883d07fe1a44a17934b004a0404a6785e70fc600bc1f88191066e57ec8a382c1052606ec7d98fa31f3e3e9c7d78e511be2052410c844b017d00fe00c80030042011c015802f87fa2a5a015c3f7000500860b4825100b900661f78002802f1ff43d387a11002000c003802307fa1a4400b85b5085e00641ab802105fe35f2010c80101b21ffc3fe81a10e8205ac6d78d9b10c62e043f3943a8033001c0018017100203643ff87fd1b66360c1e88740802f2004011804707fa1a441f28a970a15000e003800310021ea40e7804707ce0fac8b6802301ee03042854003800e006400180170089006600b8007068603049b64017802e03dc00c8006802f005c01080070182011c11587c500064d6c41e805b008613340e084b72cf22762010c021002e00ac26884e280571344042807f0179008600b80070182237200bc007002e00663388062802f005c003936d11b9005e00b804709a201fc00c802107b603c2010c007057a018a00cd41d0385005e003801700321a5401183010042070c26b8711262d0086011939701e1006600b87c50b4a018a00bc671000f005c02387c5000e006401094cf005e00ac07b808900220364011803f26b6146c022804f09a216d45178053014e3f0c2d081ac80a7017c252812c809f132ca668023008e1f14a6780f7009e01a409984d122ea0ecc41b92d303f1013e25584d719ba019201fc0230022011c3e28189076a00b429a857b1a6a1cfc28884a3095213fc06b838710660ad403e4021805e005c02387c50056006407b80890f4a1e8c010803f008a1444011802d146e075c1f1819101fd00fe00c8021005e005c015800701ee02243d187a5008e1f140088023146e0f8c15d82bf007e146c26583b3025d00fe0c483b5140e00b2010c7a30f4a00bc00b80470f8a00ac04480210022008c51b82ff032200b40f7402f802e011c3e28019000e169200bc02b002e014c017801901e230fc1288a8e805f00bc01f85350056006407b808904a20f6c1ce8415010a1e7c2d1857b23e61d7c0c484b500e500be00b8191011200b400b802f0056004416e8053002e00bc01583e7076602dc0548080807f005c017802b01120ed405390271f86061c1f390c8802f00bc1bb802b0032001c07b808900420f141f68017007e0ed402280a7299a425c8138eff1f8642ec4558e1f027e03cc1328ad7085a2b745708aed07521f5c2cb4017805600640448c3f26da0e6c00b824b005900fe015802107d600ac01083ed23f600bc00c800701ee02242c7803f0736016400483b30e2201dc0ad802d008900fe2c68019000e03dc044879f06121694213803f0312144420f8099009d01668fd801901ee))) (q (ReplayFast.packedGroup 6 0x245744015800a004400580230f620024404896521ce178456b40138016008c00280090175002e002800b0026036400182e080270024000800d001600540208013096e0012009c0050c8a2004000967921f6058400b8013062603b4128801980f2259a009c0050c8a0f648a28012802b002c2f8865b005a0014322880106ee207c00087c501164e5c25b831305ba59e40488a1d02c2055400b872b0b4e296c07a8b5680170004005800d80b60042005c0050c7e207c0058b29001a011c06c85b1096e2cc44128977109e27f49be8a2b09361a6c889400d801a002456b400d800a1cac006804122122594873911700490036002863f023e296c598400b800a18fc000940712f625dc881884f00160364004800d0082022c9cb80ab0626005429894d900321ab400e8ae902ae2e4a00ec5310362001200ccb4b26fa2d9a00ac041272e0c4c00080ab0f8a20041eb863f0036076406a80010ab604e43f186d51b2a2e4c4568b62801b001431f940712ee213c4bc88fd0fae00043dc9109254e05540708ae880170014000801b103e0ddc00a9441008e2ba45c081910016126c97580cb0381002e29e819100020ddc0238005003603bc18989df02c2320488f40058002017c0028ba10f62002c5cb8003001a00245768d3912de006400080fc803300445d08b8516f221d456884308017000402d800b003201b44b291f112da011c00080790d6600145c2801b003a0c4c07c825107b611bc0a9893b073a058405385f8803b0014016892f15da2e843e68b850002006c3a5804d16b6046c94080f48033000403c800b15da1cac5d087cd0d2e1acc3d88005170a1f14006805b272e0044189918f0e9609044b6896b0e12237c47e8b5b09f2024c5b5400d80162bb40028b850002036402d828c8017000400d81910012011c065887a800b001400680110002006c4eb89d317421ec400c861d16b64df44b5896f11fa214400e802316f2171c91b8ac90c7a1b5411486650cce13cc27a813900160d6c31e830d06020ebc4ea858f0fe20e6c61c81270c063e1200ec01d008e009caea80211455009e5d0801d008e2cd43e88005003218745ad937d12d623f43d887eb06b6008451581911a61008600e80d9166a0bf45d087b12d62043a00ec001003d0066002800d1742000400d8b6b043e4b9408d86d50032007c43d40199742008c43a8009108e1cac576400b80560102002d1130002006c0118b7900122e8443a8aed0f621cac00180110c7a171c4238d390daa25bc42886670cca06bc27981430272001403c814a800b4aac15c400380b600060058001000a008c3f0883d0ffa00743e2875b0cae0fe40038003016a139470895f3095e1a82005c001000a008c3f080d9107a1ff4010801d0f8a002c26082f7060a13fc3ad8c410cae33749d683f9018e152c003853307d60fb417a800302ee4aac70884e51516020c04d84ed14960cc403384a50d4e043454682090f8223440e481410032088c09b845301a5002e000883d043e00040028023107a00740f0817b0cae001a000c3b30002008c00e93970626009c25d920512ee213c010800b16c22dd2005c027003a00040119397062612ec9028977109e00840058b611661002e00080230012009c00e93970626049c014800b05a228340438adc80530004011801d272e19c416e83af13aa3d1c01183af13aa0fb47b74027803a0004011939705ba0ebc4ea8b79166a049c1d986711ede0004011801d272e0c4c1d9800915da0b440108ba10f62196c59a8b79024e275c4e983af13aa1c8c1f783eb07da3c4c0c28f3d1ae2074c33c83611e660cfc0138029001a2e12013c14504820b443f385c90c9e496449f80d1113e09b2009ca1d02a9000600e83b30456004c06c8009272e0ebc16e831322fa00045d08b3515da2404b578b9680030c4c060822b004212dc902897b12f22284454891311fa193400b816100020e4c5704001802e0c4c3a3865b00421c8c00e803905a2193c000876905521b843d884f300aa237449383ef0a31004e1d983770026193400b40218042009c41e84cc804f008401180d9004e0e2c22e802f062600c441a800707960584b2080c7077d00c60108023004e578c1c5402f804231040114027903e0eca010c005071600240108167065e0ecc22e800d0f9610f401384f30c8a01aa013c01d000a0e2c00483af076600348be843d015e1d5c22e87cb0042059c19787450602071c1e396f10c8214b44bd8979122624143b386d500ae507c5f4859480434e5c00ec0470012009c020802117fe2594873801d062600bc8ee8ad7005e00741898041004e00845ff896521ce486c000402f803a0c4c3a38041004e00845ff896d12260cbc023800515da0b443b484f3114209bc050864f12ca47c40eb83b3021200c4006802f170a2de494580db16b500c6319800d02be078a015c6f5166900760238005005600841d981d7004e0cbc0208bff12da25ac47e804707b600145d0803115da1ee4006875f003a31ec0948b97040e07cc59a87d105f20d7c6a686f5014a21c436a85c116d6042ca05836523e600ec9904031808e0014020800d03c61d7c0948b970926502a015c7450082009c0108bff12da0cbc02380050056040c1d98031000a0ecc00683db0ebe04a44314031801a00140f1802fa8162adc0e3402b8042) (q (ReplayFast.packedGroup 4 0xc004c3d70795000e000800500160e2c21e8645000e2004004842d001a058400b80030cb200b4a06897b001e03541de809706260064076400f800e094418982570002005c0028009085a03f41df804d077a03a407a88e92bf616bc01e400d800a002c1c5843d001200040018011005a0034544811708560f02006c005087a0ef4239800b07161f2c007400b8002017a004c00100be001400484cc800f00040668005801a000c002881f0016196400391e50006003400580230012000400d800502e2207c32c802d212e004400984bb000e005470f826504c642ec2f49043075e0fcc37f95590ac6058a00ac8e9011e57ec232400d8002003400a839f0016008c002881f0002196c00d801d00420234125814b01c9008600e800b035e000400a839f0046001440f807b0016001425d863f008200dc1d3888f264d0076000801b002a0e7c005802310020074189809f04a20f6c01993212a0a100481d8bab2aca120c0ae80e6803b000400a801d000a0e7c0058023103e41644bc8977120a23f401083a700f60102010c84f000a18fc0058adf15d22b5c01a87b126fa041c0aa401d80160024011401580160014011881f0002005402083af00f5005600580050006004431f8015004600048a2831304a201e43e340158002016c0058023002a) (ReplayFast.packedGroup 2 0x14005838b0012001400180070002003400f83c6801b0014005838b0002016c008863f08ba50344bc8905001a0f045fe83ca801b000400d800508ba000c02d80110b8e1604005838b0c7e50344be8851000e14dc33284f3001a010407d811c801b171c002800b071617ac1e54003800a1174002800b0716)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42086 : (runProg 6 (evenMask 217) (s42086,get4 s42086 0) p42086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h91 h96 h103 h114 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s42086 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 (R u117 Z3149 117) 121),(R Z7449 u46 46),(R u1 Z7 1)⟩,⟨Z941,(R Z4194 u91 91),Z941,Z941⟩,⟨(R u96 Z1653 96),Z5199,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2323,(R Z6789 u46 46),Z2323,Z2323⟩⟩,⟨⟨(R u68 Z174 68),Z3462,Z7650,(R u68 Z174 68)⟩,⟨Z1117,Z4556,Z1117,Z1117⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5401,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2491,(R Z6978 u46 46),Z2491,Z2491⟩⟩,⟨⟨(R u65 Z427 65),Z3716,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R (R Z4780 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2052 u39 39),Z5704,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2729 53),Z7173,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z651 u79 79),(R Z3915 u91 91),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1470,(R (R (R Z4880 u14 14) u78 78) u124 124),Z1470,Z1470⟩,⟨Z2189,Z6273,Z2189,Z2189⟩,⟨Z2908,Z7280,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3232 u64 64),Z7477,(R u65 Z25 65)⟩,⟨(R u4 Z984 4),Z4278,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u114 Z1744 114),(R Z5255 u124 124),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2382,Z6884,Z2382,Z2382⟩⟩,⟨⟨Z228,Z3531,(R Z7701 u46 46),Z228⟩,⟨Z1140,(R Z4609 u124 124),Z1140,Z1140⟩,⟨Z1954,(R Z5473 u91 91),Z1954,Z1954⟩,⟨(R u114 Z2600 114),(R Z7023 u46 46),(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R Z492 u78 78),Z3759,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1312,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1312,Z1312⟩,⟨Z2082,(R Z5787 u124 124),Z2082,Z2082⟩,⟨Z2753,(R Z7198 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z3995 u14 14) u78 78),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1505,(R (R (R Z4902 u14 14) u78 78) u124 124),Z1505,Z1505⟩,⟨Z2223,Z6513,Z2223,Z2223⟩,⟨(R u121 Z2935 121),Z7333,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u128 (R u96 Z3306 96) 128),(R Z7557 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4338 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z1808 103),Z5294,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2413,Z6911,Z2413,Z2413⟩⟩,⟨⟨(R u103 Z317 103),Z3591,Z7784,(R u103 Z317 103)⟩,⟨Z1176,Z4694,Z1176,Z1176⟩,⟨Z1974,Z5555,Z1974,Z1974⟩,⟨Z2646,Z7065,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z560 4),Z3828,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1344,(R (R Z4821 u14 14) u78 78),Z1344,Z1344⟩,⟨(R u121 Z2125 121),(R Z5815 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2806,Z7229,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4036 u14 14) u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1544,(R Z5101 u91 91),Z1544,Z1544⟩,⟨Z2242,(R Z6657 u46 46),Z2242,Z2242⟩,⟨(R u121 Z2979 121),Z7389,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3373,Z7620,(R u4 Z158 4)⟩,⟨Z1087,(R Z4410 u124 124),Z1087,Z1087⟩,⟨(R u68 Z1854 68),Z5375,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2463,Z6938,Z2463,Z2463⟩⟩,⟨⟨(R u68 Z366 68),Z3642,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1212,(R (R Z4760 u14 14) u78 78),Z1212,Z1212⟩,⟨(R u103 Z2021 103),Z5583,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2684,Z7108,Z2684,Z2684⟩⟩,⟨⟨Z599,Z3866,Z599,Z599⟩,⟨Z1403,(R (R Z4861 u14 14) u78 78),Z1403,Z1403⟩,⟨Z2169,Z5864,Z2169,Z2169⟩,⟨Z2859,Z7252,Z2859,Z2859⟩⟩,⟨⟨Z892,Z4134,Z892,Z892⟩,⟨Z1594,(R Z5162 u124 124),Z1594,Z1594⟩,⟨Z2273,Z6748,Z2273,Z2273⟩,⟨(R u121 Z3037 121),Z7423,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3181 u46 46) u64 64),(R Z7457 u46 46),(R u1 Z11 1)⟩,⟨Z956,Z4218,Z956,Z956⟩,⟨(R u65 Z1689 65),(R Z5210 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2334,Z6809,Z2334,Z2334⟩⟩,⟨⟨(R u1 Z186 1),Z3470,Z7657,(R u1 Z186 1)⟩,⟨Z1121,Z4572,Z1121,Z1121⟩,⟨(R u117 Z1917 117),(R Z5416 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2495,Z6989,Z2495,Z2495⟩⟩,⟨⟨Z436,Z3726,Z436,Z436⟩,⟨(R u121 Z1280 121),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u103 Z2059 103),Z5759,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2736 53),Z7179,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z3980 u14 14) u78 78),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1476,(R (R Z4885 u14 14) u78 78),Z1476,Z1476⟩,⟨Z2196,Z6329,Z2196,Z2196⟩,⟨(R u57 Z2918 57),(R Z7287 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3237,Z7486,(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z4288,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u114 Z1752 114),Z5272,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R Z2396 u78 78),Z6889,(R Z2396 u78 78),(R Z2396 u78 78)⟩⟩,⟨⟨(R Z254 u14 14),Z3540,(R Z7723 u46 46),(R Z254 u14 14)⟩,⟨Z1154,Z4616,Z1154,Z1154⟩,⟨Z1961,(R Z5484 u91 91),Z1961,Z1961⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7031 u46 46),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨Z517,Z3784,Z517,Z517⟩,⟨Z1322,(R (R (R Z4805 u14 14) u78 78) u91 91),Z1322,Z1322⟩,⟨(R u57 Z2091 57),Z5794,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u53 Z2761 53),Z7205,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4010 u14 14) u78 78),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5064,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2228,(R Z6553 u46 46),Z2228,Z2228⟩,⟨(R u121 Z2941 121),Z7347,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3319,(R Z7574 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4354 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1825 4),(R Z5307 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2428,Z6915,Z2428,Z2428⟩⟩,⟨⟨(R u4 Z335 4),Z3596,(R Z7791 u46 46),(R u4 Z335 4)⟩,⟨Z1180,Z4719,Z1180,Z1180⟩,⟨(R u103 Z2005 103),Z5562,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2658,Z7072,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z566 4),Z3833,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1351,(R (R Z4825 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2136,Z5822,Z2136,Z2136⟩,⟨(R u53 Z2817 53),Z7235,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u15 Z1565 15),Z5134,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2250,(R Z6676 u46 46),Z2250,Z2250⟩,⟨Z2999,Z7400,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3380,Z7633,(R u68 Z162 68)⟩,⟨Z1095,Z4418,Z1095,Z1095⟩,⟨(R u68 Z1862 68),Z5381,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6943,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z3649,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1221,(R (R (R Z4765 u14 14) u78 78) u124 124),Z1221,Z1221⟩,⟨(R u103 Z2025 103),Z5667,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u114 Z2695 114),Z7119,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u15 Z614 15),Z3875,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1415 u32 32),(R (R Z4866 u14 14) u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2176,Z6040,Z2176,Z2176⟩,⟨(R Z2883 u64 64),Z7258,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u114 Z899 114),Z4158,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u96 Z1638 96),Z5170,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2291 u124 124),Z6755,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3073 u64 64),Z7429,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3196 128),Z7463,(R u1 Z15 1)⟩,⟨(R Z968 u91 91),Z4234,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1706 u113 113),(R (R Z5219 u91 91) u124 124),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2345,Z6830,Z2345,Z2345⟩⟩,⟨⟨(R u65 Z207 65),Z3488,(R Z7678 u46 46),(R u65 Z207 65)⟩,⟨Z1125,(R Z4580 u124 124),Z1125,Z1125⟩,⟨Z1937,(R Z5444 u91 91),Z1937,Z1937⟩,⟨(R u128 Z2499 128),Z6998,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨Z464,Z3733,Z464,Z464⟩,⟨Z1291,(R (R Z4790 u14 14) u78 78),Z1291,Z1291⟩,⟨(R u103 Z2064 103),Z5764,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2741 117),Z7186,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z3986 u14 14) u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1487,(R (R Z4894 u14 14) u78 78),Z1487,Z1487⟩,⟨Z2212,Z6453,Z2212,Z2212⟩,⟨(R u57 Z2926 57),Z7298,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3245 128),Z7516,(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z4306,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1787 u39 39),Z5278,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2400 u78 78),Z6901,(R Z2400 u78 78),(R Z2400 u78 78)⟩⟩,⟨⟨(R Z275 u78 78),Z3572,Z7738,(R Z275 u78 78)⟩,⟨Z1161,(R Z4638 u124 124),Z1161,Z1161⟩,⟨Z1965,(R (R Z5507 u91 91) u124 124),Z1965,Z1965⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7042,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3799,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1335,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),Z1335,Z1335⟩,⟨(R u57 Z2100 57),Z5800,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2782 117),Z7213,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4021 u14 14) u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 Z1528 96),Z5078,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2234,(R Z6585 u46 46),Z2234,Z2234⟩,⟨(R u57 Z2947 57),Z7364,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3337,Z7582,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4362 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1833 4),Z5336,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u103 Z2438 103),Z6923,(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u4 Z345 4),Z3613,(R Z7812 u46 46),(R u4 Z345 4)⟩,⟨Z1186,(R Z4726 u124 124),Z1186,Z1186⟩,⟨(R u103 Z2010 103),Z5568,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2663 u113 113),Z7079,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u68 Z581 68),Z3841,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1363,(R (R Z4842 u14 14) u78 78),Z1363,Z1363⟩,⟨(R Z2157 u46 46),Z5834,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7243,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R Z859 u113 113),(R (R Z4044 u14 14) u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u15 Z1569 15),Z5149,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2261,Z6714,Z2261,Z2261⟩,⟨(R u57 Z3003 57),(R Z7407 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3415,Z7641,(R u68 Z166 68)⟩,⟨Z1103,Z4482,Z1103,Z1103⟩,⟨(R u53 Z1877 53),Z5386,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u128 Z2483 128),Z6957,(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R u1 Z389 1),Z3675,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1226 96),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u103 Z2029 103),Z5682,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2717 u124 124),Z7131,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z624 u14 14),Z3879,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u96 Z1431 96),(R (R Z4871 u14 14) u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2180,Z6185,Z2180,Z2180⟩,⟨(R u128 Z2896 128),Z7262,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u114 Z908 114),Z4171,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u96 Z1644 96),Z5177,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2295,Z6770,Z2295,Z2295⟩,⟨(R Z3078 u64 64),Z7434,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3200 128),(R Z7470 u46 46),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R Z4254 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1736 u50 50),Z5234,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2376,Z6858,Z2376,Z2376⟩⟩,⟨⟨(R u65 Z214 65),Z3498,Z7688,(R u65 Z214 65)⟩,⟨Z1129,Z4594,Z1129,Z1129⟩,⟨(R Z1949 u46 46),(R (R Z5451 u91 91) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7006,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z482,Z3739,Z482,Z482⟩,⟨Z1302,(R (R Z4795 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2070,Z5773,Z2070,Z2070⟩,⟨(R u117 Z2749 117),Z7193,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u15 Z717 15),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1497,(R (R (R Z4898 u14 14) u78 78) u124 124),Z1497,Z1497⟩,⟨Z2217,Z6484,Z2217,Z2217⟩,⟨(R u121 Z2930 121),Z7304,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u128 (R u96 Z3294 96) 128),(R Z7527 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4322 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z1796 103),Z5285,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u15 Z2405 15),Z6906,(R u15 Z2405 15),(R u15 Z2405 15)⟩⟩,⟨⟨(R Z280 u78 78),Z3583,Z7760,(R Z280 u78 78)⟩,⟨Z1167,Z4658,Z1167,Z1167⟩,⟨Z1970,Z5530,Z1970,Z1970⟩,⟨Z2635,(R Z7049 u46 46),Z2635,Z2635⟩⟩,⟨⟨(R u4 Z551 4),Z3806,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1339,(R (R Z4816 u14 14) u78 78),Z1339,Z1339⟩,⟨(R u121 Z2117 121),(R Z5811 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7220,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4032 u14 14) u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1535,Z5087,Z1535,Z1535⟩,⟨Z2238,Z6632,Z2238,Z2238⟩,⟨(R u57 Z2953 57),Z7368,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3353,(R Z7593 u46 46),(R u4 Z154 4)⟩,⟨Z1070,Z4386,Z1070,Z1070⟩,⟨(R u4 Z1838 4),Z5356,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2450 u79 79),Z6934,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u4 Z352 4),Z3633,(R Z7843 u46 46),(R u4 Z352 4)⟩,⟨(R Z1203 u32 32),(R (R Z4754 u14 14) u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2014 103),Z5579,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2672,(R Z7091 u46 46),Z2672,Z2672⟩⟩,⟨⟨(R u68 Z589 68),Z3860,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1367,(R (R Z4847 u14 14) u78 78),Z1367,Z1367⟩,⟨Z2163,Z5848,Z2163,Z2163⟩,⟨(R u117 Z2845 117),Z7248,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z885,(R (R Z4048 u14 14) u78 78),Z885,Z885⟩,⟨(R u15 Z1573 15),Z5155,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2268,Z6722,Z2268,Z2268⟩,⟨(R u57 Z3013 57),Z7414,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3422,Z7646,(R u68 Z170 68)⟩,⟨Z1108,(R Z4502 u124 124),Z1108,Z1108⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5393,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2487,Z6971,Z2487,Z2487⟩⟩,⟨⟨(R u65 Z418 65),Z3707,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R (R Z4775 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2045,Z5689,Z2045,Z2045⟩,⟨(R u53 Z2725 53),Z7142,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3883,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1450,(R (R Z4875 u14 14) u78 78),Z1450,Z1450⟩,⟨Z2185,Z6224,Z2185,Z2185⟩,⟨(R u128 Z2902 128),Z7269,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z928,(R Z4179 u124 124),Z928,Z928⟩,⟨(R u96 Z1649 96),Z5189,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2319 u46 46),Z6784,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7440 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3158,Z7450,(R u1 Z8 1)⟩,⟨Z942,Z4198,Z942,Z942⟩,⟨(R u1 Z1663 1),Z5201,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2325,Z6790,Z2325,Z2325⟩⟩,⟨⟨Z175,Z3465,Z7654,Z175⟩,⟨Z1118,Z4560,Z1118,Z1118⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5408,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u128 Z2492 128),Z6979,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u65 Z428 65),Z3718,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z4781 u14 14) u78 78) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2053 u39 39),Z5754,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2731 53),Z7176,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z3977 u14 14) u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1471,(R (R Z4881 u14 14) u78 78),Z1471,Z1471⟩,⟨Z2191,Z6284,Z2191,Z2191⟩,⟨(R u57 Z2914 57),(R Z7283 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3233 u64 64),(R Z7479 u46 46),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z4282,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u114 Z1746 114),Z5268,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2385,Z6885,Z2385,Z2385⟩⟩,⟨⟨(R Z249 u14 14),Z3534,Z7702,(R Z249 u14 14)⟩,⟨Z1146,(R Z4610 u124 124),Z1146,Z1146⟩,⟨Z1955,(R (R Z5478 u91 91) u124 124),Z1955,Z1955⟩,⟨(R u114 Z2601 114),Z7024,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨Z493,Z3760,Z493,Z493⟩,⟨Z1316,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1316,Z1316⟩,⟨Z2083,Z5789,Z2083,Z2083⟩,⟨(R u53 Z2755 53),Z7199,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z3996 u14 14) u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1507,(R (R Z4903 u14 14) u78 78),Z1507,Z1507⟩,⟨Z2224,(R Z6517 u46 46),Z2224,Z2224⟩,⟨(R u121 Z2937 121),Z7334,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u128 (R u96 Z3310 96) 128),(R Z7561 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4342 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1815,Z5296,Z1815,Z1815⟩,⟨(R u15 Z2414 15),Z6912,(R u15 Z2414 15),(R u15 Z2414 15)⟩⟩,⟨⟨(R u103 Z323 103),Z3593,(R Z7787 u46 46),(R u103 Z323 103)⟩,⟨Z1177,Z4702,Z1177,Z1177⟩,⟨Z1975,Z5557,Z1975,Z1975⟩,⟨Z2647,Z7068,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z561 4),Z3829,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1346,(R (R Z4822 u14 14) u78 78),Z1346,Z1346⟩,⟨(R u121 Z2126 121),Z5818,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2807 53),Z7232,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z833,(R (R (R Z4037 u14 14) u78 78) u124 124),Z833,Z833⟩,⟨(R Z1551 u78 78),Z5108,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2243,(R Z6660 u46 46),Z2243,Z2243⟩,⟨(R u121 (R u114 Z2980 114) 121),(R Z7392 u46 46),(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3375,(R Z7623 u46 46),(R u68 Z159 68)⟩,⟨Z1088,(R Z4412 u124 124),Z1088,Z1088⟩,⟨(R u68 Z1857 68),Z5378,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2472,Z6940,Z2472,Z2472⟩⟩,⟨⟨(R u68 Z367 68),Z3644,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1213 96),(R (R Z4761 u14 14) u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2022 103),(R Z5584 u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2690 u50 50),Z7109,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u15 Z611 15),Z3868,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1404,(R (R Z4863 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2173,(R Z5870 u124 124),Z2173,Z2173⟩,⟨Z2878,(R Z7253 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u114 Z894 114),Z4143,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5163,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2275,Z6749,Z2275,Z2275⟩,⟨(R u121 Z3039 121),Z7424,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3182 u46 46) u64 64),Z7458,(R u1 Z12 1)⟩,⟨(R Z964 u91 91),Z4222,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u65 Z1692 65),(R Z5212 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2336,Z6819,Z2336,Z2336⟩⟩,⟨⟨(R u1 Z188 1),Z3471,Z7667,(R u1 Z188 1)⟩,⟨Z1122,Z4574,Z1122,Z1122⟩,⟨Z1924,Z5417,Z1924,Z1924⟩,⟨(R u128 Z2496 128),Z6990,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨Z440,Z3727,Z440,Z440⟩,⟨(R Z1282 u91 91),(R (R Z4785 u14 14) u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u103 Z2060 103),Z5760,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2737 117),Z7182,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z3982 u14 14) u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1479,(R (R (R Z4886 u14 14) u78 78) u124 124),Z1479,Z1479⟩,⟨Z2198,(R Z6333 u46 46),Z2198,Z2198⟩,⟨(R u57 Z2920 57),Z7290,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3242 128),Z7502,(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z4294,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u114 Z1755 114),Z5273,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2397 u78 78),Z6892,(R Z2397 u78 78),(R Z2397 u78 78)⟩⟩,⟨⟨Z258,Z3546,Z7724,Z258⟩,⟨Z1155,Z4618,Z1155,Z1155⟩,⟨Z1962,(R (R Z5485 u91 91) u124 124),Z1962,Z1962⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7034,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨Z523,Z3786,Z523,Z523⟩,⟨Z1328,(R (R (R Z4806 u14 14) u78 78) u91 91),Z1328,Z1328⟩,⟨(R u57 Z2093 57),Z5795,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u53 Z2762 53),Z7206,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4012 u14 14) u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5066,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2230,Z6560,Z2230,Z2230⟩,⟨(R u121 Z2944 121),Z7353,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3323,Z7575,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4355 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1827 4),Z5308,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u103 Z2429 103),Z6917,(R u103 Z2429 103),(R u103 Z2429 103)⟩⟩,⟨⟨(R u4 Z339 4),Z3601,Z7803,(R u4 Z339 4)⟩,⟨Z1181,(R Z4721 u124 124),Z1181,Z1181⟩,⟨(R u103 Z2007 103),Z5564,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2660 u113 113),Z7073,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u68 Z574 68),Z3835,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1352,(R (R Z4839 u14 14) u78 78),Z1352,Z1352⟩,⟨Z2140,(R Z5829 u124 124),Z2140,Z2140⟩,⟨(R u53 Z2819 53),Z7238,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4041 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1566,(R Z5135 u124 124),Z1566,Z1566⟩,⟨Z2254,Z6677,Z2254,Z2254⟩,⟨(R u57 Z3000 57),Z7401,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3382,Z7634,(R u68 Z163 68)⟩,⟨Z1098,Z4474,Z1098,Z1098⟩,⟨(R u68 Z1863 68),Z5382,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6944,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z378 68),Z3651,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1222 96),(R (R Z4766 u14 14) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u103 Z2026 103),(R Z5669 u124 124),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u114 Z2696 114),Z7122,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u15 Z615 15),Z3876,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1417 u32 32),(R (R Z4867 u14 14) u78 78),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2177,Z6148,Z2177,Z2177⟩,⟨(R u128 Z2890 128),Z7259,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z901,Z4161,Z901,Z901⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5171,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R Z2292 u124 124),Z6758,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3074 u64 64),(R Z7430 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3197 128),(R Z7464 u46 46),(R u1 Z17 1)⟩,⟨(R Z969 u91 91),Z4238,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1712,(R Z5221 u91 91),Z1712,Z1712⟩,⟨Z2346,Z6831,Z2346,Z2346⟩⟩,⟨⟨(R u65 Z208 65),Z3491,Z7679,(R u65 Z208 65)⟩,⟨Z1126,Z4582,Z1126,Z1126⟩,⟨(R Z1945 u46 46),(R Z5445 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u128 Z2500 128),Z7003,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R Z466 u14 14),Z3735,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1294,(R (R Z4791 u14 14) u78 78),Z1294,Z1294⟩,⟨(R u103 Z2065 103),Z5769,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2743 117),Z7190,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z3987 u14 14) u78 78),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1490,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1490,Z1490⟩,⟨Z2214,Z6455,Z2214,Z2214⟩,⟨(R u57 Z2927 57),Z7301,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3246 128),(R Z7518 u46 46),Z35⟩,⟨(R u68 Z1008 68),Z4310,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1788 u39 39),Z5281,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2401,Z6902,Z2401,Z2401⟩⟩,⟨⟨(R Z276 u78 78),Z3574,(R Z7750 u46 46),(R Z276 u78 78)⟩,⟨Z1163,(R Z4640 u124 124),Z1163,Z1163⟩,⟨Z1966,Z5523,Z1966,Z1966⟩,⟨Z2613,Z7043,Z2613,Z2613⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3800,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1336,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1336,Z1336⟩,⟨(R u57 Z2102 57),Z5801,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2783 117),Z7215,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4022 u14 14) u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u96 Z1530 96),Z5079,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2235,Z6592,Z2235,Z2235⟩,⟨(R u57 Z2949 57),Z7365,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3341,(R Z7584 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4366 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1834 4),Z5339,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2439,Z6927,Z2439,Z2439⟩⟩,⟨⟨(R u4 Z346 4),Z3620,(R Z7833 u46 46),(R u4 Z346 4)⟩,⟨Z1189,(R (R Z4751 u14 14) u78 78),Z1189,Z1189⟩,⟨(R u103 Z2011 103),Z5570,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2665 u113 113),Z7080,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u68 Z583 68),Z3854,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1364,(R (R Z4844 u14 14) u78 78),Z1364,Z1364⟩,⟨(R Z2159 u46 46),Z5843,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u117 Z2836 117),(R Z7244 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z864,(R (R Z4045 u14 14) u78 78),Z864,Z864⟩,⟨(R u15 Z1570 15),Z5150,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2264,Z6715,Z2264,Z2264⟩,⟨(R u57 Z3010 57),Z7409,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3417,Z7643,(R u68 Z167 68)⟩,⟨Z1104,Z4496,Z1104,Z1104⟩,⟨(R u53 Z1879 53),(R Z5387 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2484,Z6961,Z2484,Z2484⟩⟩,⟨⟨(R u1 Z392 1),Z3677,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1228 96),(R (R Z4770 u14 14) u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2030,Z5683,Z2030,Z2030⟩,⟨(R u53 Z2721 53),(R Z7133 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z644,Z3880,Z644,Z644⟩,⟨(R u96 Z1432 96),(R (R Z4872 u14 14) u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2181,Z6196,Z2181,Z2181⟩,⟨(R u128 Z2899 128),Z7263,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z911,Z4174,Z911,Z911⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5185,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2308,(R Z6775 u46 46),Z2308,Z2308⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7435,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3204,Z7474,(R u65 Z22 65)⟩,⟨(R u4 Z978 4),Z4258,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1738 u50 50),Z5248,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2377,Z6861,Z2377,Z2377⟩⟩,⟨⟨(R u65 Z218 65),Z3505,Z7691,(R u65 Z218 65)⟩,⟨Z1134,Z4596,Z1134,Z1134⟩,⟨(R Z1950 u46 46),(R Z5465 u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7012 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z487 u78 78),Z3741,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1305,(R (R (R Z4796 u14 14) u78 78) u124 124),Z1305,Z1305⟩,⟨Z2072,(R Z5780 u124 124),Z2072,Z2072⟩,⟨(R u117 Z2750 117),Z7194,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u15 Z718 15),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1498,(R (R Z4899 u14 14) u78 78),Z1498,Z1498⟩,⟨Z2220,Z6500,Z2220,Z2220⟩,⟨(R u121 Z2931 121),Z7305,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u128 (R u96 Z3299 96) 128),Z7528,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4330 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z1802 103),Z5288,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2407,Z6907,Z2407,Z2407⟩⟩,⟨⟨Z281,Z3585,(R Z7763 u46 46),Z281⟩,⟨Z1169,(R Z4662 u124 124),Z1169,Z1169⟩,⟨Z1971,Z5544,Z1971,Z1971⟩,⟨Z2639,Z7050,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z554 4),Z3823,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1340,(R (R Z4817 u14 14) u78 78),Z1340,Z1340⟩,⟨(R u121 Z2119 121),Z5812,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2787 117),Z7224,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z811,(R (R Z4033 u14 14) u78 78),Z811,Z811⟩,⟨(R u96 Z1537 96),(R Z5090 u91 91),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2239,Z6644,Z2239,Z2239⟩,⟨(R u57 Z2956 57),(R Z7384 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3355,Z7594,(R u4 Z155 4)⟩,⟨Z1076,Z4390,Z1076,Z1076⟩,⟨(R u68 Z1848 68),Z5358,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2454,Z6935,Z2454,Z2454⟩⟩,⟨⟨(R u4 Z353 4),Z3637,(R Z7849 u46 46),(R u4 Z353 4)⟩,⟨Z1205,(R (R Z4756 u14 14) u78 78),Z1205,Z1205⟩,⟨(R u103 Z2016 103),Z5580,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2674,Z7095,Z2674,Z2674⟩⟩,⟨⟨(R u68 Z590 68),Z3861,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1394,(R (R Z4848 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2164,Z5849,Z2164,Z2164⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7249,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R Z887 u50 50),Z4122,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u96 Z1581 96),Z5158,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2269,Z6725,Z2269,Z2269⟩,⟨(R u57 Z3014 57),Z7417,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3424,Z7647,(R u68 Z171 68)⟩,⟨Z1110,Z4506,Z1110,Z1110⟩,⟨(R u117 Z1903 117),Z5395,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u128 Z2488 128),Z6972,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u65 Z421 65),Z3708,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R Z4776 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2046,Z5691,Z2046,Z2046⟩,⟨(R u53 Z2726 53),(R Z7163 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3884,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1453,(R (R Z4876 u14 14) u78 78),Z1453,Z1453⟩,⟨Z2186,Z6236,Z2186,Z2186⟩,⟨(R u128 Z2903 128),Z7272,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z932,Z4182,Z932,Z932⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5192,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R Z2320 u46 46),Z6785,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7441,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3179 u46 46) u64 64),Z7455,(R u1 Z9 1)⟩,⟨Z944,Z4206,Z944,Z944⟩,⟨(R u1 Z1672 1),Z5206,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2328,Z6791,Z2328,Z2328⟩⟩,⟨⟨(R u1 Z176 1),Z3467,Z7655,(R u1 Z176 1)⟩,⟨Z1119,Z4564,Z1119,Z1119⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5409 u124 124),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2493,Z6983,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z430 65),Z3719,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R (R Z4782 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2056,Z5757,Z2056,Z2056⟩,⟨(R u53 Z2732 53),Z7177,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z3978 u14 14) u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1472,(R (R Z4882 u14 14) u78 78),Z1472,Z1472⟩,⟨Z2193,Z6305,Z2193,Z2193⟩,⟨(R u57 Z2916 57),Z7284,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3234 u64 64),Z7480,(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z4286,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1749,Z5269,Z1749,Z1749⟩,⟨Z2391,Z6886,Z2391,Z2391⟩⟩,⟨⟨(R Z250 u14 14),Z3536,(R Z7708 u46 46),(R Z250 u14 14)⟩,⟨Z1151,(R Z4612 u124 124),Z1151,Z1151⟩,⟨Z1957,(R Z5479 u91 91),Z1957,Z1957⟩,⟨(R u114 Z2602 114),Z7028,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u15 Z505 15),Z3762,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1319,(R (R (R Z4803 u14 14) u78 78) u91 91),Z1319,Z1319⟩,⟨(R u57 Z2086 57),Z5792,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2756 53),Z7200,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4002 u14 14) u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1509,(R Z5058 u91 91),Z1509,Z1509⟩,⟨Z2225,Z6521,Z2225,Z2225⟩,⟨(R u121 Z2938 121),Z7340,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u128 (R Z3311 u124 124) 128),Z7567,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4344 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1818,Z5303,Z1818,Z1818⟩,⟨(R u15 Z2417 15),(R Z6913 u46 46),(R u15 Z2417 15),(R u15 Z2417 15)⟩⟩,⟨⟨(R Z328 u79 79),Z3594,Z7788,(R Z328 u79 79)⟩,⟨Z1178,Z4704,Z1178,Z1178⟩,⟨Z1976,Z5558,Z1976,Z1976⟩,⟨Z2648,Z7070,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z563 4),Z3830,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1347,(R (R (R Z4823 u14 14) u78 78) u124 124),Z1347,Z1347⟩,⟨(R u121 Z2128 121),Z5819,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2808 53),Z7233,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4038 u14 14) u78 78) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1553,Z5114,Z1553,Z1553⟩,⟨Z2245,Z6664,Z2245,Z2245⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7395,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3376,Z7624,(R u68 Z160 68)⟩,⟨Z1090,Z4414,Z1090,Z1090⟩,⟨(R u68 Z1859 68),(R Z5379 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6941,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z3645,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1217 96),(R (R Z4763 u14 14) u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2023 103),Z5586,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2692 u50 50),(R Z7114 u46 46),(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u15 Z612 15),Z3873,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1409,(R (R Z4864 u14 14) u78 78),Z1409,Z1409⟩,⟨Z2174,(R Z5872 u124 124),Z2174,Z2174⟩,⟨(R Z2880 u64 64),Z7254,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z895,Z4150,Z895,Z895⟩,⟨(R u96 Z1635 96),Z5165,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2289 u124 124),Z6753,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7425,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3183 u46 46),Z7459,(R u1 Z13 1)⟩,⟨Z966,Z4226,Z966,Z966⟩,⟨(R u65 Z1694 65),(R Z5213 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2342,Z6823,Z2342,Z2342⟩⟩,⟨⟨(R u65 Z202 65),Z3472,Z7673,(R u65 Z202 65)⟩,⟨Z1123,(R Z4577 u124 124),Z1123,Z1123⟩,⟨Z1928,(R Z5424 u91 91),Z1928,Z1928⟩,⟨(R u128 Z2497 128),Z6992,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R Z461 u14 14),Z3729,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1288,(R (R Z4787 u14 14) u78 78),Z1288,Z1288⟩,⟨(R u103 Z2061 103),Z5761,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2739 117),(R Z7184 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z3984 u14 14) u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1481,(R (R Z4887 u14 14) u78 78),Z1481,Z1481⟩,⟨Z2207,Z6340,Z2207,Z2207⟩,⟨(R u57 Z2921 57),Z7295,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3243 128),Z7509,(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z4298,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1760,(R Z5274 u124 124),Z1760,Z1760⟩,⟨(R Z2398 u78 78),(R Z6897 u46 46),(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨Z264,Z3550,(R Z7727 u46 46),Z264⟩,⟨Z1156,Z4624,Z1156,Z1156⟩,⟨Z1963,(R (R Z5500 u91 91) u124 124),Z1963,Z1963⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7037,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3787,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1329,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1329,Z1329⟩,⟨(R u57 Z2095 57),Z5797,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2763 53),(R Z7211 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4016 u14 14) u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5071,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2232,Z6581,Z2232,Z2232⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7359,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3325,Z7576,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4358 u91 91) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1828 4),(R Z5311 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u103 Z2432 103),Z6919,(R u103 Z2432 103),(R u103 Z2432 103)⟩⟩,⟨⟨(R u4 Z340 4),Z3602,Z7806,(R u4 Z340 4)⟩,⟨Z1182,(R Z4722 u124 124),Z1182,Z1182⟩,⟨(R u103 Z2008 103),Z5565,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2661 u113 113),Z7076,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u68 Z577 68),Z3837,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1355,(R (R Z4840 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2151,Z5830,Z2151,Z2151⟩,⟨(R u53 Z2821 53),Z7239,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4042 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u15 Z1567 15),Z5137,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2256,Z6680,Z2256,Z2256⟩,⟨(R u57 Z3001 57),Z7402,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3412,(R Z7639 u46 46),(R u68 Z164 68)⟩,⟨Z1099,Z4478,Z1099,Z1099⟩,⟨(R u68 Z1864 68),Z5383,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2481,Z6948,Z2481,Z2481⟩⟩,⟨⟨(R u68 Z379 68),Z3671,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1223 96),(R (R Z4767 u14 14) u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u103 Z2027 103),Z5673,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u114 Z2704 114),(R Z7124 u46 46),(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨Z618,Z3877,Z618,Z618⟩,⟨(R Z1419 u32 32),(R (R Z4868 u14 14) u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2178,Z6160,Z2178,Z2178⟩,⟨(R u128 Z2893 128),Z7260,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u114 Z903 114),Z4163,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5173,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2293 u124 124),Z6761,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3075 u64 64),Z7431,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3198 128),Z7465,(R u1 Z18 1)⟩,⟨Z970,(R Z4242 u124 124),Z970,Z970⟩,⟨Z1734,Z5228,Z1734,Z1734⟩,⟨Z2347,Z6845,Z2347,Z2347⟩⟩,⟨⟨(R u65 Z212 65),Z3493,Z7680,(R u65 Z212 65)⟩,⟨Z1127,Z4586,Z1127,Z1127⟩,⟨(R Z1946 u46 46),(R Z5446 u91 91),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2502,Z7004,Z2502,Z2502⟩⟩,⟨⟨Z469,Z3737,Z469,Z469⟩,⟨Z1299,(R (R Z4792 u14 14) u78 78),Z1299,Z1299⟩,⟨(R u103 Z2066 103),Z5770,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2744 117),Z7191,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z3988 u14 14) u78 78),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1495,(R (R Z4896 u14 14) u78 78),Z1495,Z1495⟩,⟨Z2215,Z6456,Z2215,Z2215⟩,⟨(R u57 Z2928 57),Z7302,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u128 Z3247 128),Z7522,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4314 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1789,(R Z5282 u124 124),Z1789,Z1789⟩,⟨Z2402,Z6904,Z2402,Z2402⟩⟩,⟨⟨Z277,Z3575,(R Z7755 u46 46),Z277⟩,⟨Z1164,Z4642,Z1164,Z1164⟩,⟨Z1967,Z5525,Z1967,Z1967⟩,⟨Z2623,Z7044,Z2623,Z2623⟩⟩,⟨⟨Z546,Z3801,Z546,Z546⟩,⟨Z1337,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1337,Z1337⟩,⟨(R u121 Z2112 121),Z5807,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7217,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4023 u14 14) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1531,Z5080,Z1531,Z1531⟩,⟨Z2236,Z6608,Z2236,Z2236⟩,⟨(R u57 Z2950 57),(R Z7366 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3351,Z7586,(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),Z4376,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1836 4),Z5353,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u103 Z2441 103),(R Z6928 u46 46),(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u4 Z347 4),Z3625,Z7835,(R u4 Z347 4)⟩,⟨Z1192,(R (R Z4752 u14 14) u78 78),Z1192,Z1192⟩,⟨(R u103 Z2012 103),Z5571,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2666,Z7086,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z586 68),Z3858,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1365,(R (R Z4845 u14 14) u78 78),Z1365,Z1365⟩,⟨(R Z2161 u46 46),Z5845,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u117 Z2843 117),Z7245,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z869,(R (R Z4046 u14 14) u78 78),Z869,Z869⟩,⟨Z1571,Z5152,Z1571,Z1571⟩,⟨Z2266,Z6716,Z2266,Z2266⟩,⟨(R u57 Z3011 57),Z7411,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3418,Z7644,(R u68 Z168 68)⟩,⟨Z1105,Z4498,Z1105,Z1105⟩,⟨(R u53 Z1881 53),Z5388,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2485,(R Z6967 u46 46),Z2485,Z2485⟩⟩,⟨⟨(R u1 Z402 1),Z3691,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1231,(R (R Z4772 u14 14) u78 78),Z1231,Z1231⟩,⟨Z2041,(R Z5684 u124 124),Z2041,Z2041⟩,⟨(R u53 Z2722 53),Z7139,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z645,Z3881,Z645,Z645⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z4873 u14 14) u78 78) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2183,Z6212,Z2183,Z2183⟩,⟨(R u128 Z2900 128),Z7266,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z917,Z4175,Z917,Z917⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5187 u124 124),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R Z2316 u46 46),Z6776,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7438,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3209,(R Z7475 u46 46),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),Z4266,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u114 Z1741 114),Z5250,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2379,(R Z6874 u46 46),Z2379,Z2379⟩⟩,⟨⟨(R u65 Z219 65),Z3506,(R Z7693 u46 46),(R u65 Z219 65)⟩,⟨Z1135,Z4604,Z1135,Z1135⟩,⟨Z1951,(R Z5466 u91 91),Z1951,Z1951⟩,⟨(R u114 Z2598 114),Z7013,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R Z488 u78 78),Z3756,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1310,(R (R Z4797 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2073,(R Z5783 u124 124),Z2073,Z2073⟩,⟨(R u117 Z2751 117),Z7196,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u15 Z719 15),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1499,(R (R Z4900 u14 14) u78 78),Z1499,Z1499⟩,⟨Z2221,Z6501,Z2221,Z2221⟩,⟨(R u121 Z2933 121),Z7320,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u128 (R u96 Z3300 96) 128),(R Z7535 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1018,(R Z4332 u91 91),Z1018,Z1018⟩,⟨(R u103 Z1803 103),(R Z5289 u124 124),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u15 Z2408 15),Z6908,(R u15 Z2408 15),(R u15 Z2408 15)⟩⟩,⟨⟨(R u15 Z289 15),Z3586,Z7782,(R u15 Z289 15)⟩,⟨Z1172,Z4666,Z1172,Z1172⟩,⟨Z1972,Z5547,Z1972,Z1972⟩,⟨Z2644,Z7053,Z2644,Z2644⟩⟩,⟨⟨(R u4 Z555 4),Z3826,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1342,(R (R Z4818 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u121 Z2121 121),Z5813,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2788 117),Z7227,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4034 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1539 96),(R Z5092 u91 91),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2240,Z6653,Z2240,Z2240⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7385,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3357,(R Z7601 u46 46),(R u4 Z156 4)⟩,⟨Z1079,Z4406,Z1079,Z1079⟩,⟨(R u68 Z1851 68),Z5359,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2459,Z6936,Z2459,Z2459⟩⟩,⟨⟨(R u68 Z361 68),Z3639,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1207 u32 32),(R (R Z4758 u14 14) u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2018 103),(R Z5581 u124 124),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2675,Z7098,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z592 68),Z3862,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1396,(R (R Z4859 u14 14) u78 78),Z1396,Z1396⟩,⟨Z2166,(R Z5851 u124 124),Z2166,Z2166⟩,⟨(R u117 Z2847 117),Z7250,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z888 u50 50),Z4126,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u96 Z1583 96),Z5160,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2270,Z6728,Z2270,Z2270⟩,⟨(R u57 Z3015 57),(R Z7419 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3427,(R Z7648 u46 46),(R u68 Z172 68)⟩,⟨Z1113,Z4508,Z1113,Z1113⟩,⟨(R u117 Z1905 117),Z5398,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2489,Z6973,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z422 65),Z3710,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R (R Z4777 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2047,Z5698,Z2047,Z2047⟩,⟨(R u53 Z2727 53),Z7164,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3885,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1455,(R (R Z4878 u14 14) u78 78),Z1455,Z1455⟩,⟨Z2187,Z6260,Z2187,Z2187⟩,⟨Z2904,Z7275,Z2904,Z2904⟩⟩,⟨⟨Z935,Z4187,Z935,Z935⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5193 u91 91),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2321,Z6786,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7442,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3180 u64 64),Z7456,(R u1 Z10 1)⟩,⟨Z950,Z4214,Z950,Z950⟩,⟨Z1680,(R Z5208 u91 91),Z1680,Z1680⟩,⟨Z2330,Z6803,Z2330,Z2330⟩⟩,⟨⟨(R u1 Z180 1),Z3469,(R Z7656 u46 46),(R u1 Z180 1)⟩,⟨Z1120,Z4570,Z1120,Z1120⟩,⟨(R u117 Z1914 117),Z5410,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u128 Z2494 128),(R Z6988 u46 46),(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u65 Z431 65),Z3722,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R Z4783 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u103 Z2058 103),(R Z5758 u124 124),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2735 53),Z7178,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z3979 u14 14) u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1473,(R (R Z4884 u14 14) u78 78),Z1473,Z1473⟩,⟨Z2194,Z6316,Z2194,Z2194⟩,⟨(R u57 Z2917 57),Z7285,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3235 u64 64),(R Z7483 u46 46),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z4287,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u114 Z1750 114),Z5270,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2395,Z6888,Z2395,Z2395⟩⟩,⟨⟨Z251,Z3539,Z7720,Z251⟩,⟨Z1153,Z4614,Z1153,Z1153⟩,⟨Z1959,(R Z5481 u91 91),Z1959,Z1959⟩,⟨(R u114 Z2605 114),Z7029,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u15 Z512 15),Z3763,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1320,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1320,Z1320⟩,⟨(R u57 Z2089 57),(R Z5793 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2757 53),Z7204,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4004 u14 14) u78 78),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1518,Z5059,Z1518,Z1518⟩,⟨Z2226,Z6524,Z2226,Z2226⟩,⟨(R u121 Z2940 121),Z7344,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3317,Z7568,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4350 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1822 4),Z5305,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u15 Z2420 15),Z6914,(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨Z334,Z3595,Z7789,Z334⟩,⟨Z1179,Z4714,Z1179,Z1179⟩,⟨(R u103 Z2004 103),Z5559,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2649,Z7071,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z564 4),Z3831,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1349,(R (R Z4824 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2131,Z5821,Z2131,Z2131⟩,⟨(R u53 Z2810 53),(R Z7234 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4039 u14 14) u78 78) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1564,Z5131,Z1564,Z1564⟩,⟨Z2248,(R Z6673 u46 46),Z2248,Z2248⟩,⟨(R u121 Z2982 121),Z7399,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3378,(R Z7627 u46 46),(R u68 Z161 68)⟩,⟨Z1093,Z4416,Z1093,Z1093⟩,⟨(R u68 Z1860 68),Z5380,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6942 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z3647,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1219 96),(R (R Z4764 u14 14) u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2024 103),Z5663,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u114 Z2693 114),Z7115,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u15 Z613 15),Z3874,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1410,(R (R (R Z4865 u14 14) u78 78) u124 124),Z1410,Z1410⟩,⟨Z2175,Z6020,Z2175,Z2175⟩,⟨(R Z2881 u64 64),Z7255,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u114 Z897 114),Z4154,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5169 u124 124),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2290,Z6754,Z2290,Z2290⟩,⟨Z3072,Z7428,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u128 Z3195 128),Z7462,(R u1 Z14 1)⟩,⟨(R Z967 u91 91),Z4228,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u65 Z1700 65),(R Z5214 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2344,Z6826,Z2344,Z2344⟩⟩,⟨⟨(R u65 Z206 65),Z3481,(R Z7674 u46 46),(R u65 Z206 65)⟩,⟨Z1124,(R Z4578 u124 124),Z1124,Z1124⟩,⟨Z1931,(R Z5430 u91 91),Z1931,Z1931⟩,⟨Z2498,(R Z6997 u46 46),Z2498,Z2498⟩⟩,⟨⟨(R Z462 u14 14),Z3732,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1289,(R (R Z4789 u14 14) u78 78),Z1289,Z1289⟩,⟨(R u103 Z2062 103),Z5763,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2740 117),Z7185,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z3985 u14 14) u78 78),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1485,(R (R Z4888 u14 14) u78 78),Z1485,Z1485⟩,⟨Z2210,Z6381,Z2210,Z2210⟩,⟨(R u57 Z2922 57),Z7297,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 Z3244 128),Z7513,(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),(R Z4302 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1765,Z5277,Z1765,Z1765⟩,⟨(R Z2399 u78 78),Z6898,(R Z2399 u78 78),(R Z2399 u78 78)⟩⟩,⟨⟨Z270,Z3566,Z7735,Z270⟩,⟨Z1158,Z4634,Z1158,Z1158⟩,⟨Z1964,(R (R Z5506 u91 91) u124 124),Z1964,Z1964⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7038,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R Z543 u91 91),Z3789,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1330,(R (R (R Z4809 u14 14) u78 78) u91 91),Z1330,Z1330⟩,⟨(R u57 Z2097 57),Z5798,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7212,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨Z758,(R (R Z4020 u14 14) u78 78),Z758,Z758⟩,⟨(R u96 Z1527 96),Z5072,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2233,Z6584,Z2233,Z2233⟩,⟨Z2946,Z7363,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3331,Z7579,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4360 u91 91) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1831 4),Z5333,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u103 Z2435 103),Z6920,(R u103 Z2435 103),(R u103 Z2435 103)⟩⟩,⟨⟨(R u4 Z341 4),Z3603,Z7810,(R u4 Z341 4)⟩,⟨Z1185,(R Z4723 u124 124),Z1185,Z1185⟩,⟨(R u103 Z2009 103),Z5567,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2662 u113 113),(R Z7078 u46 46),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u68 Z580 68),Z3840,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1358,(R (R Z4841 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2152,Z5833,Z2152,Z2152⟩,⟨(R u117 Z2833 117),Z7242,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4043 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1568,Z5148,Z1568,Z1568⟩,⟨Z2258,(R Z6692 u46 46),Z2258,Z2258⟩,⟨(R u57 Z3002 57),Z7405,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3413,Z7640,(R u68 Z165 68)⟩,⟨Z1100,Z4480,Z1100,Z1100⟩,⟨Z1871,Z5385,Z1871,Z1871⟩,⟨Z2482,Z6950,Z2482,Z2482⟩⟩,⟨⟨Z387,Z3674,Z387,Z387⟩,⟨Z1224,(R (R Z4768 u14 14) u78 78),Z1224,Z1224⟩,⟨(R u103 Z2028 103),(R Z5677 u124 124),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u114 Z2705 114),Z7128,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨Z619,Z3878,Z619,Z619⟩,⟨(R Z1420 u32 32),(R (R Z4869 u14 14) u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2179,Z6172,Z2179,Z2179⟩,⟨(R u128 Z2894 128),(R Z7261 u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u114 Z905 114),Z4164,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5174,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R Z2294 u124 124),Z6764,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3077 u64 64),Z7432,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3199 128),Z7466,(R u65 Z20 65)⟩,⟨(R u4 Z973 4),Z4246,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1735 u50 50),Z5233,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2375,Z6853,Z2375,Z2375⟩⟩,⟨⟨(R u65 Z213 65),Z3495,(R Z7682 u46 46),(R u65 Z213 65)⟩,⟨Z1128,Z4590,Z1128,Z1128⟩,⟨(R Z1948 u46 46),(R Z5449 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7005 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z476,Z3738,Z476,Z476⟩,⟨Z1300,(R (R Z4794 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2068,Z5772,Z2068,Z2068⟩,⟨(R u117 Z2745 117),Z7192,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z716 15),(R (R (R Z3989 u14 14) u78 78) u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1496,(R (R Z4897 u14 14) u78 78),Z1496,Z1496⟩,⟨Z2216,Z6457,Z2216,Z2216⟩,⟨(R u57 Z2929 57),(R Z7303 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3263,Z7525,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4316 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1790 u39 39),Z5283,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2404,Z6905,Z2404,Z2404⟩⟩,⟨⟨(R Z279 u78 78),Z3577,(R Z7759 u46 46),(R Z279 u78 78)⟩,⟨Z1165,Z4656,Z1165,Z1165⟩,⟨Z1968,Z5528,Z1968,Z1968⟩,⟨Z2634,Z7047,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z548 4),Z3803,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1338,(R (R Z4814 u14 14) u78 78),Z1338,Z1338⟩,⟨(R u121 Z2115 121),Z5809,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7218,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4024 u14 14) u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1533,Z5081,Z1533,Z1533⟩,⟨Z2237,Z6620,Z2237,Z2237⟩,⟨(R u57 Z2952 57),Z7367,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3352,Z7588,(R u4 Z146 4)⟩,⟨(R u117 Z1069 117),Z4382,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1837 4),Z5354,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u103 Z2444 103),Z6929,(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R u4 Z351 4),Z3632,(R Z7837 u46 46),(R u4 Z351 4)⟩,⟨Z1198,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1198,Z1198⟩,⟨(R u103 Z2013 103),Z5577,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2671,Z7089,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z587 68),Z3859,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1366,(R (R (R Z4846 u14 14) u78 78) u124 124),Z1366,Z1366⟩,⟨(R Z2162 u46 46),(R Z5847 u124 124),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7246,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z875,(R (R Z4047 u14 14) u78 78),Z875,Z875⟩,⟨(R u15 Z1572 15),(R Z5154 u124 124),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2267,Z6719,Z2267,Z2267⟩,⟨(R u57 Z3012 57),Z7412,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3420,Z7645,(R u68 Z169 68)⟩,⟨Z1107,(R Z4501 u124 124),Z1107,Z1107⟩,⟨(R u53 Z1888 53),Z5390,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u128 Z2486 128),Z6968,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u65 Z415 65),Z3696,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R Z4774 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2044,Z5688,Z2044,Z2044⟩,⟨(R u53 Z2724 53),(R Z7141 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3882,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1447,(R (R Z4874 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2184,Z6213,Z2184,Z2184⟩,⟨Z2901,(R Z7268 u46 46),Z2901,Z2901⟩⟩,⟨⟨Z922,(R Z4178 u124 124),Z922,Z922⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5188,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R Z2318 u46 46),Z6781,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7439,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3211,Z7476,(R u65 Z24 65)⟩,⟨(R u4 Z982 4),Z4274,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1743,Z5251,Z1743,Z1743⟩,⟨Z2380,(R Z6878 u46 46),Z2380,Z2380⟩⟩,⟨⟨Z225,Z3528,Z7699,Z225⟩,⟨Z1137,Z4606,Z1137,Z1137⟩,⟨Z1952,(R (R Z5470 u91 91) u124 124),Z1952,Z1952⟩,⟨(R u114 Z2599 114),Z7022,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R Z491 u78 78),Z3758,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1311,(R (R Z4798 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2076,Z5784,Z2076,Z2076⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7197,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z3993 u14 14) u78 78),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1500,(R (R (R Z4901 u14 14) u78 78) u124 124),Z1500,Z1500⟩,⟨Z2222,Z6509,Z2222,Z2222⟩,⟨(R u121 Z2934 121),Z7323,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u128 (R u96 Z3305 96) 128),Z7536,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R Z4334 u91 91),Z1023,Z1023⟩,⟨Z1805,Z5293,Z1805,Z1805⟩,⟨(R u15 Z2411 15),Z6909,(R u15 Z2411 15),(R u15 Z2411 15)⟩⟩,⟨⟨(R Z304 u39 39),Z3589,(R Z7783 u46 46),(R Z304 u39 39)⟩,⟨Z1175,Z4668,Z1175,Z1175⟩,⟨Z1973,Z5552,Z1973,Z1973⟩,⟨Z2645,Z7062,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z557 4),Z3827,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1343,(R (R Z4819 u14 14) u78 78),Z1343,Z1343⟩,⟨(R u121 Z2123 121),(R Z5814 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2789 117),Z7228,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4035 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1541 96),(R Z5093 u91 91),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2241,Z6656,Z2241,Z2241⟩,⟨(R u121 Z2978 121),(R Z7388 u46 46),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3359,Z7602,(R u4 Z157 4)⟩,⟨Z1082,Z4408,Z1082,Z1082⟩,⟨(R u68 Z1853 68),Z5374,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2461,Z6937,Z2461,Z2461⟩⟩,⟨⟨(R u68 Z365 68),Z3641,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1210 96),(R (R Z4759 u14 14) u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2020 103),Z5582,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2683,(R Z7103 u46 46),Z2683,Z2683⟩⟩,⟨⟨Z595,Z3863,Z595,Z595⟩,⟨Z1398,(R (R Z4860 u14 14) u78 78),Z1398,Z1398⟩,⟨Z2167,Z5852,Z2167,Z2167⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7251,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z891,(R Z4130 u91 91),Z891,Z891⟩,⟨(R u96 Z1588 96),Z5161,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2272,Z6740,Z2272,Z2272⟩,⟨(R u121 Z3036 121),Z7421,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3441,Z7649,(R u68 Z173 68)⟩,⟨Z1115,Z4554,Z1115,Z1115⟩,⟨(R u117 Z1907 117),Z5399,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u128 Z2490 128),Z6976,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u65 Z424 65),Z3713,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),(R (R Z4779 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2050,(R Z5699 u124 124),Z2050,Z2050⟩,⟨(R u53 Z2728 53),(R Z7167 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z650 u78 78),Z3886,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1469,(R (R Z4879 u14 14) u78 78),Z1469,Z1469⟩,⟨Z2188,Z6272,Z2188,Z2188⟩,⟨(R u128 Z2905 128),(R Z7279 u46 46),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z940,Z4190,Z940,Z940⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5198,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2322,Z6787,Z2322,Z2322⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7444,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42086 ok42086)
