import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s32033 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375473) (lf 13959299128) (lf 90117)) (node (lf 127005875364007) (lf 1008918478260371500) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399365) (lf 9372063002007264231514) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 118756651761676) (lf 1941675) (lf 1941675))) (node (node (lf 1384593) (lf 1080959575597105157) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 9298276001523035996206) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353737) (lf 1022420479438716948) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587536) (lf 90169885884436) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403111059) (lf 117656670355534) (lf 10403111059) (lf 10403111059)) (node (lf 103366241173668) (lf 1116992771199762486) (lf 103366241173668) (lf 103366241173668)) (node (lf 1117012018962432152) (lf 1022439172210409508) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1148555359906676926) (lf 103364428267546) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 120958896734348) (lf 1117012563415990362) (lf 120958896734348) (lf 120958896734348)) (node (lf 2089151) (lf 1135024762163740750) (lf 2089151) (lf 2089151)) (node (lf 1044961022799544484) (lf 1044959921408114758) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3211569) (lf 8191291207615796346916) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597575) (lf 3473791) (lf 8117540273311982485564) (lf 1597575)) (node (lf 7046897705) (lf 1026943871886327852) (lf 7046897705) (lf 7046897705)) (node (lf 44535388921869) (lf 9372026978707803340900) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501029) (lf 936826793187606542) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 123157383012404) (lf 13624270987) (lf 13624270987)) (node (lf 131404458762415) (lf 1135006070466002996) (lf 131404458762415) (lf 131404458762415)) (node (lf 48933972254741) (lf 124804636540950) (lf 48933972254741) (lf 48933972254741)) (node (lf 1024121) (lf 8191291198819703324692) (lf 1024121) (lf 1024121))) (node (node (lf 10256777027746147745798) (lf 138547525812302) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 855784546461073558) (lf 9371981917422762115126) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 51133398294605) (lf 15235072038) (lf 51133398294605) (lf 51133398294605)) (node (lf 3178765) (lf 11140382752) (lf 3178765) (lf 3178765))) (node (node (lf 999903581216882830) (lf 1080989263820882020) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 13624729795) (lf 1144031961552699476) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 15571116136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3547567) (lf 7231970444888118886438) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 94566926106668) (lf 8117459212916736180292) (lf 1105927)) (node (lf 11745452171) (lf 9150404811357684154414) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 124803965255692) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 96766553096206) (lf 1957999) (lf 1957999))) (node (node (lf 43433863553039) (lf 100064484294710) (lf 43433863553039) (lf 43433863553039)) (node (lf 62125695672361) (lf 1026943872423198772) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881991) (lf 1022431474957811738) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783927) (lf 8117315072439892623382) (lf 17114783927) (lf 17114783927))) (node (node (lf 5972893717) (lf 126452763508820) (lf 5972893717) (lf 5972893717)) (node (lf 11511308765289616048152) (lf 1144026463994544204) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364451415) (lf 124808529051704) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 990899676335603744) (lf 3227927) (lf 3227927))) (node (node (lf 1351717) (lf 1135033558995271782) (lf 1351717) (lf 1351717)) (node (lf 1026932878649892996) (lf 1117018059967332436) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108807751488355205353373736) (lf 7674539165976971395084) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211601) (lf 122056931524646) (lf 3211601) (lf 3211601)))) (node (node (node (lf 598021) (lf 1144008872278605868) (lf 8560280150977884684358) (lf 598021)) (node (lf 103915728511141) (lf 1135002771931168814) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232104501263) (lf 1022408384407977998) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718383) (lf 120955809267726) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 112159246417996) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 9372062981116543303732) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603593) (lf 124809334456352) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389369917) (lf 114359276273686) (lf 8389369917) (lf 8389369917))) (node (node (lf 14698111123) (lf 1026938371710943318) (lf 14698111123) (lf 14698111123)) (node (lf 16980091053) (lf 8855473095452583051340) (lf 16980091053) (lf 16980091053)) (node (lf 1013431976714764496) (lf 16845865020) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227941) (lf 792723698129174564) (lf 3227941) (lf 3227941))) (node (node (lf 8412526040113556504708) (lf 9297942734051098345516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 9298140915524447191126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150666052579048063176) (lf 96766418878476) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3539291) (lf 8191345257408394657840) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548871) (lf 3539313) (lf 1044956066809086008) (lf 548871)) (node (lf 8486322024707362447494) (lf 981879282807242796) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15638077641) (lf 1117018066946818148) (lf 15638077641) (lf 15638077641)) (node (lf 1958059) (lf 127552744914956) (lf 1958059) (lf 1958059))) (node (node (lf 1646761) (lf 1135002771930857477) (lf 1646761) (lf 1646761)) (node (lf 34637770711055) (lf 1008906384169156660) (lf 34637770711055) (lf 34637770711055)) (node (lf 1080978823225868432) (lf 1022438071625023508) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1085498367650955440) (lf 8191147083631627206676) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7748434236364146507923) (lf 15033475150) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103366241058964) (lf 8855401025763917086774) (lf 103366241058964) (lf 103366241058964)) (node (lf 52233044189211) (lf 1022413883576811558) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260675) (lf 118757591285786) (lf 3260675) (lf 3260675))) (node (node (lf 12819062927) (lf 1144034161180262490) (lf 12819062927) (lf 12819062927)) (node (lf 12819341489) (lf 125359358771278) (lf 12819341489) (lf 12819341489)) (node (lf 1612349146718330950) (lf 1044959922079203408) (lf 1612349146718330950) (lf 1612349146718330950)) (node (lf 3473719) (lf 8560280132286187012132) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335443) (lf 98965106622469) (lf 122058407919676) (lf 1335443)) (node (lf 11879653541) (lf 9298185928430976794668) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140365) (lf 9298240003512342544486) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389500973) (lf 7674584203072756809742) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 1035926879268028468) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 1026919677798547508) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 1022431474689376278) (lf 1761367) (lf 1761367)) (node (lf 1024101) (lf 122055723565076) (lf 1024101) (lf 1024101))) (node (node (lf 14429659287) (lf 117656670355540) (lf 14429659287) (lf 14429659287)) (node (lf 1107989974220062870) (lf 9372080996614564446262) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1567303803656110156) (lf 1022421580829409328) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3211535) (lf 11811553312) (lf 3211535) (lf 3211535))) (node (node (lf 19327623184) (lf 1117018060974129252) (lf 19327623184) (lf 19327623184)) (node (lf 1613893) (lf 1080983764853276756) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 8117206980551277395980) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293509) (lf 7674701309857208188966) (lf 3293509) (lf 3293509)))) (node (node (node (lf 581639) (lf 963864887317676076) (lf 8560226106682844512324) (lf 581639)) (node (lf 33538393350181) (lf 1008918478394589230) (lf 33538393350181) (lf 33538393350181)) (node (lf 8117504253868195217548) (lf 1022420478901846028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584210991) (lf 9529917454) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 123157517213750) (lf 11745222795) (lf 11745222795)) (node (lf 11879702701) (lf 1144037462735044660) (lf 11879702701) (lf 11879702701)) (node (lf 119311441649815) (lf 15234973722) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 990874387568066582) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 136348368306260) (lf 10268893333) (lf 10268893333)) (node (lf 172627486801946) (lf 8412697194487219961932) (lf 172627486801946) (lf 172627486801946)) (node (lf 15101321435) (lf 138003608223800) (lf 15101321435) (lf 15101321435)) (node (lf 3162395) (lf 13288128544) (lf 3162395) (lf 3162395))) (node (node (lf 88253503491431971867082756) (lf 1135039056553410672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687899719) (lf 1117019159478976596) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803303) (lf 936825693675978764) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375445) (lf 11811618864) (lf 3375445) (lf 3375445)))) (node (node (node (lf 598041) (lf 918829990421299246) (lf 118761215164496) (lf 598041)) (node (lf 130304007577741) (lf 1008926174976098350) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434573) (lf 1130512367651176462) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 675621311724306452) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 123158993141765) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 1008918478931460150) (lf 12282388627) (lf 12282388627)) (node (lf 12691900403601495359512) (lf 1859616) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 139104999932092) (lf 122055857782806) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 14832328853) (lf 1080981567373705302) (lf 14832328853) (lf 14832328853)) (node (lf 16980091061) (lf 9298239989218691383372) (lf 16980091061) (lf 16980091061)) (node (lf 123709823844560) (lf 1130525565012131902) (lf 123709823844560) (lf 123709823844560)) (node (lf 3211559) (lf 96768029491236) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 7896017206044386557996) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286983) (lf 9298239994716249522262) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579047833768) (lf 999876089398886412) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408231) (lf 990895278289027128) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 8117423179721670639676) (lf 286739)) (node (lf 3288670247) (lf 1116987273641623596) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 1135033564967960678) (lf 6107537483) (lf 6107537483)) (node (lf 2056363) (lf 81373390077966) (lf 2056363) (lf 2056363))) (node (node (lf 1812045835) (lf 819754097153851444) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122137102) (lf 918833285667848244) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698602707) (lf 15234924564) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 8191201126827155750932) (lf 2023635) (lf 2023635))) (node (node (lf 83418980840614172431630340) (lf 126452763508814) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 9150566945342316298294) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558297154224209946) (lf 1022425978204897318) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3547567) (lf 90163711868960) (lf 3547567) (lf 3547567))) (node (node (lf 14966513807) (lf 131956428636165) (lf 14966513807) (lf 14966513807)) (node (lf 12752224432) (lf 1135032458745249870) (lf 12752224432) (lf 12752224432)) (node (lf 131407277777063) (lf 1022439175700070488) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277113) (lf 6936768496512700645414) (lf 3277113) (lf 3277113)))) (node (node (node (lf 106501) (lf 138547525812229) (lf 114361960628286) (lf 106501)) (node (lf 3154485291) (lf 9372062976718496792620) (lf 3154485291) (lf 3154485291)) (node (lf 100344827885064449117683724) (lf 9372081023002843512934) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175177933) (lf 90169483231246) (lf 16175177933) (lf 16175177933))) (node (node (lf 9887797121270329483268) (lf 1116991672560844852) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781505959783715651750) (lf 1144013269855010868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641372183) (lf 1130525562327777302) (lf 52232641372183) (lf 52232641372183)) (node (lf 827445) (lf 84672461881366) (lf 827445) (lf 827445))) (node (node (lf 7896026202252887867526) (lf 15033475156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279136309) (lf 1135019264605536332) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353243) (lf 1044959919931719728) (lf 16980353243) (lf 16980353243)) (node (lf 3178773) (lf 458784) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 1144039658604183652) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 125359358771284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 6051198665889813790732) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260743) (lf 107763280150566) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 1026915281966759980) (lf 120959433146436) (lf 1630343)) (node (lf 59927477723173) (lf 123156979892270) (lf 59927477723173) (lf 59927477723173)) (node (lf 8707854109071898083468) (lf 1022435872064864268) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735119) (lf 7305793436785970806798) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731791) (lf 1135007169977434117) (lf 2214731791) (lf 2214731791)) (node (lf 16174686383) (lf 9298185932829023305780) (lf 16174686383) (lf 16174686383)) (node (lf 135804116066455) (lf 124806381305888) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712122600) (lf 103364159832086) (lf 16712122600) (lf 16712122600))) (node (node (lf 1269787) (lf 138547391594580) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 9371927886321861476428) (lf 4094074925) (lf 4094074925)) (node (lf 14967070935) (lf 1022421581634715708) (lf 14967070935) (lf 14967070935)) (node (lf 3211553) (lf 14496235552) (lf 3211553) (lf 3211553))) (node (node (lf 99517413499043) (lf 1135043454599921784) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821732469624815622) (lf 1135039055815114836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915945) (lf 8117306059743079727116) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178841) (lf 7969876242132420296752) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1253511) (lf 95666437783598) (lf 127557308317776) (lf 1253511)) (node (lf 6936768500368374268044) (lf 1144037462332391470) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396576851988690042896) (lf 1130525561790906382) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13577312605488510795824) (lf 792714901499150356) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1204243) (lf 1035940073541779532) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 1080963973643878454) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709622509721) (lf 124805576065060) (lf 123709622509721) (lf 123709622509721)) (node (lf 210015244632158) (lf 90170288537626) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 12684796045) (lf 1144031962022789206) (lf 12684796045) (lf 12684796045)) (node (lf 8523341879) (lf 15033073742) (lf 8523341879) (lf 8523341879)) (node (lf 1859747) (lf 1022431477776384068) (lf 1859747) (lf 1859747)) (node (lf 3375405) (lf 11006312484) (lf 3375405) (lf 3375405))) (node (node (lf 88859811084653856798556166) (lf 8855247897879028072492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 1026943874973335642) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 103363488743436) (lf 909387) (lf 909387)) (node (lf 3228009) (lf 990896377800671288) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 8191246184813662093372) (lf 1597573)) (node (lf 3825541157) (lf 9298122878036193493036) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 1144052858850623612) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 82472901722126) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476770955) (lf 963869285229969460) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155303) (lf 9371864822732938641460) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698569875) (lf 1022407285433204758) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 107762072190996) (lf 1859795) (lf 1859795))) (node (node (lf 12147957909) (lf 136348368306254) (lf 12147957909) (lf 12147957909)) (node (lf 100617327796375) (lf 1144037462869262390) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 1022438072832983078) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 11006148640) (lf 3227913) (lf 3227913))) (node (node (lf 122056126677134) (lf 139653010219134) (lf 122056126677134) (lf 122056126677134)) (node (lf 4765294659) (lf 1144050653250650190) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 15235514460) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473723) (lf 936839987327336486) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1155205) (lf 819749699107340332) (lf 120959030493246) (lf 1155205)) (node (lf 11745468587) (lf 9297969756748374245422) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 1022395190134030348) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 91268994875406) (lf 15906676909) (lf 15906676909))) (node (node (lf 13758505101) (lf 1144013270325116980) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959233624260750) (lf 9371909858729212428340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1540282755446259734) (lf 124804904779802) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 16712130775) (lf 10066591766) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825410071) (lf 125353251864660) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289750364200) (lf 1035940071327039564) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16980353229) (lf 124807320944696) (lf 16980353229) (lf 16980353229)) (node (lf 3293461) (lf 12751192096) (lf 3293461) (lf 3293461))) (node (node (lf 12013838499) (lf 1117019160351539302) (lf 12013838499) (lf 12013838499)) (node (lf 918844288368394372) (lf 138553498501204) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642313) (lf 8191020978444014092300) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408207) (lf 114360350015526) (lf 3408207) (lf 3408207)))) (node (node (node (lf 598023) (lf 1080958477495304236) (lf 8560226107782356140102) (lf 598023)) (node (lf 90673421238059478307602444) (lf 981880382318870574) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232238784583) (lf 15234859020) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114734831) (lf 8117504219226196017166) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473613) (lf 1144014369970962486) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 9371981916323250487348) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076770979996205891734) (lf 124807723647008) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072827) (lf 107762206408726) (lf 2072827) (lf 2072827))) (node (node (lf 1269899) (lf 139647037456468) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 8486529206778466173004) (lf 12685058221) (lf 12685058221)) (node (lf 123710025212121) (lf 1022435875286089788) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326241) (lf 15570108448) (lf 3326241) (lf 3326241))) (node (node (lf 125906229502117) (lf 1144052852743716988) (lf 125906229502117) (lf 125906229502117)) (node (lf 963880284776317062) (lf 1144052852273938516) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835899593) (lf 8117315066942334484492) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391835) (lf 108863462883376) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1253509) (lf 123156980359214) (lf 122060555403356) (lf 1253509)) (node (lf 8707709974640019669132) (lf 8855473078959908634670) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 124804502126612) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856721) (lf 9932374036) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 1144026464464650316) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995749) (lf 963870381587464246) (lf 103915996995749) (lf 103915996995749)) (node (lf 136904298930329) (lf 1022425978070679588) (lf 136904298930329) (lf 136904298930329)) (node (lf 1720444884026638398) (lf 96767358402586) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 103364428988556) (lf 123159933149274) (lf 103364428988556) (lf 103364428988556)) (node (lf 1564855) (lf 139646433132622) (lf 1564855) (lf 1564855)) (node (lf 128108474179749) (lf 1022431477910601798) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359023) (lf 104464611000356) (lf 3359023) (lf 3359023))) (node (node (lf 127005875314855) (lf 819749695819005996) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512069) (lf 9298185953719744233562) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 107761535320076) (lf 1958125) (lf 1958125)) (node (lf 3457387) (lf 13153894456) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 990910671452045368) (lf 155653)) (node (lf 6715398561535624495238) (lf 9298077842039919706156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564270277) (lf 9372081016405773746266) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 8191345237617185357836) (lf 1958115) (lf 1958115))) (node (node (lf 1646737) (lf 1080959577141149742) (lf 1646737) (lf 1646737)) (node (lf 34637904994319) (lf 9372062977818008420398) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353681) (lf 1022425976996937748) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587504) (lf 91269397528596) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013723795) (lf 117656804573262) (lf 12013723795) (lf 12013723795)) (node (lf 103366241173652) (lf 1135007169977679926) (lf 103366241173652) (lf 103366241173652)) (node (lf 9150593986187843141784) (lf 1044959919126413348) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9408965512754617893054) (lf 104463939911706) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10403111055) (lf 1135026961791287386) (lf 10403111055) (lf 10403111055)) (node (lf 12819292335) (lf 123159932780622) (lf 12819292335) (lf 12819292335)) (node (lf 1062975421309026468) (lf 15235334214) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260721) (lf 114360215797796) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1204363) (lf 3506559) (lf 118759872987196) (lf 1204363)) (node (lf 11342766245) (lf 1080987067414872108) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 9298276031209849946212) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 990869989521358862) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 1026919680013271092) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221903) (lf 1144013269854961716) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132995510293) (lf 1022420479572934678) (lf 51132995510293) (lf 51132995510293)) (node (lf 991333) (lf 114359142055956) (lf 991333) (lf 991333))) (node (node (lf 84023517546404981246148614) (lf 139646903238734) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107989974220161190) (lf 9298239977124063477814) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725718605909) (lf 16845684774) (lf 68725718605909) (lf 68725718605909)) (node (lf 3195149) (lf 936845484885409824) (lf 3195149) (lf 3195149))) (node (node (lf 158331889188880) (lf 1080989263955099748) (lf 158331889188880) (lf 158331889188880)) (node (lf 14161600707) (lf 123159932780628) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 639588115048153100) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 8117414160427787976742) (lf 3195205) (lf 3195205)))) (node (node (node (lf 122887) (lf 94567060324396) (lf 8560181070686570725444) (lf 122887)) (node (lf 783720904639398026) (lf 9297978763947629002798) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 1022407284762116108) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 990869989521555470) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961448974183116652550) (lf 100064618512438) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11215841098488869093392) (lf 1080987067951743028) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653084887) (lf 1022435873004388378) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781975) (lf 91269531746326) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825475609) (lf 126452897726548) (lf 3825475609) (lf 3825475609)) (node (lf 4228358171) (lf 1008923977966075980) (lf 4228358171) (lf 4228358171)) (node (lf 69825364451407) (lf 124809065988152) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 1044942872669356064) (lf 3277079) (lf 3277079))) (node (node (lf 24741763391523) (lf 1144040758115811430) (lf 24741763391523) (lf 24741763391523)) (node (lf 1630279) (lf 1135032458745249876) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 84671790792716) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244369) (lf 127554489745446) (lf 3244369) (lf 3244369)))) (node (node (node (lf 204817) (lf 1144008872412823596) (lf 120959567364166) (lf 204817)) (node (lf 97318390243469) (lf 1144009971320127534) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 1130494775464869902) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788341934) (lf 122055320911886) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 9731956877) (lf 963882479369502796) (lf 9731956877) (lf 9731956877)) (node (lf 12148170915) (lf 9372080995515052818484) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 124809468690464) (lf 66526426882133) (lf 66526426882133)) (node (lf 1711436585126035516) (lf 118757322850326) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 14698111115) (lf 1026938369496236039) (lf 14698111115) (lf 14698111115)) (node (lf 2072765) (lf 9150621000632472748108) (lf 2072765) (lf 2072765)) (node (lf 123709958095064) (lf 1022425979815510078) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260709) (lf 7674638258362913259556) (lf 3260709) (lf 3260709))) (node (node (lf 8412526040113757855876) (lf 6715425585324827770924) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646665) (lf 1135030265761988694) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063144) (lf 882782497342423052) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195229) (lf 120958090969136) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 14764703800) (lf 155659)) (node (lf 8486322024707295297670) (lf 123156845723692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638143177) (lf 1135032465456332900) (lf 15638143177) (lf 15638143177)) (node (lf 1859787) (lf 6493920524759159963662) (lf 1859787) (lf 1859787))) (node (node (lf 7379454317793767374980) (lf 1135002772535476270) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91276186993368266130636814) (lf 8486322028001467220020) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1080987069898653840) (lf 1022439171136667668) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1085497268139327664) (lf 96766955749396) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1220629) (lf 15033491534) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 9298122883533751631926) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 124805710282790) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326211) (lf 8191345245313766752282) (lf 3326211) (lf 3326211))) (node (node (lf 14966546575) (lf 125359359041636) (lf 14966546575) (lf 14966546575)) (node (lf 12752224432) (lf 131956428636238) (lf 12752224432) (lf 12752224432)) (node (lf 1612349146718330918) (lf 15235416144) (lf 1612349146718330918) (lf 1612349146718330918)) (node (lf 3178809) (lf 122056797306916) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597587) (lf 100064618266629) (lf 127555966140476) (lf 1597587)) (node (lf 15637749925) (lf 9371981911925203976236) (lf 15637749925) (lf 15637749925)) (node (lf 59928820162573) (lf 9372026979807314968678) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 8117306060842591354894) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887652990688889487364) (lf 1035926879402246196) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 1080962874132299828) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232775721031) (lf 1022435872735952918) (lf 52232775721031) (lf 52232775721031)) (node (lf 1024085) (lf 127553281785876) (lf 1024085) (lf 1024085))) (node (node (lf 12282159251) (lf 117656804573268) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 112155823816780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977997) (lf 1130512369932877872) (lf 123709890977997) (lf 123709890977997)) (node (lf 3244303) (lf 120952453529632) (lf 3244303) (lf 3244303))) (node (node (lf 158331889188880) (lf 1135032458745249797) (lf 158331889188880) (lf 158331889188880)) (node (lf 46734412128323) (lf 1117012562409111636) (lf 46734412128323) (lf 46734412128323)) (node (lf 66528037642343) (lf 78074720927756) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342661) (lf 8117423167627042734118) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1171591) (lf 981879285692973100) (lf 114362363281476) (lf 1171591)) (node (lf 26941055082509) (lf 9150503890549486485550) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 1022421578413490188) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 8117414147233648443406) (lf 8523735143) (lf 8523735143))) (node (node (lf 783705509597364358) (lf 123157517230134) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 132503030849709) (lf 8486529193584326639668) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804250415255) (lf 16845586458) (lf 135804250415255) (lf 135804250415255)) (node (lf 66527500640313) (lf 999881586957025302) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563877015) (lf 136347495596039) (lf 14563877015) (lf 14563877015)) (node (lf 172627352436762) (lf 8486484170782192386124) (lf 172627352436762) (lf 172627352436762)) (node (lf 140202833862871) (lf 127558583386168) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244315) (lf 990906273405468704) (lf 3244315) (lf 3244315))) (node (node (lf 88255274378863047984037892) (lf 1144046255673950320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 1135033558256894036) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404873) (lf 990868890009731084) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424597) (lf 103365904662576) (lf 3424597) (lf 3424597)))) (node (node (node (lf 598057) (lf 918829990555516974) (lf 8191345275000580702288) (lf 598057)) (node (lf 103915460010125) (lf 9298140893534214635566) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523155985) (lf 1022431474152505358) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510992464) (lf 82473304375316) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940557) (lf 1026932874152804428) (lf 14026940557) (lf 14026940557)) (node (lf 819754100241744018) (lf 9298077847537477845046) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12691900403601361141784) (lf 2056224) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1139548160517701820) (lf 127553416003606) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12684845197) (lf 1135024762163740677) (lf 12684845197) (lf 12684845197)) (node (lf 16980091053) (lf 9298276018015710412876) (lf 16980091053) (lf 16980091053)) (node (lf 1876195) (lf 1044959920871243838) (lf 1876195) (lf 1876195)) (node (lf 3227943) (lf 846766893926121508) (lf 3227943) (lf 3227943))) (node (node (lf 56628540153895) (lf 8043591158634331406380) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047028807) (lf 9298276023513268551766) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052578913616040) (lf 9395699724) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3424615) (lf 999902477677985848) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 104466221613116) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 1135001672419541036) (lf 3825541159) (lf 3825541159)) (node (lf 6107553867) (lf 1135039062526099568) (lf 6107553867) (lf 6107553867)) (node (lf 1663147) (lf 675618011578810382) (lf 1663147) (lf 1663147))) (node (node (lf 1812062219) (lf 98965106835508) (lf 1812062219) (lf 1812062219)) (node (lf 97318524510375) (lf 1008918478797242420) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134467) (lf 16845537300) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 103364025614356) (lf 2023603) (lf 2023603))) (node (node (lf 10182981059645284720644) (lf 126452897726542) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638307581975) (lf 9298140897932261146678) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350171) (lf 1130512369261789222) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 990882084149297184) (lf 3383707) (lf 3383707))) (node (node (lf 14966841495) (lf 138553498501125) (lf 14966841495) (lf 14966841495)) (node (lf 1556656) (lf 1144040757645852750) (lf 1556656) (lf 1556656)) (node (lf 128108608413863) (lf 1044959922616074328) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309881) (lf 8117360117232259432486) (lf 3309881) (lf 3309881)))) (node (node (node (lf 172037) (lf 783720902088310828) (lf 8191327250706466537534) (lf 172037)) (node (lf 368683) (lf 9372080991117006307372) (lf 368683) (lf 368683)) (node (lf 114912724082885) (lf 9298276037806919712880) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177901) (lf 6936723447322287325198) (lf 16175177901) (lf 16175177901))) (node (node (lf 11610988683) (lf 1135006070465789957) (lf 11610988683) (lf 11610988683)) (node (lf 8781442908838841073806) (lf 1008923976355463220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1540282755513507910) (lf 1044959918186889238) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 696373) (lf 82467130441750) (lf 696373) (lf 696373))) (node (node (lf 1253401) (lf 15033073671) (lf 1253401) (lf 1253401)) (node (lf 66524279136297) (lf 963882476215369804) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218701) (lf 15235153968) (lf 139103322218701) (lf 139103322218701)) (node (lf 3195157) (lf 990895278289027104) (lf 3195157) (lf 3195157))) (node (node (lf 1306066984232058915) (lf 1144039658738401380) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 97926681115943860034904068) (lf 126458870415444) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454227529) (lf 6493920523659648335884) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342663) (lf 8117459196424061763622) (lf 3342663) (lf 3342663)))) (node (node (node (lf 139271) (lf 1026915282100977708) (lf 122058944790596) (lf 139271)) (node (lf 59927477723149) (lf 1116988373153202222) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535523139655) (lf 1022439170599796748) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523735087) (lf 107761669537806) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473615) (lf 1135007170581987382) (lf 3288473615) (lf 3288473615)) (node (lf 11879686313) (lf 9371972909123995729972) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061571270) (lf 15234170912) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712122584) (lf 7674701301061115166742) (lf 16712122584) (lf 16712122584))) (node (node (lf 6107127819) (lf 138547525812308) (lf 6107127819) (lf 6107127819)) (node (lf 8389107765) (lf 1026943874033811532) (lf 8389107765) (lf 8389107765)) (node (lf 17114587355) (lf 1022424880169648188) (lf 17114587355) (lf 17114587355)) (node (lf 3244321) (lf 999920069864292384) (lf 3244321) (lf 3244321))) (node (node (lf 125906229436579) (lf 1144050653720461432) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 1144046255204073556) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136905372803301) (lf 8191093036038052151308) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227993) (lf 107763951239216) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1384583) (lf 95666572001326) (lf 8191345279398627213400) (lf 1384583)) (node (lf 8707709976289488486564) (lf 8486529190285791756334) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901283135817486237712) (lf 1044959917650018318) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192074449) (lf 81367618813972) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1543675923) (lf 1117004866834595916) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 1116992771199713334) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043081) (lf 1022420480512458788) (lf 136903762043081) (lf 136903762043081)) (node (lf 210015244632126) (lf 8117315074638915878938) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 14832279693) (lf 1144031962157006934) (lf 14832279693) (lf 14832279693)) (node (lf 8523341871) (lf 131948912214094) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 1044959921273897028) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 8191201135623248773156) (lf 3391789) (lf 3391789))) (node (node (lf 88859811120682653817520134) (lf 9150395803058917769260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352521) (lf 1135030266030424154) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 104463000387596) (lf 909355) (lf 909355)) (node (lf 3309929) (lf 12751192120) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 108864268189756) (lf 1138823)) (node (lf 7046766629) (lf 9371909854331165917228) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 9298194966416557129828) (lf 14698504387) (lf 14698504387)) (node (lf 8389533805) (lf 8117261024846317568014) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624254603) (lf 963869285364187188) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 98961684283444) (lf 97318524477583) (lf 97318524477583)) (node (lf 981902380672499858) (lf 1022408384944848918) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1859763) (lf 8560181044298291658772) (lf 1859763) (lf 1859763))) (node (node (lf 810731505810817156) (lf 136348502523982) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642742935) (lf 8486529194683838267446) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224362949183415074970) (lf 1022439172344627238) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 891803990382395424) (lf 3260681) (lf 3260681))) (node (node (lf 122058542629014) (lf 1035953265466703877) (lf 122058542629014) (lf 122058542629014)) (node (lf 13356277955) (lf 1144052852273938510) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 16846127196) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506491) (lf 990883183661088806) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1220741) (lf 819749699241558060) (lf 122058542137406) (lf 1220741)) (node (lf 11611234467) (lf 9371756733043346669614) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323589) (lf 1022398488668962828) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 6936768483318561112078) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758734477) (lf 918834388602028086) (lf 13758734477) (lf 13758734477)) (node (lf 1450033) (lf 1008926175378751540) (lf 1450033) (lf 1450033)) (node (lf 122610110882003) (lf 1022408385213284378) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130743) (lf 6936714444521079078934) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972893719) (lf 125351037140999) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289750364184) (lf 1080976068271833164) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1135030266232520908) (lf 124807723647032) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3326229) (lf 891820483057057824) (lf 3326229) (lf 3326229))) (node (node (lf 11476983971) (lf 1117019160485757030) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 139653010145364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642281) (lf 81373255860236) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440975) (lf 118758396592166) (lf 3440975) (lf 3440975)))) (node (node (node (lf 139269) (lf 1135001672419213317) (lf 114362497499206) (lf 139269)) (node (lf 97318390292645) (lf 123156979941422) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523106831) (lf 16845471756) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194287) (lf 114358739402766) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957261) (lf 112159112151116) (lf 5435957261) (lf 5435957261)) (node (lf 16174686377) (lf 9150666023434607001652) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061472918) (lf 124807857881120) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089211) (lf 8117459187627968741398) (lf 2089211) (lf 2089211))) (node (node (lf 1794203) (lf 981902375437156438) (lf 1794203) (lf 1794203)) (node (lf 1548469) (lf 8855464088253328293964) (lf 1548469) (lf 1548469)) (node (lf 123710025212113) (lf 1022439173821022268) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506467) (lf 6936723459416915230756) (lf 3506467) (lf 3506467))) (node (node (lf 6641602578041397330052) (lf 1144052852877934716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035937878814244998) (lf 1008926177660452950) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835899561) (lf 91268860657676) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440987) (lf 8117504237917893689392) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384581) (lf 1026916381478387758) (lf 127558113624156) (lf 1384581)) (node (lf 8707709976289488437388) (lf 9371981913024715604014) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178579145) (lf 1022407285298987028) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856689) (lf 6936714443421567451156) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403094675) (lf 5637783557) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 981884780365381686) (lf 103915996995733) (lf 103915996995733)) (node (lf 1117015867454570696) (lf 1022431475628900388) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1148555360443678942) (lf 990876586591322138) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 120956615032972) (lf 1026940570734198874) (lf 120956615032972) (lf 120956615032972)) (node (lf 17114325175) (lf 123159664312398) (lf 17114325175) (lf 17114325175)) (node (lf 1062977070778040516) (lf 1022435875957178438) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3408175) (lf 107763145932836) (lf 3408175) (lf 3408175))) (node (node (lf 100617059360931) (lf 9297978762848117375020) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027399367) (lf 9298194960918998990938) (lf 14027399367) (lf 14027399367)) (node (lf 1941731) (lf 108861046964236) (lf 1941731) (lf 1941731)) (node (lf 3506539) (lf 13288128568) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 14496235576) (lf 548869)) (node (lf 8486285992611741450374) (lf 94563637772332) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 1035953273654001764) (lf 15638012101) (lf 15638012101)) (node (lf 2056431) (lf 120955675049996) (lf 2056431) (lf 2056431))) (node (node (lf 1384601) (lf 1116988374025961518) (lf 1384601) (lf 1384601)) (node (lf 61026184060943) (lf 9372080992216517935150) (lf 61026184060943) (lf 61026184060943)) (node (lf 1080987069898653896) (lf 1022431474555158548) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8892402629997261095088) (lf 7305703368091958116372) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161207443) (lf 119855693643854) (lf 14161207443) (lf 14161207443)) (node (lf 99517749035156) (lf 1144014369366638646) (lf 99517749035156) (lf 99517749035156)) (node (lf 1117015867454455960) (lf 15235055652) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3162371) (lf 108861986488346) (lf 3162371) (lf 3162371))) (node (node (lf 12819062935) (lf 1135026961925505114) (lf 12819062935) (lf 12819062935)) (node (lf 140200551833775) (lf 1117012562409111630) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892455) (lf 16845946950) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 118758262374436) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335435) (lf 3539327) (lf 8191345264005464424508) (lf 1335435)) (node (lf 11879653543) (lf 1135030262943416364) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140421) (lf 9372063007504822370404) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693613) (lf 999877188910317582) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624369291) (lf 1026919680147488820) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 981883680853753908) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820693) (lf 1022425977131155478) (lf 6241820693) (lf 6241820693)) (node (lf 991317) (lf 8191345242015231868948) (lf 991317) (lf 991317))) (node (node (lf 10256777044238889312262) (lf 139647037456462) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1107989974220161174) (lf 9298276005921082507318) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725718605901) (lf 124806381371440) (lf 68725718605901) (lf 68725718605901)) (node (lf 3244301) (lf 990888681219162144) (lf 3244301) (lf 3244301))) (node (node (lf 158331889188880) (lf 1117018060839911524) (lf 158331889188880) (lf 158331889188880)) (node (lf 14161633475) (lf 1026940568519524436) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 6493893502061884063756) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227973) (lf 8191201136722760400934) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 94566926155820) (lf 108864805060676) (lf 188423)) (node (lf 1417261) (lf 918829987132964910) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1022408384273760268) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523751535) (lf 999877188910514190) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961593089371192508422) (lf 963870384875814966) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11216124826914795094032) (lf 1117015864970772532) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881943) (lf 1022438072027676698) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781943) (lf 96767089967126) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972959257) (lf 131950455947348) (lf 5972959257) (lf 5972959257)) (node (lf 4093992987) (lf 9298122895628379537484) (lf 4093992987) (lf 4093992987)) (node (lf 69825364418639) (lf 124809334456376) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293463) (lf 13153894432) (lf 3293463) (lf 3293463))) (node (node (lf 55528357437477) (lf 1144040758250029158) (lf 55528357437477) (lf 55528357437477)) (node (lf 47834058006599) (lf 1144039658134208596) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835916005) (lf 792710503452639244) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260753) (lf 990888681219227696) (lf 3260753) (lf 3260753)))) (node (node (node (lf 335889) (lf 810743599364210734) (lf 122059079008326) (lf 335889)) (node (lf 130304007577765) (lf 9298122879135705120814) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 1022420479036063758) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 127552879132686) (lf 1974385) (lf 1974385))) (node (node (lf 11879456911) (lf 963882479503720524) (lf 11879456911) (lf 11879456911)) (node (lf 12148170899) (lf 918834385179476022) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882121) (lf 138003608223776) (lf 66526426882121) (lf 66526426882121)) (node (lf 139105000063196) (lf 8191345243114743496726) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 10403094669) (lf 1026938371845161046) (lf 10403094669) (lf 10403094669)) (node (lf 12685058221) (lf 9298194953222417596492) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095056) (lf 1022431477373730878) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309861) (lf 8117360116132747804708) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 810742496161595436) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1144037465016746070) (lf 4899528773) (lf 4899528773)) (node (lf 8855486620552901755048) (lf 936825693676175372) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162463) (lf 122057602613296) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 286731) (lf 3449251) (lf 14898937912) (lf 286731)) (node (lf 1384489) (lf 1026915279752036396) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1144039664711090276) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 8191020979543525720078) (lf 1859755) (lf 1859755))) (node (node (lf 1138699) (lf 1135002772669693998) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 9297978767246163886132) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1080987069898621072) (lf 1130525562193559572) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2056439) (lf 990873288056438804) (lf 2056439) (lf 2056439))) (node (node (lf 10182836929063844724740) (lf 125353251864654) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 1008926175512969270) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558297154291458122) (lf 1022420480646676518) (lf 1558297154291458122) (lf 1558297154291458122)) (node (lf 3416479) (lf 120956614574106) (lf 3416479) (lf 3416479))) (node (node (lf 14966841499) (lf 125359359058020) (lf 14966841499) (lf 14966841499)) (node (lf 12752224432) (lf 138553498501198) (lf 12752224432) (lf 12752224432)) (node (lf 1612349146650951718) (lf 16846028880) (lf 1612349146650951718) (lf 1612349146650951718)) (node (lf 3211577) (lf 127554355527716) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597603) (lf 9060384773) (lf 107764890763326) (lf 1597603)) (node (lf 15637815465) (lf 9298239971626505338924) (lf 15637815465) (lf 15637815465)) (node (lf 51132458639373) (lf 9298276032309361573990) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177957) (lf 8191093037137563779086) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887797105876965343236) (lf 1080962875541815348) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131404458745999) (lf 1116991671688134708) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232775720983) (lf 1022438071759241238) (lf 52232775720983) (lf 52232775720983)) (node (lf 1024053) (lf 7674539171474529533974) (lf 1024053) (lf 1024053))) (node (node (lf 14429642899) (lf 119855693643860) (lf 14429642899) (lf 14429642899)) (node (lf 31339772813353) (lf 981896874993238092) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305051) (lf 1022439173015715888) (lf 15101305051) (lf 15101305051)) (node (lf 3260687) (lf 122052099375136) (lf 3260687) (lf 3260687))) (node (node (lf 158331889188880) (lf 1135032459349426276) (lf 158331889188880) (lf 158331889188880)) (node (lf 55531042086981) (lf 1135026961187029076) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243913) (lf 5682263784414951669772) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162439) (lf 104464745218086) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 123156845395973) (lf 8117540277710028996676) (lf 1237127)) (node (lf 33538393350157) (lf 9298077843139431333934) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898132620) (lf 1022425976460066828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 103363622961166) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 1026920779524898870) (lf 1187857) (lf 1187857)) (node (lf 11879702697) (lf 8855464075059188760628) (lf 11879702697) (lf 11879702697)) (node (lf 118211661586583) (lf 124805575901216) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456473) (lf 10066788374) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563877013) (lf 136348502523988) (lf 14563877013) (lf 14563877013)) (node (lf 172627486654490) (lf 9150566957436944203852) (lf 172627486654490) (lf 172627486654490)) (node (lf 15101321431) (lf 1859640) (lf 15101321431) (lf 15101321431)) (node (lf 3277083) (lf 1044949469739221024) (lf 3277083) (lf 3277083))) (node (node (lf 88255274414891845003001860) (lf 1135043453861691397) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 1144040757645852756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404841) (lf 9395503116) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424599) (lf 8117423173124600873008) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760605869320014184452) (lf 95666571952174) (lf 120960238452816) (lf 79791760605869320014184452)) (node (lf 130303739076749) (lf 1080987067549089838) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434569) (lf 1022435872199081998) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510992432) (lf 7674539170375017906196) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14027202705) (lf 1026932871938015239) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 100061195911222) (lf 1482805) (lf 1482805)) (node (lf 123709622509769) (lf 1022408385884373028) (lf 123709622509769) (lf 123709622509769)) (node (lf 1139548160517701820) (lf 792718200034033690) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14832328845) (lf 1135024762768031830) (lf 14832328845) (lf 14832328845)) (node (lf 1564735) (lf 9372081008709192351820) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 15235268670) (lf 1892579) (lf 1892579)) (node (lf 3260711) (lf 990882084149461028) (lf 3260711) (lf 3260711))) (node (node (lf 56628540203047) (lf 1008905284120641580) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416069) (lf 9372062999808240975958) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 8117414146134136815628) (lf 909421) (lf 909421)) (node (lf 3457383) (lf 12616958008) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 8191237177614407335996) (lf 1138821)) (node (lf 7046766631) (lf 1144008871808499756) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 1144046261780856944) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 6124994650483552600078) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9597722763) (lf 98964972666932) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155307) (lf 9150503893848021368884) (lf 105015240155307) (lf 105015240155307)) (node (lf 14430134419) (lf 1022401787874983958) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 8191210134026410508308) (lf 2056419) (lf 2056419))) (node (node (lf 10268876947) (lf 131950321729614) (lf 10268876947) (lf 10268876947)) (node (lf 1396149973103861798) (lf 1080987068085960758) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 9224371956933029675210) (lf 1022431475763118118) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 999889283538255904) (lf 3178761) (lf 3178761))) (node (node (lf 14966841487) (lf 138553498591356) (lf 14966841487) (lf 14966841487)) (node (lf 1540272) (lf 1135039055815114830) (lf 1540272) (lf 1540272)) (node (lf 131407143297191) (lf 15235481688) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359035) (lf 8560081975002093977638) (lf 3359035) (lf 3359035)))) (node (node (node (lf 303109) (lf 783720902222528556) (lf 118760007204926) (lf 303109)) (node (lf 385067) (lf 810743596075876398) (lf 385067) (lf 385067)) (node (lf 114912724082829) (lf 9372081028500401651824) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484325) (lf 7305658328797149446158) (lf 16980484325) (lf 16980484325))) (node (node (lf 13758472331) (lf 1135006071070359604) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715651726) (lf 9150548929844295155764) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1540282755513507862) (lf 15234940950) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 17114800375) (lf 990874387567869974) (lf 17114800375) (lf 17114800375))) (node (node (lf 1677910037) (lf 15033491540) (lf 1677910037) (lf 1677910037)) (node (lf 66524279119913) (lf 123158993207372) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101305037) (lf 16845766704) (lf 15101305037) (lf 15101305037)) (node (lf 3227925) (lf 999902477677985824) (lf 3227925) (lf 3227925))) (node (node (lf 11208532131) (lf 1080990363332509798) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 131956428636244) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454227497) (lf 7231790286609372577804) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457357) (lf 108862791794726) (lf 3457357) (lf 3457357)))) (node (node (node (lf 204807) (lf 1035922481221517356) (lf 127556503011396) (lf 204807)) (node (lf 90671650296583557193433100) (lf 1135002771931119662) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232238784587) (lf 1130525561656688652) (lf 52232238784587) (lf 52232238784587)) (node (lf 7449731119) (lf 8117459183229922230286) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957263) (lf 1135007170716205110) (lf 5435957263) (lf 5435957263)) (node (lf 11879686289) (lf 8855473082258443518004) (lf 11879686289) (lf 11879686289)) (node (lf 8191327264458147414166) (lf 124807186710560) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905708339416) (lf 8117423158830949711894) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1270064574753816586) (lf 139646433132549) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8389107757) (lf 1135030265090900044) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 1022425979681292348) (lf 17114587351) (lf 17114587351)) (node (lf 3277089) (lf 14764703776) (lf 3277089) (lf 3277089))) (node (node (lf 125905692598437) (lf 1144050653854679160) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 1135043453861691476) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388489) (lf 90169349013516) (lf 132506789388489) (lf 132506789388489)) (node (lf 3277145) (lf 8117459201921619902512) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646727) (lf 963865986829303854) (lf 122060286967896) (lf 1646727)) (node (lf 8707655931444491223180) (lf 9298185929530488422446) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226540187664) (lf 15234875406) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507192074417) (lf 990873288056242196) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1812111379) (lf 1135019265209892940) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 1135007169977630774) (lf 33538661720085) (lf 33538661720085)) (node (lf 136903762043033) (lf 1022421580024102948) (lf 136903762043033) (lf 136903762043033)) (node (lf 210015244501054) (lf 91269800181786) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 14832607381) (lf 123159932780549) (lf 14832607381) (lf 14832607381)) (node (lf 69823216672815) (lf 136347495596110) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731139018789) (lf 15235317828) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457325) (lf 103365099356196) (lf 3457325) (lf 3457325))) (node (node (lf 88859811120685952419553286) (lf 9297969755648862617644) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047094345) (lf 1144037465285181530) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 7305793435686459179020) (lf 614443) (lf 614443)) (node (lf 3359083) (lf 936856480001851448) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 8191291220809935880252) (lf 1204359)) (node (lf 3825606697) (lf 1008926174841880620) (lf 3825606697) (lf 3825606697)) (node (lf 14698504331) (lf 9371981942711529554020) (lf 14698504331) (lf 14698504331)) (node (lf 7584194637) (lf 84671925010446) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403045515) (lf 123157382332421) (lf 10403045515) (lf 10403045515)) (node (lf 131403519221927) (lf 123157382545460) (lf 131403519221927) (lf 131403519221927)) (node (lf 51133264076869) (lf 1130494776001740822) (lf 51133264076869) (lf 51133264076869)) (node (lf 1728691) (lf 108861583835156) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 138546787237893) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 9371972910223507357750) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956382669815962) (lf 1130525563401519142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293449) (lf 990883183660941344) (lf 3293449) (lf 3293449))) (node (node (lf 122058542629006) (lf 1035953267547095140) (lf 122058542629006) (lf 122058542629006)) (node (lf 13624713411) (lf 1117010363385823316) (lf 13624713411) (lf 13624713411)) (node (lf 8781695141208057757862) (lf 15235530846) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522875) (lf 1044926379994841126) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1351813) (lf 918828890909671468) (lf 127556100358206) (lf 1351813)) (node (lf 11611234443) (lf 819750795330633774) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 1022399588180606988) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484269) (lf 7674638246268285353998) (lf 16980484269) (lf 16980484269))) (node (node (lf 7527046280383705464964) (lf 100064618463286) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688749) (lf 9150566944242804670516) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748167) (lf 1022420479841370138) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783975) (lf 90170020102166) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797333) (lf 125353386082388) (lf 2214797333) (lf 2214797333)) (node (lf 94300641405253634983526424) (lf 1117004865827668044) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1826911) (lf 124807857881144) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 936856480001851424) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 1135033558256893957) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 1035953265466703956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807456308923179341512744) (lf 7674521151578461880332) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457359) (lf 8191345251910836518950) (lf 3457359) (lf 3457359)))) (node (node (node (lf 204805) (lf 1135001673023848492) (lf 118760544075846) (lf 204805)) (node (lf 97318390292621) (lf 1080959575597416494) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784527) (lf 1130485979371716622) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718439) (lf 118756785979406) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288604689) (lf 112159246368844) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 9298239976024551850036) (lf 16174686353) (lf 16174686353)) (node (lf 9076798001593970114710) (lf 124808529051680) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056411) (lf 108861718052886) (lf 2056411) (lf 2056411))) (node (node (lf 14698111123) (lf 981902375571374166) (lf 14698111123) (lf 14698111123)) (node (lf 16980091061) (lf 9150611993433217990732) (lf 16980091061) (lf 16980091061)) (node (lf 123710025179345) (lf 1044959920737026108) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178789) (lf 7231871364596804927524) (lf 3178789) (lf 3178789))) (node (node (lf 8412490009117514285188) (lf 6641611587432091074604) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 8412697199984778100822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 7674638245168773726220) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473755) (lf 114361021104176) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646725) (lf 1026916381612605486) (lf 127558247841886) (lf 1646725)) (node (lf 1433647) (lf 9298239972726016966702) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 1022408384810631188) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057660081) (lf 7231862348601457147924) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013707411) (lf 8926167118) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 123157516812342) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008925627905540248) (lf 1022435873675477028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1148555360443678910) (lf 10335223834) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 120958896783508) (lf 1026940570868416602) (lf 120958896783508) (lf 120958896783508)) (node (lf 1564847) (lf 1026938369496236110) (lf 1564847) (lf 1564847)) (node (lf 1062977070778040484) (lf 1022438074980466758) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3457327) (lf 108862657576996) (lf 3457327) (lf 3457327))) (node (node (lf 127005338427555) (lf 9371765739143089799212) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 9298239996915272777818) (lf 14564270279) (lf 14564270279)) (node (lf 2056429) (lf 8191291194421656813580) (lf 2056429) (lf 2056429)) (node (lf 3539307) (lf 990906273405468728) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 999920069864292408) (lf 90119)) (node (lf 8486322021408760414342) (lf 123156845674540) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564335817) (lf 1080989269927788644) (lf 14564335817) (lf 14564335817)) (node (lf 1958091) (lf 122055186694156) (lf 1958091) (lf 1958091))) (node (node (lf 1646745) (lf 1116988374160179246) (lf 1646745) (lf 1646745)) (node (lf 34637770743823) (lf 819754093865517108) (lf 34637770743823) (lf 34637770743823)) (node (lf 1008921229187940496) (lf 1022435872601735188) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1085498367919390896) (lf 7674638249566820237332) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013756563) (lf 119855827861582) (lf 12013756563) (lf 12013756563)) (node (lf 846776247694688404) (lf 1008923976489680950) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1794139) (lf 16845668388) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 114359544709146) (lf 3195139) (lf 3195139))) (node (node (lf 14966546583) (lf 1144034161046044762) (lf 14966546583) (lf 14966546583)) (node (lf 17114325175) (lf 1135026961187029070) (lf 17114325175) (lf 17114325175)) (node (lf 57731273252903) (lf 1022435876628267088) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424567) (lf 8191345250811324891172) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 95666571689989) (lf 120958896275516) (lf 1597579)) (node (lf 15637749927) (lf 1144037462198173740) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 9372081021903331885156) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 9529720846) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 1035926877187244037) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105904783) (lf 123157382594612) (lf 105015105904783) (lf 105015105904783)) (node (lf 12544200349672429617172) (lf 1130512368188047382) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 991285) (lf 120956211920916) (lf 991285) (lf 991285))) (node (node (lf 12282175639) (lf 117653516222469) (lf 12282175639) (lf 12282175639)) (node (lf 1107986125593821334) (lf 9372062982216054931510) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718556749) (lf 1022420481317765168) (lf 68725718556749) (lf 68725718556749)) (node (lf 3162383) (lf 999895880608120864) (lf 3162383) (lf 3162383))) (node (node (lf 19327623192) (lf 1117018059967332359) (lf 19327623192) (lf 19327623192)) (node (lf 8338874188302428700867) (lf 1035947767908483156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 7674485122781442850828) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260741) (lf 103365233573926) (lf 3260741) (lf 3260741)))) (node (node (node (lf 319495) (lf 94567060373548) (lf 8191291225207982391364) (lf 319495)) (node (lf 33538124898317) (lf 8043699246124900122670) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898132676) (lf 124803965452300) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211023) (lf 1044913185855307790) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593105863934074886) (lf 981884783385329718) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11216124826914660876304) (lf 1135030263480287284) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804250415303) (lf 1044959918455324698) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 936831191234314262) (lf 16577650871) (lf 16577650871))) (node (node (lf 5973155865) (lf 136347495596037) (lf 5973155865) (lf 5973155865)) (node (lf 172627486801962) (lf 1008926176989364300) (lf 172627486801962) (lf 172627486801962)) (node (lf 1576312102422495310) (lf 124809468690488) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3326231) (lf 1044943972181000224) (lf 3326231) (lf 3326231))) (node (node (lf 55528894341157) (lf 1135039056419192944) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 1080990361923141716) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608659625) (lf 882782497342226444) (lf 128108608659625) (lf 128108608659625)) (node (lf 3342673) (lf 1044931877552980016) (lf 3342673) (lf 3342673)))) (node (node (node (lf 598033) (lf 819750798753185838) (lf 127556637229126) (lf 598033)) (node (lf 103915728511117) (lf 9371909855430677545006) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523156041) (lf 1022425976594284558) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856716849) (lf 675621310113693716) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940559) (lf 981896878013235276) (lf 14026940559) (lf 14026940559)) (node (lf 12282388643) (lf 8043699250522946633782) (lf 12282388643) (lf 12282388643)) (node (lf 12691760790363645214744) (lf 127558583386144) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 139105000063164) (lf 120956346138646) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 12684845205) (lf 1035945571099918422) (lf 12684845205) (lf 12684845205)) (node (lf 139100905971885) (lf 9150666036628746534988) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709958062288) (lf 1130524465500487742) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162407) (lf 8560081973902582349860) (lf 3162407) (lf 3162407))) (node (node (lf 30239321546787) (lf 810742496564248620) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436416071) (lf 9298185951520720978006) (lf 5436416071) (lf 5436416071)) (node (lf 9150634525732254580904) (lf 990868890009927692) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3318163) (lf 127555160834096) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3187075) (lf 15570108472) (lf 548875)) (node (lf 2751782949) (lf 1080958476085788716) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 1080990369439416422) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 8559955861018387841038) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 1144009971924451374) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 9371765743541136310324) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8855446076609772716176) (lf 1044959918052671508) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023651) (lf 9932570644) (lf 2023651) (lf 2023651))) (node (node (lf 10182981044251920580612) (lf 125353386082382) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638441930775) (lf 8486484158687564480566) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558296054712582170) (lf 1022421580158320678) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3514795) (lf 127553684439066) (lf 3514795) (lf 3514795))) (node (node (lf 12819030159) (lf 126458870685798) (lf 12819030159) (lf 12819030159)) (node (lf 1556668) (lf 139653010145358) (lf 1556668) (lf 1556668)) (node (lf 131407277777095) (lf 1022438076188426328) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227961) (lf 792724797640802342) (lf 3227961) (lf 3227961)))) (node (node (node (lf 7158066364012550996100) (lf 136348502523909) (lf 108864402407486) (lf 7158066364012550996100)) (node (lf 1400875) (lf 9298276000423524368428) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 9372063008604333998182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980517101) (lf 8560027918612425900046) (lf 16980517101) (lf 16980517101))) (node (node (lf 81000834017446539126980612) (lf 1080962875676033076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010555477762724118670) (lf 1135006070466052148) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106488855) (lf 1022439171270885398) (lf 48934106488855) (lf 48934106488855)) (node (lf 827477) (lf 8117261029244364079126) (lf 827477) (lf 827477))) (node (node (lf 14429905047) (lf 119855827861588) (lf 14429905047) (lf 14429905047)) (node (lf 31339772813337) (lf 123158993158220) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832853197) (lf 1130525564072607792) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 127550328602656) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 1135032459483644004) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 1144034160575987796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243881) (lf 666609712812425228) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227975) (lf 7305793449980110340134) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368199) (lf 123156846125100) (lf 8191345268403510935620) (lf 1368199)) (node (lf 33538124849165) (lf 95663149400110) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854107422429315212) (lf 1022431474018287628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 8117423154432903200782) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973581) (lf 1035927978913873974) (lf 1140973581) (lf 1140973581)) (node (lf 11879702673) (lf 9150611980239078457396) (lf 11879702673) (lf 11879702673)) (node (lf 122609976533143) (lf 124805710135328) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905708339416) (lf 8117414151631694954518) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 118757524684948) (lf 138546787287045) (lf 118757524684948) (lf 118757524684948)) (node (lf 1548349) (lf 9298140910026889052236) (lf 1548349) (lf 1548349)) (node (lf 17114603743) (lf 2056248) (lf 17114603743) (lf 17114603743)) (node (lf 3178785) (lf 13959299104) (lf 3178785) (lf 3178785))) (node (node (lf 99517145063587) (lf 1135043454465704056) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217785703672605851654) (lf 1117024657037197396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 7231862344203410636812) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473751) (lf 104465416306736) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1187975) (lf 95663149137925) (lf 122059750096976) (lf 1187975)) (node (lf 130304812884109) (lf 1135030263077634094) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843418185) (lf 1022439170734014478) (lf 62127843418185) (lf 62127843418185)) (node (lf 111225344864161882050265136) (lf 84672327663636) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 936845489248256140) (lf 1035940073407561804) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 33538930286629) (lf 123157516763190) (lf 33538930286629) (lf 33538930286629)) (node (lf 136904298930391) (lf 1022413883442593828) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089087) (lf 10335027226) (lf 2089087) (lf 2089087))) (node (node (lf 14832607387) (lf 1135024762902249558) (lf 14832607387) (lf 14832607387)) (node (lf 4228309039) (lf 117653516222542) (lf 4228309039) (lf 4228309039)) (node (lf 1859779) (lf 16845881406) (lf 1859779) (lf 1859779)) (node (lf 3309863) (lf 1044925280483213348) (lf 3309863) (lf 3309863))) (node (node (lf 88858040197222780681601030) (lf 8412526040109193527340) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286981) (lf 9372081014206750490710) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 8191201122429109239820) (lf 892971) (lf 892971)) (node (lf 3178857) (lf 936853181466918968) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 107764756545596) (lf 1335429)) (node (lf 3288670245) (lf 1008923975818592300) (lf 3288670245) (lf 3288670245)) (node (lf 14698520779) (lf 1135043460572610680) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 8117243010447808053262) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 98961684070407) (lf 10403029131) (lf 10403029131)) (node (lf 97318524510351) (lf 9298077846437966217268) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698569923) (lf 124804636344342) (lf 14698569923) (lf 14698569923)) (node (lf 2056371) (lf 104463537258516) (lf 2056371) (lf 2056371))) (node (node (lf 12147925139) (lf 131950455947342) (lf 12147925139) (lf 12147925139)) (node (lf 105015642841255) (lf 1135030263614505014) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029675162) (lf 1022435873809694758) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 1044925280483049504) (lf 3211529) (lf 3211529))) (node (node (lf 104463940632718) (lf 139653010202750) (lf 104463940632718) (lf 104463940632718)) (node (lf 1597507) (lf 1135043453861691470) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 1044959922884509788) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391803) (lf 96768163708966) (lf 3391803) (lf 3391803)))) (node (node (node (lf 565253) (lf 810742499852582956) (lf 8191345265104976052286) (lf 565253)) (node (lf 352267) (lf 1008905284254859310) (lf 352267) (lf 352267)) (node (lf 112713566560397) (lf 9372081032898448162936) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 8117315068041846112270) (lf 15906676941) (lf 15906676941))) (node (node (lf 11611021453) (lf 1144013269854748677) (lf 11611021453) (lf 11611021453)) (node (lf 8781505959783715618958) (lf 9298122882434240004148) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12617996333166656798742) (lf 16845553686) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 16712130791) (lf 999881586956828694) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797335) (lf 125351037140997) (lf 2214797335) (lf 2214797335)) (node (lf 11511025036863824265240) (lf 1026932871938080844) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16980386013) (lf 124807186710584) (lf 16980386013) (lf 16980386013)) (node (lf 3277077) (lf 12616957984) (lf 3277077) (lf 3277077))) (node (node (lf 11476967587) (lf 1080990363466727526) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 136354475212884) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738633) (lf 8117234002149041668108) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490125) (lf 8117504232420335550502) (lf 3490125) (lf 3490125)))) (node (node (node (lf 335879) (lf 1035922481355735084) (lf 8117504250012521594950) (lf 335879)) (node (lf 90673421238059478307651596) (lf 1144009971320078382) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523139599) (lf 1044959917515800588) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175194343) (lf 108861181181966) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731789) (lf 1144014369836744758) (lf 2214731789) (lf 2214731789)) (node (lf 16174686381) (lf 9150620987438333214772) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571222) (lf 124807320944672) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712007896) (lf 104463671476246) (lf 16712007896) (lf 16712007896))) (node (node (lf 1269907) (lf 139646903238740) (lf 1269907) (lf 1269907)) (node (lf 68723570810925) (lf 1144037464345657420) (lf 68723570810925) (lf 68723570810925)) (node (lf 1144037465621479638) (lf 1022431477239513148) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3293473) (lf 14898937888) (lf 3293473) (lf 3293473))) (node (node (lf 125906229469349) (lf 1144052852273938437) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044291) (lf 1144050653250650196) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789388457) (lf 6936723446222775697420) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342681) (lf 8560181059691454447664) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1187973) (lf 981880385338818606) (lf 8560289170271767347292) (lf 1187973)) (node (lf 8707709976289488486540) (lf 9371972905825460846638) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716465226405969936) (lf 16845488142) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507191877809) (lf 999880487445200916) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812127763) (lf 1135019265344110668) (lf 1812127763) (lf 1812127763)) (node (lf 3557072917) (lf 1144014369366589494) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930377) (lf 1022424878559035428) (lf 136904298930377) (lf 136904298930377)) (node (lf 1720444884026638398) (lf 8117360110635189665818) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14832607373) (lf 123159932780551) (lf 14832607373) (lf 14832607373)) (node (lf 12819292335) (lf 138546787287118) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 16845930564) (lf 7315693637) (lf 7315693637)) (node (lf 3522861) (lf 7674701308757696561188) (lf 3522861) (lf 3522861))) (node (node (lf 127005338443943) (lf 9371756731943835041836) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047159881) (lf 8486529214475047567450) (lf 7047159881) (lf 7047159881)) (node (lf 1630363545496010794) (lf 8191237151226128269324) (lf 1630363545496010794) (lf 1630363545496010794)) (node (lf 3391851) (lf 990899676335603768) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 114361826410556) (lf 1335431)) (node (lf 7046832169) (lf 9298140892434703007788) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 9298240002412830916708) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 792711602964267022) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476787339) (lf 123157382996020) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155279) (lf 1116991671688085556) (lf 105015240155279) (lf 105015240155279)) (node (lf 51133264076821) (lf 1130500273559961622) (lf 51133264076821) (lf 51133264076821)) (node (lf 1126035161941164210) (lf 8117504222524730900500) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10256632912558071889926) (lf 138547391594574) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135801968320663) (lf 9298194941127789690934) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 1044959919260631078) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 999890383049900064) (lf 3326217) (lf 3326217))) (node (node (lf 122058542596238) (lf 1035953267681312868) (lf 122058542596238) (lf 122058542596238)) (node (lf 14161584323) (lf 1135024762163740756) (lf 14161584323) (lf 14161584323)) (node (lf 9076843046387410583718) (lf 16846143582) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3350935) (lf 11140530214) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1613957) (lf 918828891043889196) (lf 7674737355146901635140) (lf 1613957)) (node (lf 11745452195) (lf 1008906383766503470) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 1022401787203895308) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906480301) (lf 8117360104038119899150) (lf 15906480301) (lf 15906480301))) (node (node (lf 1171471) (lf 100061195714565) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 9298140896832749518900) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441748119) (lf 1022425977399590938) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783959) (lf 7674593214670058078230) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410069) (lf 126450682986501) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289750265880) (lf 1135019264605585484) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 52232909938767) (lf 138001997414456) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211543) (lf 972885277557686304) (lf 3211543) (lf 3211543))) (node (node (lf 8338730055520019054755) (lf 1135033558861054054) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 1080989262411497556) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807751456828358694338600) (lf 82472767504396) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178833) (lf 120957419880486) (lf 3178833) (lf 3178833)))) (node (node (node (lf 335877) (lf 1135001673158066220) (lf 8191345269503022563398) (lf 335877)) (node (lf 103915460059277) (lf 1116988373153251374) (lf 103915460059277) (lf 103915460059277)) (node (lf 43435743043599) (lf 124804099473422) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 8191345238716696985614) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436088337) (lf 112155823800325) (lf 5436088337) (lf 5436088337)) (node (lf 8855234388183685070992) (lf 9298276004821570879540) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1777753) (lf 124809065988128) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 8117504223624242528278) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 123159664713814) (lf 14698111115) (lf 14698111115)) (node (lf 1548461) (lf 9298185946023162839116) (lf 1548461) (lf 1548461)) (node (lf 123709890961617) (lf 15235252284) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195173) (lf 91270471270436) (lf 3195173) (lf 3195173))) (node (node (lf 8412526037914533249156) (lf 9150368781461153497132) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575462789254) (lf 9150566962934502342742) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136905372803241) (lf 8117360102938608271372) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490139) (lf 118759067680816) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1253521) (lf 1035923580867362862) (lf 1253521) (lf 1253521)) (node (lf 34637904994343) (lf 9372026949020989390894) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178579089) (lf 124804502323220) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 8117306064141126238228) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161191059) (lf 9060384846) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 1080963973643927606) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454570648) (lf 1022438072698765348) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1148555360443547838) (lf 8117414153830718210074) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 120958896783500) (lf 1035947770123173978) (lf 120958896783500) (lf 120958896783500)) (node (lf 17114325167) (lf 1117010363385823310) (lf 17114325167) (lf 17114325167)) (node (lf 8707908163813707907236) (lf 1022439174492110918) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522863) (lf 8117504231320823922724) (lf 3522863) (lf 3522863))) (node (node (lf 127005875298467) (lf 918828887621337132) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012103) (lf 9298276025712291807322) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 114358605185036) (lf 1941707) (lf 1941707)) (node (lf 3285391) (lf 999913472794427448) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p32033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27bc4298ad1a22a0e524f7c2d7072922964528ad111460d54045911513de02dc13b49b38fb21a5c346898b0ba635843698d4f029a0c0c64982f115a20e541aa82d713dd262e34686d08fb31a3436886d316be1f6430289b317ba262c6b386869ad30f2c4874d678d1a1b4c36885df0bba359a5a9c72310221cfa4c5c5dd0bbe2d4c6cd855f13152d4e36e8d6922c9262e5a9898a9ad31b742918b5312f52f764d9868d0da217242ee86d316be01c427c84f5029632dc36e86db0aae0f7c6cf8d8516fa12c45ee49b38db62d7c34686d10bbe17743698c0d0db626cc4d8860509f244f488a84830d0d25ee4be897b01152df62a0854316f9359e1c48d6709f21aac5d84d6785ba359c4c5c98b131a022a6b3c6dd22d635a41b984ef22d2148c6b3854112ca258488a516b92fa25ec88a5169927a24e488a4d6985a221f443d91149acf35a42ac8d668eaf1e140d687e70ead459e3af871696a71b7436d847f09062e246068b53224e2fc238dc71b021e1ffc39b50e580da43943ea5165974a2ec4292847d166d457e03684770e32202c3e142d985b2022a3b0c80b0ec144f64d889b301152d7e3468a758ba61b423f6c0e701151f6689e86050db6309c36e8bf914ea1a3436986d10b46177c2ee85c918361f641c486868fb32e4432589af135a150c20986f91042207440388170fda1f648aa8be709ea022c5e1847f221e2d7a8aec52117854506410881b22a944f636d8c271ade29d61b6837314ea0b441c9512b8a862e0288ac2dd05b6022a889c49107460f62882d1570a36185424c8497047a43de11d802ea10b1b6c35e865d0df91f3640687cc8feb1fd456f8635158b2b3c3578aac8f73191c23485f70f72118a55ec6450a8244aa55ac0ed011527ce3d0879c8feb1fd44f9863922252a7e1648390952b1e2440dc8070fd9204e2a790848feb1fd440d881322ba445454a8525158a2af42a4915e903317dc87b87988feb0d543ca87f5157a441457088192282154489e8a9f156945063fa8abd158a17fc2fe815b228145861b88346a20b08cc2a991608feb1e5411983550bfa17e43fa8ae1220a1c041b68346a20b153c56247f5846644f43fa8617220a17da8b1c7c308e92a7e3da8a9ea2c317fc2fe85f906960d1c0a8836d0a3a1a44381515f8bfe17f428f815b0a31457630b86e30d520d54567863913e5456e1e58d82a2b3192c37851578c161a6428d5155879616228a9c62f0dcd4546202808aa29f1d3c3a4c80f0e9145363aa914ba1ca01b23fbc7530f1f202c3c747b98fee205c3dc47938fce1e4a389c7130ee145263188680a28f196c34351458ff217da8a1c6590df545062968518a067127c81948158d562ab2386c70d102944fe2348670a21b1044886513d8ca22a7a89dc63f017609da89cc6510ded44de32c870089ff191437844fb89f6021c27f44db8d8e04bc19544d589b61a4426a51358ca60dd437951338c961bca898c3850df944be11382230af944b62b68571040944ae84486f0a2531c4c3fa85f68fbf15342b3477b8bee0a343fb88170ef51c3e38787dea24f1494892c54308261944378912389161432890c8170fb1447e20e841b005d447620c8415005d446e378848b89161f6288cd103103d445e2b78571005d445631d863715be444e3548acea22312442a8851c8f6b151437846ed900e1ed2299c5330dd943fe84188008ef3187c87f866d0ef2206c400510f8a421432886c81d0e1a1f64292850ca217191437951098c6e1852883c6c7025e0c92882c413153d1dfe34e84dc8e231c443bf5103901a1faa880c235051943fe11882bd0519421e84385f6a1fb0f2c2c650fb8fda201c3e750ed8df243b414650f98bee1f7487bc8070ff143d61af8272a1e702ec13c50f1846a0d32877c4910d8e154409784dc8efb201c3be50ed8efa201c41050eb81f2046a874c6bb0da9439e19f806d0f2243963ff871a8b230e6c1ed429d809e164414e8204a1c700f411181b503bd438602782250532080a86fc13d01ea04340d390dd8e66436e4088750a1b3124428b50d781ae068a86ac0ff01fa1a7a869c2e1064942063629080a1a30fec24450c38b260ffc86145958ada165430a50cf836a0772866c051219d424e1aa90929e9b013c11c823b04093d1e112822304e53d0e8668f4307da3d3279dcf3b1e8e0f947a14f3b87d60fc479d50cf87420f62866c3f507e23cf283fd07f07be432e1fc83fb088d430e02790c2a193087419b50c7801a000410c81c8a18b20443c050c3840e00b41ee50c187f6123285fc05107fe022a85ecf590cd23d3a3afc8110ebd42ee111804f036a081a85cc299216f013c11282088f5b203c3d650b58db61ad4859c66106fe1bf2858c6d90c6a1b9a857c6d90a6e0d8c37450ad86ee0e3a3fdc40901151ede03f84fc82c71edc2fb870f0ff505860b08163005d42ae1a690a9a1221bca853c127033d122e386881c890b1214041848aa14b04bc26b50a3817e0672850c56b0af5427e3a0880b0e55427636e84170a35426e097819aa133194437846ed8c761bb284bc4030d9d42561da802ea1270d243cbc7970e1a207437a5091903a423e40b8796a11b194c118908b8de642262fb881d210f205c3fb50858db60e04380508390362062840c56d0cbe08042d0507f87420f822f1c6c10e0517862f080890bc5) (ReplayFast.packedGroup 6 0x1b9a372c6d90dc9467e01e919e8af718b42bd51578dba455a896c04f2259092612682491ba9471e1e590668e0b1c1400951c586b60e528e1c0a10c2947060f685ab1f8546fe7f38fdf0d963f228dec3dd0ade0e8c34f51bb8d3e04248dc44958926125401751b98c1a182c0539116a36f0c8c0c98326a36b06040be8097017946ce325858aa3631a3c36751af8096013c15951ad80a21352852c54d214946ae5c6854517c5461e8c39054a3531ae436951a7825213d435c84d509ae0fec1d183daa34b2e342a18bf2a34715a4689c4f71a2546860a586d29e2b1aec2ef86d09cef3c5473b82f31e59467e039801f03bd467635d917d824e0c923cec79d0f4245f28b4c37707251e5601d803d22d21e5241cc83906de20ca8b3c64f2339431642a88391066193c0f682352189260e35d89828f2b1e548b3519d83da162a8cdc2d704f51e5601f857b0d5a1aa445147138e261e528c9c56d2325466635a898a8eeb201c3ba519785e63fb28cac235068d464e2e486b710a5464615d828ca31f071c7ba518d8b92462e32b86828f7b201c3de51898a821bc28c3cfb10b0e41128c2c03b007a0c128c1c2eb0d3d460611a836f068d45f64129132a2f71ac445a516b807600f48b45167807600f48b388b522d30d6c1845167807e15ec35889aca18b162c6b383469aef1df43cc4d6f807600f417083049a93083c68f4c5d98ba01b2658c06d18ba02c24c5c6590df9260e1bc832290c30de41c948538cae166a425c6b909de1b3a420c65b05a21a0a3fcc6bb0da115ee2b5857a8fd7207484783468fb31fac40687ba8af7174c2bd4611a07a40b42ba8f788c0b214c01c803d007e262c3ec86db0c22183c302867f04ea1fe4227851f1082352443048418dba3524420912510951fe62e486dd0db632c431186a9130627644df885d082208cc32585f70ff2201c3ee891f12a2150c8874d49807200f4683cd351a0e092c62d4cb18d5223d2302c853007200fc4c585c90fb21b7436d860f0c0a1a1c22586a9130627644df88f50c960b5c168862308222174445823306e617dc3fc880710421be42a1891e8e4f010c407872701892f6e3aa81aa8e33202c38c806c8eb31f1c0d2879f0eb125ce03691670391214e4c589731962181434388530dba1b6c34691150da613d427c8bda9a7f0a641024d2f898213240cf4d2b835645ac2744d1d8fa21cf6407873c9a2713e40454cb18b92168c027804d0dba1b6c34b868d0da60c9c6588cb71a260c446a74d13809e348a658c4df11b2231c46788bd0c96150c46584ef118a329e1e590fa936732dc1888d2292e71f644d9898b10a61a344b986d28e371c6c0364c9f834a32768b487408e6720443994c718a4a2d5a391c723218a0b1a634c35313ed318e1f784ea98bb361438b4be58ea606b24b9c5730dba25cc075848308fe0f0429d8d9b1aee316c2168d9f168d25ce33f85df0c2218145f284f90aba13bc8bc90bf009a012c02782b318c625cc64f8cb118ba329c140846110d925ce0258c9d18d225cc6384c9d98c601343468697009e0c9c302861100960acc64e89731a9235bc6974973896225ca64ec04d0d1a1a5c02783270c0a184402582b31a5635bc69f49738dba1b6c48189730a862572631c04f009601346318c9d1a2634742588461120545965d18527168d367e292852316692f965f286050096184402782b3009a1a3434b83271a9e34d465b8c771a4635be188828110cd3396079812097cb1b7436d808b09ea2f6e2ab8d9f0db62f6c5bdcb7b171e14fc5f24b7b8a82150c5bd4bdb8dba1b6c5afcbf5170615145ed49b3931617242ef87d910a618145af89b30d0d31565f98b550a422ee24d9cd6f06fa1a3436986db0dba26cc8bc917d22f6039c045813309ea05348b28c54991b2fcc2a08be298ab039c36e86db0196121c2ab808d012a107c6978ce5191a315406e8033015a45fe0d190dba1b61c8a8bed17914dd45ee34686d31ade1b6c36e89b322f6348c63b82811a6945ee1bc8208a2f313e48bbc483011526ce4c289db136626526b7cd6f22eb0db41c951738c961be23c3c80d0f0d1f4e40587d2a2e31d3c8b7c80f0e4d45b60d2916b8fa645a64058752a2cb1b7436d8c9318062e6c29f8bee96bf1a345af86d29acf206c3cc4b5f96be1b6c6b38c18a2830dbc59450fb896643ec2c44d6790a6262c2ef86db16be276c36e8c030cfe13e4277808b17de2f640748d670ab2367c6c6c53f1735359e36d86dd1806183c2268d9b17bb14845b64b5f931619fc2e485df0b461f642b988530dba183c3328bdd09f213bc6498d671b1a013c4e08b5f0c961be48a089209b1b022c06680e901ca367c2ac844d0782366c6c68c5b18ee35dc0188429011e0fb423b80ad22571f046c2c8110e45359e4b791149927324c2a0912a99272f842a28b8697bb1b745f9898b0b92214c6088bdd09ea052c5f185410c960aec34b868d05ae0b445128a6f04660dcc87681e503da0c9c58b4bdd932a44525afc6970d1a0db41b8837306460b445214ad186e20dcc52149b3804215cc23e855d0abe23dc1dd892112a60eb42a18521209d22961aa8353106d1f663468a750fb1214e34686050bba1a0420386ce8fb326cc3ec868d0da2177c2ee8d6110a60d441a989ef1451214e34b8611114a0c0c01d8853135e2b42429c3550076)) (q (ReplayFast.packedGroup 6 0x4a863cf873aa53f19a483e529d81120204246529b8b4a0ec294cc3eb0e311dfe170926a89b71b1c097877f09b54a5e362865f0402166a94ac43508821852194c219006a011409c914a86430ca43498320a52706c403180650ede1e4c3b281f3067a169c0e6492d91fa150c496526781c6499a948c57907794a3e079810ea51b06e40ef528b8abe13f2944c0f5021d4a1e26783d8a50b1cfc399810ea507002c05652818e3a1d7293fc7650e7149f618881b103e549ee1cd907f0b8a0ef2939c08f24e549e66c28728a49f04349278120a4ef0e6c1dc5273818a49cc394527581ee055409087410e9549ce6c280aca4e3420c379526f8d361a3c19347eb8fd61bca936c22903bd49ae35d8322a2a300fc8a852698af20f02933c09501792ab635786b10d462ab2932c0f7023d498e06980d11e45498604980c4a4bf037c06a8e1e9fa30fcc1f68fd0a4bb0fcc6c44d179af6345c2c38d92a4b7127c08747a38e2e1e8c2e04ae1a4b62b843598bd6a4b71a943538ab0a4b308d4147507f87f241fa92bc1b10391495613181dca4a742841db907ea4a30434927c7330e7d493635d86d2a4970804195524981b611dc89580aea48f18f41b086e6a1db194c87652458bea0d32921c6530ded49061708302a47f1b0433087fea47b0d74373523b85ce081291cc2e1060102c606b80b0a46f13bc8d452358d6a1bfa909c661242548ce05d81d904f548c635b85a0a45f1aac5554a798ca629e2916c6b70da548ae35a86d2a453138c25a522783b215f2912d11922cd2a560f69167152a0c52852c6552149488e2d1859aa44302ec31f921f84720b2413b521d8d421aac5e7521b87ea486606f914da29a068a90bc35b071d485604480850a09484e1bf8702a4231ccc38a520f8c72160a906c07f0a0947f620b91fca41718f41b586eaa413105c297851aa40f074413952058a5615928fdc6b723f5480e2e286cea4031a7c8ffc39f07711bee35e865d0df547f631f80bb089947ee2e291f2a3f33fec2578ecca3e716642cf85f90cbe44bc8f98202a3ef06e40ed51f58d6e171436851f3836a15f28f8c39b07b147be27b85cf0d9d47b67a791eb9e92116c71351e98eb60ec28f3c227040547962508ea8a3c70ebc3cf806ca3c318d437251df9ea23d242578eb8876f18dc1db90a0a3bb18d485051db8da2102c36951d9856a0adc11f8206a3af12cc3e687daa3ab3d647a886cb1e611e1638b87850589474e40e912119c9426684c907ca3a314d42b451b38442084c8d951cf8a6e1ba28e6c63b0dc9472e35a86faa3930d8c374453386c614ca8d3c2cf059a022a380c37f0cc21c028cdc63b0a721b928bcc525228b104428651318452078a887c22d0bc94416209850ca1e70b54169808aa18b1c5c3c282c6a1570d8c37350a78f9a12ca852c2310fc5426680686cb20e941fe1cd83dc9a7f421c3f44ce58822443a41cc839218932c60188cb0902f1b7488247b9881e1ee2408c071234d203e24091788ef30af43bc480d80a241fa405c5432131201e1b890aa900b1b1c85247ff8db644c23fec04519c91fce319919a8fe3013c69f47e78c7e43ca3f2c379214d0436019810c839700d40e541cd806a07320e4c03503910ec601b83b0875f00dc1d740af806202ba055c031015502b601880ac816300c40584123808a048a090c045024104960228124823f011408f411180660442061c0430185031602180c4818f010c06341f1808e07c20f9c04703e507be02381ee822700cc08943b3806e0eca0fac04703e9043e019810e879f01241e743d180920f421e6c04907990f4e02483d28ee7205c3b947098ffe1c223d3c7ff0f4d1db63ff876c8ec71ffc3b147838ffe1e0a396c7ff0e591f163ff87c48f631ffc3d847af90161fc23d2c80b0f491dae405876a8e83202c3a0473590161cd23d0c80b0f5d1dde3d087768fc7201c8a247cb900e20123d5c80d0f951e7e3cf87aa8faf1e7c3eb47c78f3e1f1a3d9c79f0f651e8e3f387f28f0b1f9c3c2476f8fce1dba3b2c7e70ec91c1e40887068ecf20443f1475b90221e8a382c80f0e091c7e40787e48e3b203c3b345f78ffa17da0d9c75b036501b638f806c8e2f1c7403647158e2e01b2385c71500d9004e38580128e131c2400947078e0e004a8ccc6db2331262e36d898a90a715b442946058db21812889c051222544de36d9136a2a71b648a951438db6450a14ec225053944be2b5912ea1d700ec875459180a21642299c6d90a651ed632887b4a2231b7488850d98dba4362867c223219d430e11390c2a1671b6c8594203809e080a102c04f0409081e02782068417013c10543dd80a20f721f0c05107c10f6e02883da87b301441ec43df80a20f7a37fc6db0dfd1bf636d86fc8e031b6c38046fb8db61bea381c6db0e05178e36d85e28413013c10441dd807a077228cc6dd0a31145e36e85168a3b1b7428e45158dba145228dc6dd0a351ba636c86e8837f15c40df43a78ade0e9a065c04b019516862b685a08263013409840bd807202f208dc03b023515f62b5857c8b0315ac2c0459f8ada167a2cec56d0b39166e2b6859a8b3315b42cc41db807a076a0f1c03d03c5077e01e81de83c300f40f043bb807e0eea1dcc03f07710efe01f83be877b00fc1de43c1807e0f022bfc56b0afd160e2b585828dd71b6437546e78db2) (ReplayFast.packedGroup 6 0x77a9d6c3ff07b14eae1cd83f907714ea621e8486a74f100c27e53a581b6109c05653a3812202b29c6c13d27194e0e3e187c10f4236149c193a187ce0f329cfc137273b327c090539b823e0cfc9ccc7930e892d9e09a928516cd4e5e067842708ba49ca9cac08f019e03129c9c5d30c5a1a0a3fbc7f7067d4e3e399938ea7230ff41ec538f8ea206b29c6c0f321b94e2e25883cca71308ac85f53859b0a1d6c9c253878d821bfa9c2c42d075e4e0e00780aca533012494c42eb83720baa9c0c3e708b211c2864c13f05e2432439cc73902254dfe21680aca6fb01148a6537b873a0eea944c0490732478a04dc13d2511026604c809b0c294de6203814b098a13f29bbc57907754dd622e80c4a523101494853738512030a985c22326154dc622d80c4a6df0c6c87051658102022405e802707711c6e019871a9b3f0e642c383ce98ab367c62a4bdd97ba300a62ad16518a9367e6cf8c54a6db0a5c1518614a6d703d425192a0a6d312bc090536781d610d404d80bc84b303d4179810c84ab09542f78258a6cb1c5c9b1c793066d4d8609b80f7193e047a3dbc0830f6d4d7e10781b103994d763d8914b000a0f329adc0dd22994d66246848726af18c42275355813e0a5c06550dd834a437408751f187f247c23fdc0ed0ff54d4e01b83ef22954d46200843907714d3e04980c2a69b12bc6594f479e8e1fc41928206a697050c19d5349813a445a6b9c3ad1ae54d1e026804f24dd4d160ac911698f731ec6788d3705ea31fa635c0d118d54d0e3348cdca68331e40a08cde977b16ac5de533585e204fc086532b826a2d9e079811e959b15b4566932b075a2d9c5b1c5a516c52b362d885a716c20eb45e34acb8ad615b45658acf0b562b326b8cd711ae60fb46c44d49a66a3524681533f85ea495a99ec145027a321a99dc03d007209e299cd14b0d961e441a0533781ae49b604880aa990315ac2b8926c95b705342824ad795b62b5a63dd33719020bbc63d533785e20bcc6795335843608546764d7187ea0fc46b84973836225ca999c0d701be313a998c443077d3186023804318c14cbe04a80caa65b4cb469882111a3d4cb610f82151a114c661fe9318a59b1864966532b8ad615b45e78bc9978216945e45329967a2ce42d38b36a64f048468e84e695b7169456d4c0f81ae02448bf80aa980f301c60285b1181d301e2d385ab180d34ee6a08d3b084e311a992c13702414c8e024804519494c866d08d950d9635322fac5f50a1d4c7e2b585710456077a98ecd750942365266cccd90942337a98dc56b0ade0ef298cc56d0ade13041ee53179b0a02aa98ac43908020eea872c03b21c94c4e2d293119a06323c1798d4aa61f20748478348a61b15ac2b6807500e617923cec3730f3a4652955c0eb25554b0e0758486a37b17743404d9199a633341798c789aff35fc6c884af195d439607d8097222d438e2b5856d010e02142f24d2b881219fc4d3c0ed0919015602280551c31258e87284e68d9f438c98585978c72428218fc14b099204c218cc14b09920ff428041bd87360ef202bc7a70fa901560238e390092395c63b8c7500aa052c26483fd0a02015c098802b2586165c1ee4057809a0c7c18c86d10b2646f202ace27008e38e40248e5718ee31d402b84cd09a21a7c18c81bd00aa081c10582250b7f0df41c940558092395c2548e5d008e38e42c98e6500aa1b2c72443e183561d44399810c80ab014c02a80591a55015e72e80471c72012472b805300aa015c1f085850b26165c3678e650b7e0c2c72486cb12970cfc49dc78f17c916fe63a8c772586012472b805300aa016402b8e490d96252c0988087029238440d584a10ea6394c3d7839b0b7e15cc1de43e19cba011c71c80491cae31dc63a907f1ca64c341f090bb218638c42c08e650aea24ec4b184e3134d0f8618f83190d3e0e8c1f0530da61a0c7c369530da1861b5a367c5930b2e1b3a875c14921d54c2e0da81da9f230a247c85309844a08b42cf51e78b42479c2cc53078b0608ac85053058c6e0ed42c1530381d203b422553018cfa19dc30a41a1809a012c0d052ff882e14ac28c52fd85ae1a0a97dc4170a294be632b85c90d014bde97b86d709ee13e4345d1150d131a2c2fc8688a5ef157436b52f58c6211f434051e588ca168c3355053a0a6479483a52f383b24bc61ac83008f03036416180ab1b0a1e02977c5c30cae1a02976c4f10acd4bae8ff83b90736134a974c22b03c54b9e20283c0a5cb20843de8462a5c70b8434f52e184660d1a96fc5a3057619b296ed12f25b706d410152cd8c8a16c496686f2a5b31a4c18052d783b218e41394809881212323bbc77710114b56172811706054b4e34886d4a5a343fc37852cf8b0e41ea913c639244d4b3687f866a943b177c3ca808a820b282c50e85231449040e081810525971b3434f52c981a2068a963c2f303914b1609892c3820a040c34f52c1879a4afe3d9872ea46317e4303844a88a3179491885ea889311442ff84488eb3037c3ac8470a57b043419b87398f261ce2950c3e50732043c95083ae83e3161c0f852bb81be2f9295cc73d023d4ade33c86730c294ad68b684e6a567157c34352b18f661d1a957cfd908c23902956c0ed091d4aae21f848ea55303ac24652a7823e00440f751fd8a5e47f2952c3ff07bd4a8e2fc86070899))) (q (q (ReplayFast.packedGroup 6 0x152428b548189221a7aa3fc54d21350ba6174802ea8f7191ca3d547d877a11226f2c2010645378e6f284251bc517ae04285eaa8f711a433552ff8a92056c97f5479a4ce05eaa3bc4e317d1488e3be87cb051a19b40f29222a8eb14d488f54738b46489aa38c0fb02354aee20183b88bc71c6495d450f8a4210442874271807a00e413843858cc20e142f1546f884219c2a36c58328d615f2a2cc81728b111e623c83bca8d710141dc54699ffa109c6f3546781d202f2287d0f90a1d519631587e2a27f191c89f4c1f9866307c2d38c28888b16c46164437886e111430a54638f9619c2287c4110a1d51862fc945f8c0e111aa2ec4030779516e324866ca8b3074c1805457830203a48da50958c6e428484a857ca8ab074c0175447a40e511c1dc439d873a0ee2a29c06d0f8e11c2a28c14d0235513e02883d7005d492e362924aa89b16ac60e41fd8cbe07f40df92e90b35512e026804b033d0e961d2849a97db30045cc853f17d9511e9038089080a511aa24d12f0409511e0ed857ca60f1124226803f223942560e99094a40f160c98381daa24746242a091228f130b5c3198686862b0c54146877d0f1108ee11d9206a88b168c336511f817605fa172c69d05ca447c28e54438a925106296943fa876058428b8519093250f620e802ea877125c20d8514a873105c05d863f089d50de2b68943222d50d620d841d02c200bc08b817ca52f42049d69296a2ef12048bb543386fa0e42a11c35125c12ef62d88bbc943b177450e5401827a500202bc3ef00ad4e0e06d9382a5130f94944535d80924d7286ec13d21b94af609f92bc8f7318743dc423d86ca08f2a0ec147283950361fb940ca73f03dc9cf538581ae4e12a09c1370349503e0a192c8a4a718dc9295277880249da3bcc6490ef1437e01990de9e9b19747a653f5845a504a275c3f709d5044e09f811284b304fc12c537181aa4dc29bac0d526e9367e1f88d9ea6d304ec9b4533f841e4cfa9f7c137181d4ed609e810ea4e7033c93941f1842a07c2963c219258d4bb62a692eca4f7101493d51ef8d6e47ba9bcc4030a014dde0a59422a65f08ac9da53058456503a977c55d26f14b762029376a4af083c92b51558c9a455296dc62d25dd4a1e1fd9286a4ab08a492a526381aa498a92fc0e124bd48861af92208ffb04d43fe47f1844a1fc2919c22325b501560218054837b0fe40de51e781c64cba8b0c403263518162fe86048b230fe42c850cf807a433a854c3712152458287bc23322c13d3635e91e6902f0b949fa415d817615ac20b8817089e18540ae815f076a43da3c3c6b5228518962ea83b6847b07643f39305047a08ec017862385ca045c18345ef882e14bc28c436786ce1b9a2f6c5ed141618a430f8f4d177117b63118bb10c4a2ee430d8bb505ae17b45dd8659272617ba2f6c6251772186c5da82d70c4e2cd43118bb10f0e185c91985ed06da0dcc52d865b04720ac2919c34f06a648cc55346258c2e50ca311c6170c4a188c3108a0b166a2ee41b093ee8f0f1e1c5dc861725ba50ce1b086eb22a62ed430e853916694b763c38bb91416187c7a6cbb50fff0d8c8a947878c2e186c31086290c4e2ed45d88a0b166a15ac16b878717761b6c32c86830d0e089c2e18f4d252a09d40da90bb040a1b043ff47878c422ec430d8bb50f0e2bf496e85ef8d422eda2f6c5ed0bde1faaa18c2e125e54b762e987f88f0f18845d8861b176a185c18583710f0e2edc2e9857d10824b723c3c5ed0de6079457e8821103e206c3c39431154e0cc418a543183ca17b4a188bb90c3618843148bb51762282c91385a30b86162c5d954318c2e48f2a17c6c50b4150b62058504a857459c5d954298776009c05e54278452076aa12c22d0bd5508e2658130a7a30ee49e883bca843101c280541f87f60f7a9dac40527695076365833ea8370224041826324aa009405e459f8d86167aa0cc089010e080c0148130a82f011409d8718a82b42840ee5355842a15d40d881caa387039406593552385504e33d826505bd504627784d4a4d31014934540f8af2077a92dc0f50282496aa06c221028e1c62275c1470d9613aaa05c0370f4a1c6400483aea81300040018154a80f436c86b411385e6044a393c74f00161c9aa02cd8527a5500e140934ea803128c86e53ff883e121a9fec02107794f5e07380ca8ff703ac9eb40a5845a1fea051c0a5014618529fdc41f27554fe6076822d0cfe0b7a9fbc43d27554fd6171802ea7e700b40ee53f181ce121a02bc057075d4fbe29c86eaa7db103c21752f185c24bc29f5c6910da54fa61fd83daa7cf45bc39e80c5056f002c08f42af856e182415753e58c920a3a9f1c5c5252d4f8631a86eaa7bf172436b50338c6208b433f9151088d3a568198e94a7bb08d44034b6781e62d9a9c5c3ed073211649c5528f826a4a3a9c1d38108b24e0a9edcd8527454f66316857ca7af10f405e53d588524f4e04780cf01594f4631b857ca79f0e649d053cd88b24e829e5c03707da452a9e4d17f01594f1e1fe808aa6e3024c9b853c58062037c9bec13726f94f0e20f93a2a78301248a653bf8f5a0f4a9ddc02b27754ef604893a484f7024406d8c5d274909c6138860104f54eee26483d8a7734ac41e853b78d8a179a9dac5790bcd015e02b84e6a76710141de53b187f60f629d7c1db0b2e) (ReplayFast.packedGroup 6 0x52caa32c6bf0a960e0437f53278a6e1b9296fc54d0ac54b5e0ad8198a49f03cc927513f8c3a44fa966c39b07751bce84791210de548462ab8198a3cb035c8a64a038c3a280a84ac65128c90b1e06e8757058d18963568bb8876b55d41da86a52af50ed684a83b50d4a0dc4312910b10421914aba86a1142655c42098b76a12b0ed435283710c4a442c41087cb0c8a55d490886a10d4e479430e84112129491609d9326a3cb1a8435295752af2254c4a88aaf047a2cfa84ac7e3045e55e484a8aae886319aca4f8430876b1a841da5095a44e4b7c96b43b5aaea484435283710c4a442c41087cb0c8a2eb41da8a130d4e2abc84a8151223e2cfc5bb861d08d24b34335947317854256aba8aaf142648449ee8a612a1e55da1dad57524221a945d6852d12a2254c1b88625221620843e58645046653ec30f86a3100e2abc5e1815102fe05f45bb811728ca2cfc1da80b523ca4252379d2450a211896aba86c90d4a55f435286252aea484435089ef1425189635295792aea48441b886c904661a845dc86f3103a423ca11834d155e0544a9f8a612aa22cfc29a847d2a8218940be85690a9a04642805551aaa20dc4208862b211955fe3a981a68de70dc4379953f14a955f690e8bd0aaf71a845dc5579aaea1a8435295778d462f0aab6c47d0a6a15942b4854d28be55b428055518d4255d43528bb9175a4844aa85575a42242c490891cf2add55ce32982350fc555c6119861f0fc555be35286a3176155b60a6838f2ad706340be545f8c6211f4205840328be4bd28e9d1d30df155a65ca848baaae150c2455567809a04a48bb5565aaae150c8e9555f809a012c0cc55478a5a5354aa343678c7a0d9a908d2110d420d8c353955ea4230d3c35083630d4a4842ab1c3f70e31558616885beaabf0d6c1af89f48be327cc412879b0e1e150437c85f10a21552623e9548aabb0df41585211846642a43288b7682234844088555b8e7a4c92aacc62f1081553e119954eaaaf19442a186f8aaab19442a286f894ab194c52a555386fa066aaa8d4592aa1515e2a48564a06f01e408c94569d2b3a5481b55518d92551e296854902b6551c2b1814d02f9553e32290a8aa9b17fc3038682aa971b0c32f859aaa9318c48a355478ac650842b2426584b6099430a47138e26095a52ac65114a955161ca90e1071d550e07d9450a5db11f4344459d8cae16722ccc54d25da159c276911487ab172c361865707aa1662aa0c53508fa1592a9fc2d1286554f68758198aa7706640cd837d23cd0ed620b83b4a7bb194c9ee553982b203240ce553782ae04b40cd5535816a05640bf5533822e055c0968108aa6302d420c844caa5718dc88e952b005d54be0ad817caa5b052409854598a5a53521dad2d50c6e113422380b5076a516401754e98a5a056c2a494e8aa570ed422355298d5a2a22a90c01d2a41549e3a781a6aa4b18cc34154f98cae53e2a91c2d706be0e5288fc52f223d513ea2785a0aa4301c408d551f80fe0b7a5c5c6450ca22e2aa8ec04d0096065aa8dc3632a35543e164950ea3e742849d591f2aa3714c437454fba9f6442aa8cc2332151545e1198351215154561b194feaa27052ca1641a986b60c0a0d3c1a700c606a2a7cc62d29f1544629794d4aa1f08e496b550d8d7e52ca2fac5f50699542e1199465881e5192a84c227041146263229188aa0f424488555058ada17846d0514785a2451aa81c3730ca608d43f5550186f2441aa7fc62f0dd553f686783208483090415c54fb903a423ca1154f98b861a0a894c655081e44a2a4dc413293553de1af82d7072153d616882aea9e7327409250a7a14e207aa78c379242d4bee29792faa9df18b485054ed83f60c8aa75c69d05d2106c28e54e982fe479c0ce503589c640d2a1ed43b287a14520afc15f083a147284dc55102b6426aa73c63304ed53963568ac88b1b192c2c64a9f86be2a7aa71c373298150e62979438a9c3046418454df8c321f8aa6ec22505bd536e2b590cf06015366360837b1315535e5aa8b8d08d2304a54eca9d15250ba617382e8a9ab056c86c54d3a04640ac3658feca9a3184c20d841d267600ba54ecac308d22a7286cc55121b15156a369454a99f0be434f54cd8a2a05bc28e54cb807a00ec18354c98c9e07b43bd511ba2363392a63c1ed0b1953162a19104a9870f0c84054c18ca61bca429c6c510a552f632994bc8917122c88254bf833e066c04e80caa97b194452854bb82de05ac22654b9a046405c2508e92815f023c06780aea96f100c28254b581a24d82a59c5550dfd52c60ad85eea94b10041e0548d81e604d4a4645eba85a102c2f5548585c2046418153ed88060f020b1c16327d951b601f803d0b055156a2a946c834314b42a485170d221a74a5283830342521419154af8c9a104c3f154ad8a4e148c5a84479889a11e422754ab8c161a7a172c2e305c952a640b869e981f051460754a78aea0ec2a52c039007605eaa51c4f909de04c2a50c3f50e31527e2d183a92141527635b8598a93719543f147618ec21c949365499809e01442d0549783de1db43a1549581120812a49c1b504095246062948fa2e206929e4c09101ae4f22a46d251023d522e07a810ca91303d41f0c13d07c11f0e3e187a50761460e015802d2305521e20e841b102e00bc0e88300a90b07eca21548382b6)) (q (ReplayFast.packedGroup 6 0x565e3528bd894ff15ac2b68a7b14fe169453b4c8f985e2c9c0f68a829857323c66d4c25984a15ac2b68c332b2e30aa92ed25d07ee0fd46c3525da4ba364a98ac56b0ade4c52647cccf0b0e339a5e2c56b0ada323c5e2566591b227140f6888e99b3336463c56639b4235d42ba8d04acc32ca41a98a8eacbf0d4c51d565d979a07b45824a3194621a9450a565b87e611dab2cc40b2cab08b460b56358ad615c4b1b4cf799f6310c2138cf6946731a45198ae298d30d546344d539892354c2138d56a89b15ac2b7931b077e14d4b1a531da63a3242638cc7118314c4e6208cd104963332937c281199d44ee113820499df086410e8ceea19315b42b890c887770eec347869b0ada15c41bc83230726432616d82d1040935ce34786d285b315ac2b8803d04520b640ee43dd8ada15bc26483dc991f2f342d38bd698431a3c34d856d0ae20c943f8926e953317ec3734a33984e071c51943bb98420c2c9a3944d2caa5964989965b1a96323c1dd93111a06086495e80f101ea445c0ac8cc6877718342b585710ade32040ef81e11a6202241af8d5d2276432417883bb153235cc569565b984259643fc8c24ac9b15ac2b6964ca62715ac2b6803d117226c498989c2acb315b42b585e10d3658a44c1565785e64af2b2ac69b0351594e01a965184324532638cc7117e957b630585fb2bd95136a26868f0d3643ac1bc8324a89b3084a26869b06b60c0408c868f0c0615ac3fc86d32c525904b27c22b2712102c22851578ae215bc8ab4cfd85e633f2b26cad30b4a2b62b25c35903b95926347869b064a49bc1bb9642ac8f3414699824b18b159166828d4d05e63242b21c227225959062b5856d2c7f020c04085e4a89b5414612c56d1849455e0b09156984b30942d885a5185d30962b5856d289a3092b1ec6691a652e865d08b790a7e2ebab1dc0f9237158e62b5857104c258de11481dca687339c9a18cd0ac6b182c2b585fb0ade100422683beac6709dcb18d2d50166445ab17c5a72a0958b6369840b221d30861bc8c210d1e1a6cb148322ac574c84619534982024d22610c56b184215b4615868f0da230cc2d38da0ac531a3c2b5856d0bc2089c369962788161792b12d20d2c47101c24655dfabbe1682b10c409182d587e2a586feac3b035cb0dc13d03451fb620387ec8b1b456488c858cac331a942d041ff805a07fc1ed56178c7217142be56158bba177c04556138912157ca8a5611a0d6397c22d905eac1f012c02692d6ac1b396c230905aac1741bc832845b1cc5582635c8504ac0f01c403a84fcac0b01c403a85008cbb197435e9498a93b1724a4e55c78c52571a9c4c03d27114eee1fe93bb063d580e026805109b9580648b8915005d57fe0ad911084a7094c05555fd895612bc77453c7885217ce22e9272852301449e3428b852217cc14555fb8ae2082c68d55f98c9e0a32619cc330b4157de1aa823306e6194c3f54c33a15e30ca8bec6910d3a0de48be521d8a6a1682619d21d18651bce2a085f10de60d3440e85f30df157d61fd83dca9531b74305841d295152ae36e94ab0a39515624b84990bfe5152af9d42321225552af8c37d153d57be15e913eabdb02d42274c178ada15ac2f34c0986aa43da5dbc371221516862d0836321622edc3578c08871b0de41c645a1976e1aac60b459b8b42166c1d093ac851b0dbc8c081ed1aee0a32af5d427071557a611581dca1fb193487e54818dba5202a2ac41d082e5152a80c2e12a0125ce0238972a29319648a455e781d64302af1d5e3088d5796318847d082e14ac22355e382ee112aaf0c63325f9577e3528bbaabbb0c2c91955db86f64212adcc1e52b7157661da8afca6c74d8c3a255d7876a2bd258fc3b5163d57561da8b12ab9f0dccae755d3876a2c0aae8c1432b6d573e11a90ecab9b19143298a5cab9705b422355c986e22902ae3c231210d450e2a79142ab8b061c0bc525181e604d492843478ca2103c3f18799068d570e1a087630f2157062968564ab7f0de41c755bd8c8a1bda9f2c231057a4f92addc2df072556ce1c095b2ab730aec88055b792760cda330c6610df956d620389a6ab53104cad455b38a9e1bfa5e7c54f070d2f26323864914ad2efe5df8bcf0b4e2f1a5decbbd1791308e2d585a5184556c62e9868894eb1ad453a55af87fa0f72ad6c35f05ae44eaa73c2d729cd56ae22d8ee0ab53194489155a782864532ad2c38123314e1e1c09234870f0e1c9c352a7844a06ec149820292e7083c4b9476b8e821dac95355a3811e030aad0c1a5193a4caa0a0cfdf1d1612847e94111828203d40884d3f9a7e459aacfc53f220956263189588ab3b10443f155058ad65412a6dc69b29b5529e1f894a6a83b0884a0e540381a6500aa87c3592a1d520e2969482ab3718bc91e55998c621a0aacbc5a718415656a5f80e5033d564e2a78700ab230e5416b91b4ab1f04c401180caab1b04c4011810101960672ac5c407090d552e23e844d08924a8c20a93b325e907de0fb954aab1311f434350338c621a048198686ab0f0d4451954b3810e52caac2c2290729560e1c0913690271964409558187021bf28e7c369239d55f61c09084aaf314dca8a557782b648228e8c47d23a155d61ae86e8aaa318d4a3654fb8b8615fa906c0832419058e2078162a96701fc244549f8702262aa39c6bf0702) (q (ReplayFast.packedGroup 6 0x1b54b168d75180e4c5492e90f519621b2ca2685a0996335ec1108ce901ae00c46ba804925321c9401887150e6615ac2b8856f26360efc044841f015a32c40058245021a077467e4c6d815a4f4c0488c6d138a330ab19c2211a89549e2b5856d0b6216ac4cf4cd7809a335a603cd750ad615bc9d98d752a4e301ab18c4af12c546c602480471a2146168c28d7c980f180c2fd8569236216843408c071b4158be99085a0ac5b05146a1c1431a8531ae06f8c6aa69b2ecc2d38bb095af16843528aa695ab364c9a68d80959715b45658ad7051a16c456a524581ee491298fc2ff263d2b5e2b68ad7159557d6301856b0bf615b42f096550d0d561e6c4845b1b0155761b88272a49f04d4927534582ae4d12a93c401263549d628484b124e94c462b5856d0cfe443a97ec56b0ade4eca8c2cd8f095e32b2896caa106aa279287ac56d0b2143266d0963d1b1535fe18888c49adb0dcc1394cab9afe32ac25584ad194932ae6bd84b1195535ae93c80aa9ac7116c93943dd87fa0f726a8c73d2a4d34de257939e9a53035c9cf44d98d1e1a64026805109b1349e06b936099eb17ec3724ced880e2b6a603c56b0ada301a66bc0f9222d1db609c83110eae0cfc3b68790998f45bca9349c580962712647c56d0ade57d2273c4e70d4a13a2634c225053644b2632c09101b202aa089c7530f1e1d44399813f04320bcc08986a5068130962b585712bd20d6498f4b298aba145258ec08f01552b6617a810c9573182c2fd826702ee111c9334aa38aba13f2547c0cf2b4529fe06f81a494ef011c10a871494571a6cb1c8303190127f61f196551ae11e0612792568eaf084c18881ee858703743ab82c28777180c2fd90c90776590c34143bb877617ec42091470b53089cb1043bb85a21a3c3689169065d0ad634796290da10a362d385a5186509ce515828d04e60db41dd82b503ca2c742d48a76856b09cc1b68a2b184a0eec301860d0ada15c42b78a8f040e0cbc447808900f60ad4064802f07b62a8c13983bb151e223c3c0836d07151e062b58a7f04e60db45158c250ade15c42b683bb13fa2a3c103807b0c06183444782b5019200bc13e81e1051a055c3c085a914551e062b68571040e0834447832f262234c40b88780951f28ac139836d07762c742d48d1e94ff15ac139828d157215b42b883bb04160dbc53f8a7715b20b5c5474ad984e627f41468ab907760dbc53f856d0ae2082c53b931f0c1a17ec87a4a7f9572180c2fd85a325fa29fa55cc27306da27f41dd8b28954727f414682730ada2b6455185a91a96360418783cb196604b455c4b29965218342fd82c921e93096301860d178b012c02782b89653180c306856d2176320415849fd93fa28ae590856b14560a341b7827293fb09cc1b683bb0c06183434d856d16520ac485d835b06011e064fe8cc70f02315a594c2d1147616a4a824b218bf642aa58ec6030c1a15ac2b6832f05620b44547ca3b0bc129de6a5830d1a3d27f66788d03061a0cbc676428d877615ac58e828d0bf648f453b48d78d1e1b44369814d2c290a361dd8b290ad6235a139c3bb0ad609cc58e828d072a27f41ae8a778d622a3a4fec27307762ca41dd856b04e6235e3548b1c851b09cc53b83bb11ae2364347869b0ad615c414686d10da628ec11685dd05ae0b7404581dd029a0c0463d8a8e851b0eec2fd86e7165215ac34d85711abe0a3416b82db13fa07741ab8301151d0a361dd856d164215ac58e962f164d09ce139828d14ef0e246b64a3b8d1e15ac2b6962d0da1223e2b68571044a081a146c28d077615b42b8856f06fa2f1469c8d29111e081c85d8cef011233d41ed80351ac6335c02483eb02864d6a4e2c03b0ae215bc04e80fb005d223e301860d05620cbc6b54781849602443c045a98d1e17ec2d188410da23092146c28d0ad629dc139835b0d6228ea197c56d0ae2089c1034273851a27141398d511a6e223c34d85a919460cbc8c2830301f2063c88b8cd518ca02340a18ad381a222dea4780c2865f0cbc1be8a3a8f0b1a6c2b58571230a0c0418192552c7516a61978d3707761a6c2b5856d0ae2011418881391a1a081c10582a9217242ec106822718ca349c1808d5d01a622dc569964d0b521e12197c3bb0ada15c41978d0d06fa082a197cd37065e0c446518185031e32f466a8c6514670344a47934e911f01340278a3284e7223c14683bb0c1a17ec2b68a9914f631a4164827321762f12634d65f150929ee634958715c5223e146869b0602223c53d4c1d993632cc2c38ca494f729ec34d83012c6a0e525e2c6030c1a557253dc60d0bf629ec13b869b230a58c253dd2470ad60b24515ca770d522a12447c3bb0ada42ec301860d0ad615c4039804b111e077416482b2938b15b454c8c31051a29ec4e2837d1aa127162b689c3138a18342fd835506a628ac56c82c92c6528ce65183111a190a365e2856d0ad60a341a791950f32206c8b38c1d2cd217ec91e965c851b0e542fd86e70d1e323c36886d3081608d42b68571077609f4105869b0ad60aec88782d72c6a0c04b2e864f03da0a345198cecacbb15ac2b68c1d0d622b62647c27d077615b4b338c8f0d4a5972b34c6a91861599e2b68571077609f41058d20978b15b42b883bb04fa082c690868f0b461b445e2493b92760d025e2c27d077615b464786a51789) (ReplayFast.packedGroup 6 0x24b439d808b00320e0c44c812f21de1e7c1ed4899870a14ac39d808b11fa151449443858a561cec045853d070a255a3b4c6af136114ae39d808b0a5604bc1c180190f3e0f6c3b4479f84020c823b4c6c7025e0e0c29e84dd0d3a441a295c73b011600fc29e83850f3e238c29588990ed2236c4c395e5132d236e01f8545120a5794484452b8e76022c3cf88e30a7a0e14295889991f2151446d452b8e76022c3cf889911c6006429e8385252e0f643b485e5121a14ac49185451222169448a4923939616944e1452b807600fc4ad89231386261c1e589971d36410c29584a320c1256e29e854529622412486d13d0a8a2432471c53d070a238c29e87692962256a44cc79f0e76022c44c87a911c5226639d808b0f3e22642a2803d007e160c31b88da913314f41c288f90f5318dca36479f8e76022c3cf87a911325544355896c913300641ec92972aa2107c29e83851132276449189c30a4e0f2c4cb89010912272c234852d20ad2406316946c913355442a286ab123d1ea629e83850ed2261c4ad854512091da63d485410ed11ea64b8854312011e7e39d808b0f3e25843588d6f11311e7e29e83850e76022c3cf85450d5e24323cfc03b007225c43b48987132e14b40ad817a8ed314fc491474d859209c231ec3690c7908e61b582388c7b0b84a654239847218f499d473b8096013429e8383033d1c2607294dc8e0f039c868470381ca0b7a2cac3f92599027e0658027004a027c0508595292a0f6a1d9d2c724fe09620fbc59103ee47c2095c0d52795018e30185fb2c2a1a0a029cce90027019c0ef80d701a24974031933318724c446348c57188a1cc462683990b0e004c61e8053187e03dc09583b307a24ac499243b38e62313425484b1095e314c628855d02a7101c0a684fc8257018c06b8013187a4ccc0688c3924ba31a4622931118ae1cc462685870d3615b461d8a2b188e0c146108c4305e60c44545405383be1cc46268399138a062c61d8c5309624ee43fe401381ae018c92e93332622315c0688c3918d231143988c4d0b0e014c02593490025014e0ef856b0ada00f4029899c8027018c06b80d1187230fc0098c490686063c62540538aea310a009c0130076335c03180d724ba034461c8c69188a4ccc9888c570e6231342c381df2c72310c2ba83890d1e180c2b5856d1896064406487031ada29ca009c0d700c630fc92e80d1187231a462293332622315c3988c4d0b0e012c0ef868f0c0615ac2b681792c72310c2ba8013133a063c88b8c4b032204ac381955d1635004e03180d724ba034461c8c69188a310c0d881df26664c4462b8c3b01ea1cc462685870732014c0338037011a004c38487b30e9a06446cf83d102aa14fc6294063a4ba037c06681df075215ac2b8803924aa054c6358ab919f6012c04a8c691aae34541d987071982018c66b8c8505ea437a383c5710ad6495467d81df0752182c2fd90e5190a4cfc12295cb0179018e06f81531952354406f815324ba31ac0258039012a445c0788c691a2a018c08f83131a910ece06f815303be15c492e856b24aa33ec6358c691a2a012c01c8095222e03c41d48ab900c61d743b18737076632a495c83111a810ece6ab803919ae2b64642415381a231d40a9804b007202540ab911682a7012c01c8095222e497463493110ae215ac92a8053019a343c065827d0e0e1cc40a983b31a09054e07881df0c161a6434d8c950212326464d8ca5183a05cc0d8839903e2146c0a987688e6315b42b793e88767077c3838575012a0334065925d009600e488b8c690d1e1a6434d856b0ada335c0c8812d2956484c64782730766322c63e873b19050ece04a868f019a032c90982730d361a64a5581df0aea09f40258039222e03c4634856b0ada1cc417a83b31ab634346aa873b96fa161c5fb43b383be15d40258039012a445c0788c6900c6019c066817704ce02f420f83b30f521e7c3b7873b021e128c68c8d7d036207c21d9c1df07660ec425183991af91cc603180650ad6043439887370e921d8c9af81cd1976346c0068b7d02a91c1e92e93111b41054e0ef80370ad615b40d885750e0e054c5fb531188124c42687c095019a343c0654d3987320f32687d25d012a012c01c9117053e3544078925d18d2018c08f8d0f06260c4469c4d0f9a1e0c3c68552fda92e047a92ec0dd1a65487667e809aa1eb087c1108d248bc70f9c2f14f4781ea43726bac3e7229535961f5914a9a933594698c29f23cd33f63998cc38ea2069a0efcd7522c235d497e81de996315ac2b8932d24aa3522636d09f2655301e9ed8714877f479c164926683bf35d4603856b0ade077c63683bf2662315a3c2c0f50e350efe6ba8c0703be31b434786d50ad615bc1df844318a2311c365921c83bf1a3c306869b0ad617ec2b68571041a32c410f8221043608546928cf11a16077c0ee96391456013c63487851e8d32c6106856b0ada15c46a5821d042608646988d1f1a06013c1038c6903be58e45158c210f0b05a43c24c6d99d258b46ba8c07262a49746368ce901ae00c46ba856b037a4f046c04c6d9aea301c98a8c6d19d2035c018962d24ba43d49e08d3c98db33a406b80310d1e1b54b168d75180e15ac2b78cb11986321c1df81bd083e35ec94c872518d9330e36585a11aea15ac2b78535077d32c667480a90d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x18f635a95b285ef01e44cb876908aa15fc1c2874d05ee0af439d42f780ee15fc03c807b0c7a0b7c03e841f0912115401d803d1d0e0bdc7b147698c7a0e144b6885c8e9b11a43a6463d88aa15fc1c2863d0e9b1ab44e3473b8afe0e144b689c68c7b01dc03e857f083e1224138801500f2032c01e84690c7a38a414383811eed0a1e30e8283050e44fc89488008c7b00ec751845505ea0d7c80f427184e20e1447146198d6a1bf222ac89f08aa15fc456807910ca09c445c801700f601f435e86b50d82081445488b10bd24704448445584e256cc45c401980f2005c00c807d2bb611547a6457f870a09c431e873b0afe0e143ca86330c7a186442e86ab1089186601f857b126201ec03c80170406464c1c287950c6200fc2bd803d0d5a222c46989ad137e23d40e381ed075a3d722bfc63d070a09c439d87690c7a18641a787f30afe01e444289a52302359c42a457f86621a9403c803d007e24e4438862d0e9a15fc1b789410b462a523f9c90111991da6358863d8c7a22c435288948c7b09c43b4461984e2186431e8769ab4a22e231ec385007200f43f987690c7a21641a8885c8ed30e14138873ba9b2236a31ec03f0af618f435888cc8c7b01ec03c80170406464c01f857b007200f43f986650e7620cc31e885103da20e47ad85751f411cee03d8079002e080c01f857b007200f43b4873b10f607b46eb8f5b04961ea23b4c03d231d18661c286191246273a30cc039007a1fcc1388619117253644488385116a09c445c88a500f601e400b82031fda3e9c18683812025186630c94d9107a3fb419886a5118118661388768870b0d8c30c8385299648f43498898870b23241c2889e91930d8c01e88c9107a465c7ba48c986c600ec41e8e92913317e4ac0483d93a6271241bcfcb1bc2093c7b447a9846a57e22a5c54b11f9186613888988a9716c42d389b488ab1bec2a583d884e309c4923899d2a0618644ce89b108aa1ea441b82ef1389186613888c9133a26c422a8619007a00fc7bd89c30dce18ec41e83ad108923264ce89b108aa1ea441b82710c32071c4ec4837915a0af441b47a9936209c422a807700f201ec16f8039007a232441b8f691bc2093c3d448c980ee26c403c807b05be00ec01e8f6911473a2c1798fc88c3301dc03c807b05be554401e89a110a2228c15e8f690c321ea61b18fca8c3300ec01c824f05ea36ca22ac8f904e3267401d803d04e208d446489ca84e3258445a87a9007600f41388a8b1d0109c64ce8077136201e403d8a7305be0dcc4b089c7129226b430c82710ca608d48ca908b24e227cc40088250ce256f422a891e95170bc44e24a7384e21ea401e8f6884e325844d889c704e226723d4c9611362271c4ce87a904e30aec13847a9933a194c4b0803b007a1ea445a8d6f11a60c2411a834f21511ea64b089b1138e1ea442e8949135a186401d803f14e620044a885751d320bcc7fc4a73933a200e329837324e11ea64b089b1138e2674329807900ee00e401f807b048a08c430f81c705be26b47e98de114e61ea440188f50846421a4e5c9cb133909c615e827110b929ce01e803f28da160430b944493b3276401e83631ee9276601c803d0491274e01d803d05de0bc474049c5807600f47b882f51d1d26c64d8834f22a626c41a78961007600f44e28309116927164d883511389272e32989611ade42a446949c59386258401c803d22a61fcc42e49c3869e26c6a81899d933a258403c88f91115267603c899790ca01e44b0888b2aa21ac443d498786a6540a138c35f04e125c61af82de92c31ab48b5896092db1ab44b0c6ab1129256e32b949c92af0d543f549238d421ab4458474d8c5a1d32464c34f0611216601d803d069e0c244524855807a00fc316857f0e9a168c8b389b88e9b00f401f94fa8e7700fc2bd919313390d76230927280f32164355807906ba234c6b788b50d6621621aec079215e0d8c85688c880f30d7439d88590d5e01e4491955122a6268239dc35d0e760dc403c834f0e9a43dc4f9882512ae248caa889a110aa44cc4ce484f8b461b423a6c74d109d0d761ae874d12b6213e42e90af109d256e4ad873b0c8a25844ad873b176e554439d837110b2207484794230d5e228a4b0d5171169256e01d803d06110d7639d86450e9a0d3c4ad835d2a3221724adc34f0e7619143a6895b2a322174aa8885092b70d8c8bd49578d5e21624a8c6450cd9252601e803f241d23e601d803d11f124c63588938925b07948c94923807e26b42bd89c690b3216449c955112a245ac356889490b324c485786a912a121562e495588c7b21648c9885480f301e435080790d5625221c2c537125908e629b850480f3248c03c90af2c3101e603c873b12920ed4460407992ae18f444a8239108a0d44aa88939038e01ec03c807700fa0e14185803b007200f41b18f731cf62d9cae28eba92af1a94aa886af134924b601d803906c60602494c6512235248e4e786a512a1243620885252245241601c803f1c124154213907091fb16ac4ce48f986ba0c22371c61b0dc51cee39d90b50ed122668e48537132d1da64ab916b0ed11d361af874c8e77226439d476991c655443b448e39172236e35689d891332264ac9893091331a94ac985a08f3f0f2c259473b92ae1a944e9452b811e033c6b595a2870b14ac39d808b070a) (ReplayFast.packedGroup 6 0x2b6607a9656959b48e418082e30405275e0799334939b04ec1f484af09cd06ae18781ab193a23d24dec61d0f9651bc3f149ab827613a468e82f69337036c9d147b987961ee23b5c0f702a9030e2b5869e801b08443b5872b0186002c00692fc92d705349d34955861e04924a7c0f7095a04824a3c0cf291e2a3a49bc3732485249e1148300923b0fec9f848fb8b921b4246fc37d071d23460a3936490a7074ca2445cd8446524a1ebd09f2729026604c80bc848307e42e688528403102424740c9870604bc84082010cbe492c1eb82e90192090245fc2bd28b522d620a83a6911300a40ed488186224d82437c031006a00dc0198e7f1b62110c73e485b86a62272418c411224520b67c68f7d0b0e3d7a3f7c0eb09111f266df8e01095e37ea2e0c401091116368aa91190f69000685789470002275c4a388a7215e266c00089ab246e25ac2c684df0b82168c48e85cb8c960f2c2a290fa8b83253c27b84f909be00dc01987f911a21b442e088b3244e172c3e484a70a3e216c4188371046626f440e908f21ee0d341a78151242e471496c817f06fa247c114877381d20b7a2e5d08306e226f22e0c6b3129d16364a388a7215e000436b923712d600c401a85a30da61aec468891d22aa23f43f488890ee616fc1be82bb05920e3c42d834f04a900064a380010c7a1aac4aa43b7a1aa5142000c0010d5623ea030c5350ac900064cd80010d5624da000c8a70c96251c49383cb0f6a208440d85890b461fe400086ab117d00064538947124e0f2c32587b51042206c2c485a3103e1f343de85450b1a48dc4cd8031006623f400080610b961aac46f882d0c6e0edc92990a11bf63a7421e88b520b619a47ec896d10dd018602d805d00c2017c2e088810f5e1d4c25c831303560df479c4001928e229c1e5864b0f6a208440d85890b46266c000805b00c2017c01886650af618b442085c120fe1fbc6fd916f23ce030c72b48fd86ea23f2493d2370d56249a4a3d0af139a1aac4a3499ba15e1aa44cd49d78c7a275a4ded5551239266e357894e927f11f405c91d1124613e427b85df0d15229e4cd88a70d6624fa4cdcacd137a0da4858899b0d5e24fa566c6ab127d2ae6188948c956b03641088c5d18c92a5617892bc80c708241058089005a0f6a00ac01500c5235e00a88d6951700549a24a73802a335a3f6c0150fd9276600a915693a70054b0a49cf802a52a2148c01505211a2e00a868a93970054ac849c7802a559a4e2c015289d166600a859893870054a9542e9802a0ba24dfc015287926e600a94ea936b0054a2049b1802a521a4d6c015287d0b9600a82e4934b0054a1b49a1802a510a4cec0152869265e00a9176847b005411e4817802a205a0aec01502b9058600a8160814b00540524973802a4bda24ac015092925b600a91a692c300548da4949802a46ea4a0c015237124e600a90f2926300548d14923802a344a407c015101d247e00a91149233005488e4915802a445a488c015217d00be00a802e811700540454909827658c247ec1ed11f924166f8824b1ee924061b995c891fb43f488c955491f300542038ab491eb04e408f41d5811210f48b281d50781227e024889e91df035ca09476d84261db2475c03512e5238e35295d88b9711a42e5412b808604aa2cdc6070b35236e2b695fa801f04d400748d381ea4cd2466c3e51a711c2614d8708919303449a748c18d7e587a45cc645179122d60a686d6916318c4aa541fd847e07f2456c5ff29a106860ad81a0915300dc94448a5959a077a086c39b276100e6a479374801f03cc0864007884e502c39280ad000e003c01c489f81be35d244cc4270e99225636194989123128c07981352541222e6e58f4b084e3d02442c8bd27ba21b243dc01f00e6174c03d868904c2076a1a5c23306aa0d2a438c1b1076521a68b684e690cb05140d6403d8c62256c8c9856d0c0a463497c803d254e4334980485d8b9a462a42cc24d18c92156258939e90a300c460347b181a23d1a396c13f0226435a365cdeb1c121b2c70040c58e5a1ec4062800f079921160d8935f0b4e07ca41ec3ed006e037c0a187149073035c06f8dfe8fb316243ec846290670c8491d83248fe71a843558baa8f2b1a843b4c6ad10291d3606b93a28e770fb41fa90428e2700cc0188dae8b97103c32384628b03084c188833f273204922bfc28305023eaa2a5ce3f1c6e09fc727445587de0eba1c2c13b0272400a17bc13b024109c600a808b045a1b42102c015014a1b4203ec167032d01ee31685d30af901e619287f1064d01de187932a807f08cc3899180807b18c432b847b0b961a0201dc03101ae4df201cc037084e0fb48f14015a2d6005200cc45b20cd005e03b8e64802b00641c2807900fa005c01d8015111621a401c86a11109005e01e803f0b01005603e801700f601e413882f7210a081403b801480fb09c417b90850afe005c01f807b00fa17942f489490c3217e49034077a07a0a247e1403b84e20bdc842873b003215fc2a5803b007226e42d289a480730bdc138857f007100ee47785a511d5005603c801500ee032c22a803b007a38bc70782f31c8d0bde1c08270807301dc01c803f00fa48d430c85f90c0e48c4227855b0919006617b857f122a242403b807d083e1224138807b003224443a689190bd216ac482474d84e2)) (q (ReplayFast.packedGroup 6 0x9848fb869e9d670d7c1c54db5806600dc0188db49b934ebc9468f669b4f369c6e44e73a0b20f948244e679d66399c09c8e729f13199454e4f2f9ede3cba7b6c6650ada17849a14da781ba369a6e4cda701c203646e44db1806600d40188db09da73db410c82211f113afe75f8fef1da60c447d44ec798162b063568ac09d7f3e64763830d1d7d3e6618783131f313e6e18783131f3543ee09b81431d8d43ce3608832a1df024ca48410982122452872c56f2305438620392a897b7037c022813727962f6a70ac0451c291cee06f81a50ea61d5438c889f0e753c5e01b80df1e2d382e06e8e0a85d301cc1744f9d9f3a382a734c13d1cd142fe09b94f303453e760708f9c9edf087c10b821d0d9e3dba804d0d722e24e5245bc08f21ae22dc3a882bd262d3cbe3678f2e837306e40f08f678ae21a7a367c20d0d9e3a1a797c21904423d9a78bc3ed22991ce610c82f30e71385602380431c293c4678b8f2f04363c427b6cf6d0436402278bc21904423c5a709c0451c2542b60278225011542a60218e16a13f3f6425491f0835306a4845c6930da542060c38ef89c27010c709506181b6033c72d4f6384423d8a828c0db01be3732821c08f26e938f606f8e3c9d6704fc09e81351d65400e06f8fdc990b012c6424fff9df2378444c8fd29d3b3cc47a28e9d1dde3d3c09f827a96cf0c4c5b34f239fca12b4762433d86220cf2710ce2120e20fac82d4e2187ea0f9c8334e1f9c8249cc6f04ddd84520c226d3cda701ae037c6ee4da79b8a036c7914da59b4a387c0678dc49b47369c71080db01aa368a710cdc9019e38826d3c0d701be03446d34e89826e251a734c143026e39a2742c04b01c6022a71ec0d11cb5382e931925f1c79369606b80d11b4936ce7448db31c160d747424fc59c823ca474587b11df1217e30d861f10bd3e862fe860f08991ce609f87390681126e332849b14913e760698e2087f301441fc808a9f2b008c0984f8f827a4e3a7c0c0d301b2368a7bbc0230179048e0798122921301144844f7387ee41726b2c0491ac93d9608081309ec70fdc99c47a78ea258723c2c73310790ebe09e809b0f0a1cdc00487a7075d3d7609e917e9eb7035c9e145e58bca2b227a6c04500661c2c7a5c73d09fa12a43fe4f4187fa13240a585029e7b183c2fe86d9089614ea78dc42526d509ee1f6827a9d7717ec305844a919b116c9b892bf11993a9617e869e9d43098ca334e9d8092011c78d4e9b9d363f1410b8f6c9d37086410e8f649d0f3a1c74d821f04223e7274dce871f1e08547e34e878426088410e8f949cff3e7c1088fc89cfb06d48704e7ba52a02f2727c1432ca5391e0a582909c5f0884a504e298536080e1128202801b0a040064e0f827216026f4cde91c1e38142128df89c1f109c21490509bd3412c6ff842d20d9375e720845b1fb1374eb05845d08b2395a482ce1108b63a7241bc219043a3da2003c3ed000d092641b8249120933063268ca6923313dc66043a78096499c04a8919074e00ba6e7d1d72b3d1f7e27787de9b5f0d5497049cf939e203c16d839291f71adc47d49578466255a6cfcc0b08a258645d84d758c8a35b26b7c35f140135b61198355215135ae91291349acf04ec25784e88fdb012c3f647a187321e843d2929b079d356e0db81da935703dc1f992450d4a26aa6a4c221006604fc94c4d418af24fcc96e4d3981d610049d44d1d828a4ad23e1c3ed0f8611c268dc0ed0cfe344e20484889a1f06d414e804f080a15e4867826512324dea686c0f32649335e042951e998313e44b685be993315046724c959e7a10b46e44c8581ca022a63ece8f1cf239bc74188811cd531ae2bc92e898cb31446328c6b05e63a842148ea498d7401c2148ffe98cb3e042148f8698a336e46f482f31ba511461b18450987b03941c94bf1809a013c1904619809e089c0454451aa3618648588451215e2fc230cc451187a1b9c2fc86e9216214dc30c8c0c88a31ac42284c3d987a314262ed02b25d23dd261ecc3d08a2508c3cd870f0dd2147c85890af298a1ac45c44c5188a2491c3748537180f1acc505445188a242c460390af1581301e22886af215e2a9a4e2d4df104106e60dc81e08c330e0430c48df83120e422f2cabb0a822aca24dca6d08d22942228c6e70c0217fc2fc90b10dd21ffc29b92d509360c0491c92d906120b8c36991db0da205a408c817309fa0e54aa2822d221e11444e2891101ca029a24dc6e90a6e42c43ff924718a20c0c08c839509361b4436b86b911be13f225ec221028624ea24dd0b1248e3144603802d072a08a486792d52a361b9c2fd85f90ffe1b642f292cb0816126c25e84508bcb491c858839504521ffc91685e511bf237c6234c518d260b8caf486d0989b11a45034c4b849e15d45064c478106022416f4c439df23c1c3348f0e987f3d146e693971c4d2f1630085f9178930f61b6838e987700dc01a80311b9d2dee5bd8b1906de29c25bdc37306e228fa5afcb7b16bd30e60cc9553019528a6044808509f928868f38196941b283451086ab1451307617181dc944342bc51049cf8dae19fc1c9441b8836273a603d58503b92fde32794c69793518c4104bc186be05e24f5c35513d52b3ea4c89ba955b15045f94a79955a2b3c3598bc08c97192c3228a7896fb10141cfc39f07792c6e28d80ff0235) (ReplayFast.packedGroup 6 0x45b40cf8d6f23721f941be8e1f917228f21ebce051d4e39841eb8ee68b03402c77385811f7d0f5e1eb87fc801b0034031c1850725003603184f509e6059c254886107260df40b588b905d61144364834f1ade0d7c0778e0b001a28f430c914e9b673f949578e1e9adf3b146f08e8b1e52343464e88ee96c7068c161874f043a45bc6f58a8f1c9122467e78ec5061e3f223b6cec5249e3a2a031c35f0cca588c1c9837d1172059c0c282eb031a21848d18485239a033494e84f325521b24254834f0eda00342c980628edb22e48e6841f019a1ae425484dd09261db49d98891147a2d8a448cd6f1b663f6476288911fa51db645c82eb239a1b242e28209001b00343b691bb9f2e3b142c08fc8a3471ae4368476d947a1db28b6c18d07253cbe07396228d9f1b3c79750ffac36068c0a18e8c947b041415e8a69147941be1f5914c815f02bc15e8a8e9adf377c7f08e3f06ba3f52333c36306be0df41bc8667189a35ba835d05523463f4a3b5c0930ed53b06187830d1d8129a6534852314dd28f651e951914c53fd68dd8ff4a09f49cc7324a3f843a252a333c2bd0cce289c5378d6d147d411e90580bb18a93fd671392731b993f1e7ee8ef91e523a2c07a80df21b93b2e7e387589bfb102c36685009b733f7422c8fd8992b0bcc7c54beda0de4a7c7f24a27944e0af45384bdfa2da398231dd1e1080618ec9f64b859b724f4c7064b5d992a41ac7018427209d24064808b5d06de2c9a5aec90115050ba617491f696b32d645ae4b7f97da2e142a1854116fd2e165c2854517bd37de88590ff12a1222e0a181371d95154e2a9888a9bc7378c214842d1fe9325664a8df7084a37f264ac429085a411a3bbc5f90c020ac2191d30b23ee0c8a2a9c553192919b630f82550eee19b291dc143026e3b2282bc22920ad489609e8e8ca42708a498591f71305483e9688670a0af30740f14b638eda3d525aecb6316b9396672c9056a40f10f42e051c186b60eda7ebc3e32299374e6e9960d2c150da68e083690e020e1c7eb8381297e052cac651e3a0aa109c7044f818432084c7af4da59f02369261fcf4f187e3d5a8edc55f09091db63b68ee6a3af0fc41f59044a39304f40a18e8e9cb3118472c51c186d24e1a6e3c4070891154e21484251b8d0da61b4818d0aa60da40b3838e8aa7153c2a984faa37737347aa84291e9d154e2a78552a167077c8a68f1707ca35e22a9c5530cca1edcb114b6781a2035c6d54a4994de29a42928a488dfb3f3c7628f9716ce3a2a2a9c5530d6a0da4332818d21660e3c1c9822d0f6e25c2006cf291c4e469c75c800d1e41154e35a8369031a1bf42a991b5254605bc1c7455386d2154c0c691b582d60e3a2a9c6b506d2063437e85f92166154c3328a290f6e46d422882df0a7646e61af8180a36b455c373816f0dc90da62a783689ce71cec8a6903f1ce5469e7988eb906223c8200cc01920e1468e334904a8c77112431d91e1089a10541de43698cca1edcb118368a32f369c7db8c4321e6436e0d190db0e990da61b48665232e0e0427d86b521661edc51480bb2b7545de8bb8fe6a32f13ec35a90b30f6e28a41b4866507021bf4918896b178256ea74ece9d1b99463e3588c0a92931a6c34c8948a31749bc62f5183a61a04227c0c0dd1f0145fe09b81431d9945ee7758ec50cd23b828bbcf970b0e3f627cec0b902fd382e7058f9ca2e30c4c1888ff2a0933b5c761830d1d990da61b48381071d0dee1bd9048a2af14ec8ab4f7fa2e2497c7bf51719e9e3c1c7518e3d1e8d3b7e72c8fdb01a63b7a8b6d2731c0945ae0748270a1f7361466150f39bc238243348dfea09348fc8794f7f98863edc7a38e9f9d3e3a2a1b4c3690a9e13ea74fceab0cd23a8a1b4c54f0d6a0da43328a290f6e41223b6c1371c0a22dc73046db9e4a3ad47118f1d1e560a043b6449ba1f63a7a1b4c49b029a1ad436d86650aa6153c2428a2909fa3dfc205817506d2455e62a914fa29e41b21b4c369076d453e7f1866920f544fe1c08392a27b3f8c74584a31fa542f6203848ea09342cc4b84ffda29e05527bfc6650ada15acb1390c889371ad433290b30a9e28a43db89710a9e154c35a90b30936479c2a5817a8937153c2a9838109353a7e6ff88b71cb5126e35a90b30dfa065c2fc814b09fa126c2a5c4510a75126e0cb8665090a1b9462a906d0936152c430941891133dfc8248e9e8187030c11588889f9b387445b8dc29f27039413845d1a3ce05ea2bfc5d10115152e2bf854b1f263f327dbd0bd1e510be617c91f69dbf3b7c7fe8fb71cb2445e09c9116a26b458488e5133a23a05cc75d4edb808a3b6a894c19d0336032c0a58f94a23b17ec3058446889f17ec305844e983b0c0c60e83089f270a247c941098d361a64084511981f254b288bc311001940fe39d903f22993f5e041807f0a013f1e1f383f51fad3dbe0a58f649ec30fc47fa4f2f9e5e3dbc7b0821b1f8d4456a678dc8a20f08b4642457f8afe152a13cc5fb0c1a09e2134c25d04d21852733c38103352d662d885ab16b10bae7348e6683730ff41ef40c383720bac06150e586a628ba82cc13d229940fe1f883eb207d41261798ffc9fdf0d7c49c838a9f5305ec133817c9f3304bc8724c238e4a4f4a501c61b0c3e280a222cc23088a306a4a5c143129538d60248047008638d27b3cc810452))) (q (q (ReplayFast.packedGroup 6 0x37e2437d1c9083e147c6e980ef119a36e430c808b133608ac43791c900aa36942f188b6984703f40614bed9e0a4e8c6fd499b843a39fa466cef90f674f246f040c3801a05bc06147a7993a3432057c74f0ea245bc6c280ae8f4b389c7a78eef1e8a23347a4474b845609ac17c446d883e0bac254846d1e52373406c86d888db11b4762849b9bc234a477c446d81ba126c23681a2893703747358eb11b7e1e9c9d1446d8e9e1cf43fe81211fb603dc6d640c38186002217dc74f0ea21cf46c282fb27a63f6c70c42fb9b761ff46df40c3801a05d417581770cca12a4228886106b60d7c06184850e961e942348f890d5a2e32061c2eb09ea1ae436484a9083e1e9417d8da50936066436c81a309761d440618d8508da3f343a6939f1b7d0bee175840b01ce1fb430c822b05f646ec06e8c7d03461d3c3a8873d1b0a1ff475893a31b7d1e966d3874b0db2068c3a787510e7a36143d08e6b1fb636ea3d0c7fd1d62266c6df474b9b4e3b847a7939f1e0d1b6673c8dcd1dde370475c42fb9cf23cc475c8f19234e0bcca4640098012359c3d08009001a05dc17d84bf0996052c0ba8f41296e14140448e9f02de1d2c36c91dd222a3a7c7db813d1b4e43cc8cb906b084e22da3a5cfb7027a05bc62180f521e602446d3853b0a0e465c8358155084e1d2c83890011a92416a3d0c00d02ee1e840048f41001a13140ba8bed083e12a47348fb68f4300340bb82fb801a05bc6d38eac801313cc00686651b8a131426480091f6e12143328fb72556107c21c82fb1e7637347ac8f571e923d1471384610f42308a17dc2fb1f6d19a6024871500da1d6c3d987a4801319943348009090938868278e089b7337ec9398e5680131994279800d0cd24aac20f8dc5099213140048f2f1b6500260ba84391b6a132427a80091c123aac8339055027a01241f2935b041a0afc16087ed0a5639923d3cd850f4d002621c8175083e05bc00447a587324a6c1e840099b6a472410f84c923ae037427a93c123ae3c146fd90450e9a1db43928047001201543d28fb50fda529c1118f7c8cd337142628bed099200340ba84f3095239c40bb8e211d3e04f40198da71cd23b2c3348db91fb201240d2914d0e9e16bc9df4ecba0e2419c8f183b9034a0e5c3a787ad279919a671086689ce32fb420f81771cd3388474f813d006643cc6d38e690cd23f746dc8eca9cd341c49c190668cd3087c33493c120b53716006816f001a05d427a84f3095239a475c86651f6e4aac7a68dc51dda39c43fe873f1b0a400c7bf93a29e9b3bbc6e680d90e26373473c8f590ffa04d410f873f0e863d346b28d8507e23d249d193fb1e8939a63328fc71cd2400e06696229cd300340ba866509e63f1c9558e689fb71d3c3a8873d1b0a4a0c0904fc79d5a03748014e69895239a46df939f1b8539a673484a9273e04dc0d1874f0e7a1ff47374e698cca3ac473490db1eff107c2424ead9f6e12a4621939f22f539b607b939c9b831ff45a993a29b7b1d3c3a8873d1b0a36f43a68ead0ffa39b26decdc11b7a387e07b93249373057c4dc479d98321e746084cf599ea38166a78d9888df11bc8a64d678cca58926a7c9d918a9001e06d80068073037c01c4d41827a4022174c2e105d130161f48d66929f05144a74955826e255245fc61f117d2d5e107927c824704d40914a3d84563502218c61d0861228e324922290a314ccb094111806604420aec63902b9211610a88448fb319343ec476d81ae2142336cb8f08d22d5a2d9cdc304963bc22d6d14d0b6616b460245eb98322d5c2938bba88db3da4451876c85f7199479740ff94d2296a07ec18f0725003607e817105f617ac23680fd001a4364254834f01fe411ca39839306fa0de470f866c81ff3d547538f0d229e03fc8e480f5285a068c0a5874f2ab63b9a336d6191f8d11b6a3980fd1a9e00347ed8e0b0cda3d5487f874f22de01548368ea720163f8c8e48e0500660874236914c8cdb00347ed87e506fa22e443085eb21b213d427980fd01520d3c62a8c95208e02e4045820d020a382c02a8f7f147a47240d18fdd1f923a2c0898033243619b27edc4f301fa19949544f7f947a3ca2702cf0d24c239826cdc049008639522f5c0fd02e203f42f58d4f8b7e479a2f5d1e108a2003433285eb2c4a58647bf48b79d4640047c181132c350bee07e866521c103fe06e80df1fb503f607f800d21b20d8c62a8d9901fe003486c836318aa03f47aa8da722ae22dc0a6942d0d72102c17d923b1a9e30fc0d287511b0a38147868de92745353e0a6942d0d7212ec6cd8d4e9db70d6c8754ea980923b6a07fc0fd116e05342248fa108064c6c28286b9238103f633284850cca3cbc45b8407029a141435c8ea906b6514407f80fd21d645b424d92caa2db0534683c6d10a090bee87584bf05fe0d9417d869f1b36341c0824d4fa5960bec1db449b9b4a32dc6a78d350272126a754d161089d35be2ed86d0992b24d44ca852312f130fe8ff93ab09b922de006817a8fcb065c262819c801b00340c483928ccf3aa464a900c8937316c67588b718ed0036a39815b02d600343f28063093518ee2d088e32bbd126e6d286652c4a18ec2248167095245b40cf8d6f187e199c24d47e580c6059c6d282eb0fca3d547028e61116e3f8a3f2c167001a1994b1284a9069e315422484030a0a) (ReplayFast.packedGroup 6 0x125c01741b7836e08a4a0a4c43a1d2446261ec0d121dd308e075809889b7177426d4bed97ea148c5dd415f8bba057a556caad18312f7e1da86a517a52e3e0ef83a91a0a3484b22966326bd2e268a08a8485f30be460c4b15982a0ed458a4b63962e30446b58a6e965f077c2168425189d2c8e30185fb2bea1a02560c1df075202ec2274a6dac322eeca818a5a94a33b7477585871d85281e832907d0b0e3f024cdc6f5103a423c4cd86ad1b5e27b24cdcac728462892471ca2518322954a8c8b16919b38641408ec2916f0f9c1f6904090df21bc79280d91b9521be06e80d71bbd20e6769930b1d0d1f965ff95d518051e860a694b68c23101c9f8447f8806371a237c1df07e20f946c042f9876a2c5a077cc13144657dc536407dac322ee200ac6a70d4a2aba004c451001100361eb87ed0d0d002617c860b00fa0024ad284f30d7213d417c85fb0c164c6c004800d077612a400a84c500a603bc62a8d1919c232b485f83111a8903be98d844f2bda1f940b8816b021211bc1c4951c802b13cc17c931b0c061a642fd84f50d72580c3d08a8b002a1a1c30892c30e620e4c07784dc801b14ec006847f08de34ac36847e58172113a03ec55100f90be6228800905f213d427987e5126a247a3f2c7e50d5626523f2c00905f213d4279891e8f430e24a25891e8f3b418c9678fbe8e271ab455346d98a464492334ca6f27ba2c5a310cb2f075a2e220afc6310ba6274c23f80b902bd1846318847f017248c434342f9a8e60be22edd091126d16b63108a0c85f30d6c22882f9001256c42d6861106b61abc56045818d5e283217cc581090a176c302835f06b61ae4279848701020be43558611954e1ac45d845db8b02562c2c084850c0a0d7c35c84f301020be41ad84510b5b463c56343478c5608cc1a342f980f615ec17c92008b0313d4004847f2a2211ba26dc5d327fa274a237c631231a0d7c1ad846f09b61604acc88410c8216b43558ba28b5b16b43558a0a8b5b18a411986ab17662dc452d8543295e0dcc41086f88b03274c355893489b71144261cac70d662ee2237c35b29ca114460c446d86e22c8a004c451001211265da86ab182510660ef83a91ae2339c6c48c57278a32ca20acdff1e9e3a8c800872d1f0500261b1800882bf057c22643dda7a649e454743d780963e4a1aec41901950afe7d4947882bf1054a3e407d89225332004c009057e01f41eb835f24ce1994384815f098a062c2a8853b18aa3b9c7aa900b1e1a3efc41c888082bf0afc03e83d728e600241c4953706b60d7c93386650e1212a4a28815f03360c841ae82eb02de056c62a866d11c616020afc009071254dc1ad945106be499c61e804b097e052c097818302f614ec0af80cb12da13cc31d43d780fa0afc1eb4287a7a60a1c9ca43d786be00241c4834f095251cc69787e502b605ac0b7816707ba131462a8e6120c641b422d83d687bb067c6e9812f171e281caa78aee86bb3d3c7708ebf107242fa03ec00900fa51cc332835f0e120d741fe84f300120e241ee84c5064218ea1eec0090712136c31d435d80120e2403e866506be1c2461e804b06ba062c0c194bf064211221aec009057e0e2403e835b06ba1314261866500120d7c38483890642012c1ee91e7089325b427a863a87bb0d7c004841f07ba05348838d0687bb199438484a905d60f748288c7d0db2586c3a787510e7a36143d043dd9e9e36f441c81a286bb30f4025819b0996052c097896d220e32140658229004e14146b7945d16f6184476342fb9072453203ec2bf00fa100c00483890fca05ac0b784488543181c2fc94ba80fb0a8426084c5083e00241c482bf095201f40cb82eb02d605bc6d182fb03463d3c8f58ff485430a841ae43d18d7e1bfa1aec0090712067a150c2bf00120e24265814b009a25b4264835f06b6107c1a7812f033a05ac0b781671b461414150808b215a0834984822d045235bc71a8db11ba63fd471091c90b590a8626584c9089212fc97d841f0542113420a86ff11724834a2e91f51ba62f7c5288105171e2dec4ab879c85433e842248637099612fc7cc945c852b0a541508614857f1994ada800881df0134096818f12810036af1853a8013003400480ef02de014c2548cc919d24e7c65a40ef801203bc864800d0cca077c01b916109520f740ba8485083e34cc6d08ce91922360c06e90f523ae04f433440ef801a05bc332800d0012438c20596410c3215ac301964f02ea05dc6a68d211a0a3324648964710e10026006816f001102be2d086a5166900260068177001202bc077840b001a2b6c15f855108da0d7215fc0af07260df490680ef001a066415f835d22221074065435d86c614ea15fc009015e102c0778adb08d903be0049513015f00340bb80ae8187024c01c40af801a05bc06180fd001a030c0ba80af0e260afc264804d001213d4205866523b603bc30c808b041a176c9738e9d1cf102be06180fd057e030c264800d02ea1314026800909ea102c33291db01de18640458e35041a176c11592e7239236c46d288b708de02ba15fc0c30992131420f8c23057e3d5c7a48dcd06ba389a15fcc23018613240068175098a002427a840b057d0b061cc83e507a10afe6d2841f009a21bc21c80afa39236cc05782c1057e2d8a057cdb500aa068c8a687511b0a2fb41f28e53015e)) (q (ReplayFast.packedGroup 6 0x155c11d407d93b200fe0ae815703fa2d7c03e817d022e00fc28c89b101dd08ee0ce819906f244620abc03f02ae40a2077c17f02fa00fc2f7953b01de44620fec03f00fa05f46e5817e82af07f403e817d007e3aac1768e9d0d92055c7a99073200e05140d3874f0ea61cf43c7934b06820c2c109822122323ef483b90c30d19055e01f807d02fe07f47558e9d02ae08ec62a8105016a0d5460c8bf31826191416783430a161be4ab888208477146428b85ef133a1074a2a92d3017a433c2cd963e83fb01f40bf817d007e02cc05b8c3922320de40ce826d019502e63e2965a80fb056c5af803f2052054403e80b903fa08ec176815b007e3a743648159059e3d4c8399007034e05143a9878f26960d041858213044208647de90771f0e430c85d91fb219d0b3e74e92d5020a0d5460c82cf02323afc58b8379247243a41c8877f219e06d405289c2859f4904765423b82ae3a74a9f8a6c83fb02e4176807d02b600fc62a90251ea641cc74e81450d92401c0d387530f1e0d049a58213043a088410c830b1f7a3f8483b8f87217648cc81b82cf0b9e42b20abc1a90dae0e5407fc1190bba247a05cc15b0172179407f86ad183103fe3568c8c817301f4755803f205101f60ad8b5f03fa02e40ad9221007e01f407f80bb0302046411e863f02ae054411d96192a460e142918bed27ba2c341bc8f0521d20e2c0529306870b08d45f18c1917e6304c5c68c0b06e6194c20989c52aa908ee11a8bbb0bda2e8c1b994c11042526c5b841fd8172056c01f8c5516be01f61768f5320e605140d3807d0ea61b243c795f1200e0cec1a0830b042608647de92331f0d02e60ab824502b6054401f823b083e02ec9108181023604cc05c81fd070a3ccc6d38dec870b03fc7638e690a46540c5fa40b99b5a02e479a8da71bdd02e66ff8a6901723b1a161c4ab07d213a20fec5e5058607f211dc15b02a200fc11d8b5f204a57c4524423b83fa08ec2f282c386a62ab211dd07918e23ab41a98b5517e61044288870f1046202c5c6407d8b421a8403e41fd97c60d4c55941d3843a0b0a0e8ca9d06a6535a01fc03f02bb11449f0956f0b4100fe01f855681731aac6ff403f807e14f4283815d02b605f40bf81d1047644642248117023218ec1c2899d0986107c20b909d1f3a54d405c849725a600bc2d1822b22a206bc0e981b50116111c1f185cf0c2e1604a1982bb03fa17ae60c86a91819160631d86c916f6479c16f8b630b023b7c36d86a91e1a1d6489c8c0c8987499c0cb837d2466266c2428e0b1dbe535c26183551dfe3ccc76785eb1fd1130e5008c4d144511267558eff20423ccc7678145034e03dc3a7873d0e92047c3b58e4b032a40441b894e5183107460ad817f02fa02cc22481171362267428d81d1189d11260ad911f02ba00fc2618485089241b22f5c8811f4511263568a9c84db0b241bb839082bb27bc0ad815d04773cec20b80ee82bb3d3431d40ef82fe0de47a08f3a807f155c738817d188644640bf80a90a7a18ec7a6823b02ba045c4ce80ef082e427405a80b9092e4b4c01785a32522074c2238617007e0e2c15d81fd18321aac5dd41fd97161bc441087cb12a2112201fc36d06fa16047858f0d0dc21bd460a8a711632289c01f40ef8bd6499c0cb836d06fa2e2c37b80ef104220743e5908f03fa315c6d78527140107f65128b8d16aa57bc537415d847605f488c863b1e9a05fc7108417213a02d458d86910932125c04386d5005e238c0cb838b106607f4151815c847705fc88f8e21133a098c136823a9c43388435684c29c4338845534f4d82fe27bc1ca899ba7d6146c84e841d28cd238e1b6837d1d56238c4cd94e49887155c1bc8e7102fe310c79d84171e831074a33838a9e7705f428d917d29e22c6a621c37902fe05f41c882c904c6479c9788c429e1b20748478dae9e172ee43578c0a9e0b074491c4eeda9fa48e2772c3712be53afe1b88ebe9d9728941198c1918262c5c32288069d8f30641b98ebe949331c47568a4906e61ab475f4b639832304c6088b630b4a302a75fcbf30de62f8a756cac7157614945494eab9d5a0d4c7554ead958e0d544f64eab86a2289274ed61900fa0d545054e7182b6155a734c713177138865638527152537fe5dc8353154d372e875953a80ff01fc2464dc784c6415a6e2c0d101e6370617883e09b7b088494c4db981a20bc4a44468d9e1641cc7728db120bd0c963468697064936ce33e82d7184536c607b93689b5b3d4c7018da7a80e02c26b8c37321e1310e87581969067479c0cb838b01f205240748c43045a0b7c131899d0235166e35b859a852b1ab43558ab0847f1aec41940b9a13a12640bf80b5092e00bc22080b902fa105c88f86dd072a0e3c14a8c4719ae35c408d41fd8d221a745be910f287207f466b415d882e1b7431b815d0c2a046c11f8cd69ae30b8c08c83010452022a6b7c0d12921359e0a38f629a931aac35486ad155134be62392ac8c532ddc6978a60839f073c18045ad8c5216b24cec30125b21a7420d851a847705fc059823b25aa267401784970a35267611d899c9a5f2e7c58188fd179534ae5e58c1b8d5e306a683c67f072932d6acb8c36993b2dac1da8aea95832b0462a4c7d8c8a446a2c0c5811415258608d89608cdb19b460a4c5794162dc43288956870b48ec1c28eb4989f) (q (ReplayFast.packedGroup 6 0x329469e8cbf11023442006c68f0da2180c6b98c530aba472c139827b0bf6182c34c851509ee13e4004868f0c1a309444b82b12b12177c006880f009a4d1c8d788e509d215142a089068563309410b869b060a15b42b795af03be0ea4301860b0c1a15ac2fd8571261a5904b1491b1091211e4af6816b230600bc15880f1056631fc63c8d911716128c51a4c7f80260ad40ef8037229a06b41f2875119061ccc25193b498a731fc13d85650c0617ec3438d7300123094b14856d0ade56bc8d8821701c2225c1c9818d03be00dc0c982eb2166337463c8cb91e36336a44bcce11a8a322467f813f0026044c0d6427b82ea09ea004c4ef00111a560ef83a90d1e1a6434a856b0ae2592c6e44611856a453213dcd7304f6157c004868f0da21844a4f8c9c8c231a3c3688d7304f6157c0048c2502ee05bc203855f0c161a6444b8611299a2d7c6808ce31a8e322c3968c528c23157c308852f0aad32762af856b0ada28a4b13427b84f631fe34786d0856b04f40a18c7e84f735cc15a816f04f50ad6301856b0bf615b4515822b0d0e589a13dcd7304f615b42b782b5001256bc634c0430f09252644689c10f52235244bc68f0d2a13f4b03814b12911e160ef8ce91b1634146488cc91a9a08643c28258856b09ec6b9840b0d1e13e42ac83d702ee077c6c58d9d18ea4e5c62c427b9ae6102c30185fb0d0e085c871827b001213f213dc2b51ae615b42b784ef2b5e46c40bb827a84eb18342fd827503be0ea42b58c9c84f7077c01b8ce91b1632446648c59027a09ea021c04318d246c2108c21304223492088ccdf18f232e466c8897022134b613c81df0ad634b26b1c07500de121a06cc01319a203646204d5980264532643c49d0946321a070c01319ba038466848e583be15ac472892b075a2592158c6030c1a4f5c0c782b0989b31340ef4c5f83be0ea466e8c410aa6336c6b18c5e9a87077c01b8715229a361466e8cb9277a310268ac54d223133ee666820f199d33c6682820f1a4133be66a81451ab1085e67d8cef042e33c2633cd151a86337a021c0490086319a6bdc1df07da0fbc6c34d55893a318a69bd33d268133660ef83a919b134b66668cd51882312c6734d15828e05146694cfb99de349264dc047008a326a662cd15041e33ea657c07500de123a656c5a10d4a4d32651c58712cd214e776862d1dda48e486983210d8a214a650c3f7282d26362d0898d0b4e263a64ed6632c8e28325abc07500e6305a3b7cccf192e014c0ef803726461c5c3b78c2b16ad30066008cd30272325a600c13702863282187d049061e3002647c13902863ae2646c69305c24b12134c2691cfd31c61fd8c4e98df3eb48b88ed683ff020c0ff4c57887e1212627c43f258531361f283ef1af5310e01683b8983f32745b649c5a1960f6a0f1cd5b2212078a13fc27f138930561fa83ed20a9303610c82211f19302e01980371d3130061898f9e97eb037c9e54bedaa0a591456540cf96ce033c6e64b8ba31633424e3c2db138d0a3e329828e971300248d449c7809a271c2cc4b638ac618ea586c46124c1086e110821b1ed52a162c9913a8eef3e6c7608ec8827f04fc0a19224827f3cac09f8e748cc71ddc542444988923bea13fc27f0cc509be1fa8f6084bf097c137861495a3035422e926088933abc70d8ef708923bca559c3e507d24132556d30b14e129b65368e5894e3388c78e8eb51e5611247924a6d88b2117472a4a6981ce4302524c12f06f2067a521ceb71e4e3cb478f84491c49289e1f983ed1e7d082e1058209004a0204065435d86ba112a279c4f509e6022a2e7c5c5214115fe2e7857e8cc70a0c719458f8b1e198a511c6a514c128063528a5c938b3e4471d438b8aae0e2a2cdc5570b3506ce38781b28b2f168c2cb463f86fa18fa4e1c2f31b6d17662ec90970b2d113623e8631089926c69fc86d693371a94600495197560ed457d42578c3e0af41188256922b4c3caaa48e38a82474a46dcbeb0d4a2e7a222c445183d21065688b889067067c7b2819c86b30d6449c839490174934430837909f213dc5f8891e8fb32a341da8ade8eff574c5ea477794860ed45404723abae2e5a389cb990d4a2de22f7c5c50bde47ea37bc1d92c2d1bae2a492048dc348b48f7839509f224e236dc231082643e4acf468da0463b4425690288cef0f2c3ec46698b461632218c40f086118fe16890fd22aa07942d187771081185e32d82d1272517fe35587128bdf47c42cb45db86e6176c8ca45ed926e42446b845d79a8237c22cdcb5f205116063348c1889d3351c6378d2d195e112446d44c396f640ea224c0d3222d10762ff86070d010e2e5af9024870b0c0c167c6930da10a4e34886d084db242c47e887884d3084c10e8f96819f2d9c0678e26849b077c1d48eba84873cac73a82f31e2501fe043807e82bb036410e815c83fb175c2ea808a837710048ff415d849a1c8c42c41578d764b8a08bc4050c3104560dd8293048503be076867f040102de7508263004a509a059c6771b6501f60748269013100fe03e803f03be0ea42fd86eb151605f40bf80b301de4474af68c8f122a29cc08b80531d56356466a8d55194634dc65e40b383be00dc2b68571016e2b040598ce11b1e331448a8a73002605141f78115195a21a49b0937d095e0c2c1068d7d040e244465840efa4ce) (ReplayFast.packedGroup 6 0x54c0b9817502d24c441c7827319024b54133415383c201b410d93110ae215b41c787f1056228ac398846f0086064c0a9421b83c228ac0bb8ce91a9a3414648872d18b105769908c6703be00dc1d48ce91a9a3684b318013181a1e8a036c06d04ea2a62036c27503c2001c13b817302d201b464092d5128206541c7406d83be0ea400381e104ea09dc899816902e601b400689fd006e34b4009815d263213ec02184c51842300444782b282bb09e434d83011d56357410d815c82a7014c0a9832e80db0034301869b0ad615b4b2c85e12caa19943c483bb07fe09dcb1a804302e60c04755806c84ef003434d8a2b06060442036ccd5002601b213ac16f03c258e40ba8007001a5864499878484cf06544a042118422342410e8d0a83c30e540ba80e1872a078400380e102ee003413a92150d290786003800d01c2102c90a8c16822331ec56b40e18c0617ec08880e1001a15b42b585e10c0617ec683868681c3180c2fd80e102231a0c48440e1801a180c2b585fb0ada1784343873102ee0364006856d0ad6178469b86030bf61a1cb10822b041a16a433281df006e31348d88d332c8e4312003c00701c20444988855f0ada15c4633838f0fe20ac46748731189a010c44b40e182ea001c088855f0ad615c40708731189a010c16d82d70776077469b88a082230e540ba80070abe00340ef80370c0617ec69b80e109021a0c60b85a90e6208341158c4d2362029c06c87190ea60e54003855f0e62313469b816f035a0442070c55f1211001e070824d0c06001c00681df0ad617ec2b681e12cb21a046d08d8b18b22294213889283c3038430180070bf64acc1ca800d0ada15ac2f0857106b60d7c0f0827481c305cc00385fb02ee180c006869b0ad615c405392552cb20c1c44d40a782ee0e52003c5351af600340ef856b0ada1b94003817502d2038413380a719ba31046968cb919ce109cb1a809116b2091492440a784ce004c05342679af60034301856b0ada1784b2a86650f120eec1ff96350086319c455805319f6350a036cd7b03be0ea46a98cef00d9029e6338d7b0ace029c610888f0562326c6a1415d9a5a077c1d4856b1aa633bc16c88ed04f50386003817502d21b9429b800d0ad60c140708c4119aa32e47b68cd102ba334a070cc670c1a17ec13b80e11af606b43a88d8504ce1064a6d8e871a86011c6228d0910b232ea20cc5fb0c061a1400681df075215ac2b690eb0d9e106422283531595001e372800702c1242600681df07524c7446bc76f2a090c1600686030ad617ec2b686870bc1001e372800d0c0617ec182963906b6226c69b8d7b001a077c2b5856d2bea17841ff86650776010c4558cdd1882336467d80069157077c1d4801300da33dc7278d3a91371a045f643058dca15ac2b8835b06be078400686030ad617ec2b686870bc209d2088c69b060a3644088476f801a15ac2b68bbd0edd1b9629a817702e605b42b5856d0ae21b9492a889b24ce0e3c3f88c610f0922860ef803719d233c46ac489b8d3615ac2b89255060e0034301856d0f12178463d93211589225e0ef80371ab1224e5ac8b5a80db01b467d81ad0eaa1f1423b8cc480db077c01b806d229a1f1c23b8cdc8edf00342b5856d177d029e305860d14e6064405346e5801a180c2b585fb0ada1a1c2f090c92c55184665588e489eb12746ca44e9893a242223ccc8703bd0cbe23782b11802334c3b78ccc85b3077c67985751ab90ace8a682b18562088410a8d0a8563352c1098d1e84f7077c6ae8c49197a0fc43b6426783be355c6248899197905865458178801b0034133856b0ae21a6c0b0830124aa183451d94e72c6905860b08d73003a51441338c8102c2003463d88a102c235cc449856d11560144277915b11350586133868f0da24c446b9840b1476003413d82b102c2077c1d4911d0bf61b9c70242b18d360c0c180814d05b10586133868f0da24c4451d800d0bf61b9c6b981df0752182c0b093030896235c50e814b016a05b4084416184ce320413d868f0da24c4400685fb0dce35cc2b685710ade0ac427a814d0a7656bc0b08c688563099c34786d11ae6102c48f8a3a84f7099c34786d11ae6102c51d84f9123d09ce13c81df0ad6357c6d08c5918963412133c00d0729054e0ef80370c2100360ef83a904f609cc0a9868f0da235cc004800d04e6053420584fc801b003434782b10ada15bc6b980092b5e0cbc13d8273029a1a3c00684f707ae099c62f81670c1a182c0538a7300a6010cb1c8c011842223c159432f83be0f941f68d788567077c01b8cf1229909ce006827b1ae61a3c139913505634c44368427384f635cc00482732c0e33d2139c68f0da235cc006826704f605ec27c868f09ee0f5c2b6856f001256bc021963903be00dc988856518be368c0c382b51842223c67890b284cf13dc27c868f04ce45ac00d946682a705c4227400d84e635cc004800d02a60ac2139cd7304f60ac4203800d0012581c27e814b04e6077c1d4844f02d657b408442739ae60024006827b2c0e17ec3728d4f04e50ac6139827b001a35cc0ef83a9223a002422896071a9d09ce13d8d98801b1a3c3688d73001a059c2b6856f001256bc0ef8037263e085c0b880d906b643ac60093232c920cbc1398cd119b632e46209313199e0f9455a4273a646077c01b914d07ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aac322890d224a49345b795010f29136624a81fb065511ee0a9924d035510662e2863923e50ede88c830282a70edc355853517a6054c57f8b3b18661044313837108320df454f8b73141e11e61aa83468833297420c8235245a0d6c5e38395057653221dbc6ab076d0c1e1838a82889f22e491683db238a159c36b82bb0a7a168c67287dd10361f2c337846914ae2bdc8b38b92876f14d428f83b706fa2a7c28f9217088a19148928aed1ada28121dbc3b7089e2d0459e846f876a2b92227c44f224a06aa1dbc61b076e44942278b2a876f2c14531844506de08d491691c505760eda227c8b90c362de45768a4f176e08d4ace8820888b1ab455844378b8a1abc5fc44198d5a2aaa1ffc6ad15210f6e1ad81a9072a1b5c08c80a4877726c41ca43b79682298c5828bcd0822532219ec38110660c149eb8f951ccd0cbeae69122860f1a945314305813a4f5a16cc37109150afe11a8d3e800f001c95b41e3800e078a15ac0071919097e003825e80fb001c03e42b3800e3a920abc00702ad02ce00380b28563001c611428d800e4b1213dc0071cf509e60038d0e8133001c04c4277800e0eda13ac007086d0996003826484e7001ca4040a3800e028a133c00723850936003936c8437001c9804103800e040a10bc0072529084600390d483bf001c30a41dd800e1a7a0e9ca530d4a293a0e2c63125f106ae35086ab17ad058635686ab1549057658f8c3082a72f7c57f4113a8ee30ca006c3ed0019044691b8b8882131a744dc4105826e06aa03cc08900f1010e09c8042802b1a8400a40e1a21a13fa06dc14510d1036620388508107037451f4079810625c2036c14303a5015e29f8dce8087084c19e401384322b62006c42701b64e948958476800f00342b680430026013c0288b57000e30ac4c7400780260034021856b0ada263400340538aea267a003c00d00262d5c028846f009a014c037804f008201d4021800703be00dc1d4860b1b2e32cc03c813726b232c48a640138086001c00681df0752004c036911d080e2b6c003806d03be0ea4af68013223a101c021800d0a0a052c54581088027010c006856b0ada32b402b80070086077c01b856b0bf615b46cb8ce71b26004c1f7849d028a2ec449989d917462c845dc8c551582149408280d912c622a4254880d1b0103662b58571041a07140ee8d0280af001c021800d03be0ea42b5856d0ade1784036841f223a11ec98885a907b6319c10885a10d4a2ecc5b88d83073222a41e5801300ae337a036c00719ea010e006868f0d32010c06c806d0aba044a036c00d16ae0144026800703be15ac26c815300da11f408888e515aa038429383ad2a2a26ba070c01d003600342b589a5129a169c49e406d82a6001c0068b5700a2013c02681df07521a3c30180e100da113c658815d0ede549c24e8d17159d0576237805303be00dc6c98cb309d236020a9c4d9001a2d5c028804f009a001c2b68d971a3235f48c28ca281b300340218b570c0617ec34080d88227580cb02411180a201340068b5709b2239456a804f0ada23cc478821709c6345a06cc043000e077c1d4911d009a014c0068b5700a2013c020803702a601e40ae8b2f084a32c466e8ca9026e40fa03cc04b00a2001c0ef83a9223a00345ab8d8918e61094ac388dc80872c8408980d90086054c0b085fb0c061a0c203891f0d1e1a6c2b68571029a052c5158079111e04420b0c0070c1617ec2b6856f0436271410d855d0d1e001c00681df07521a640b084a319220534a1084dd2bda29ca10dc40703be086c21687ef18b1086e006815d2a09044e67480d900861cc42ae8013001a16a48d8962104560834042856d0ad6178434c868f03be00dca108d0709ba0d6c87582b5229a06b41f28cf91a7a044c641415d801a15b42b58b5916b60a345b040d98436180c2fd868102a6001c0ef83a9223a003406c815d2a09086e021800d2cb20c1210bc00d0ad615b499441e1884a11da0aec00d0ad615b4222876f114a149c2918b4881b3001c4ec40438436001c2b481e1090219943988c4d0c0615ac2fd85711516093406c817f1a0e1a0c021925502b9036600385690cca1cc462686030bf6036434180432c72057206cc171000e158c2b48731189a00340ef80370d1e1a6c98885a9184a03646338217236e46c444b8d1519be336c2748c96849b3134003800d03be00dc2b5856d19c235f46c78013009205148a6820d0bce58cc6cb421b800e15a40f0847d0e62180c2fd8a8b02fa054c23c821b0d060afc6748c7519221ec4664421b9a6e313400685a9184a46c445041e183be054c27a8161801a235a0a9c0071b3103860268051001a2d5c26c88e515aa15ac070806c800f001c0a9800d00e201d4282800702a600345ab8051009a15ac2b684d912be263456a4153800e0144026800d0d1e1a6429a81532c06581430841538a6a00340038b5700a2013403a856b0ab2156c59184d900da239456a80e1aa4e22944d4406d89b200345ab8051009a15ac2b68969134626dc1468ad4800f17ec07081750dce03840f08007001a01b46769311001a58ba036c0e102e61a6c34c806d0d1e03840b494ab000e093429d40e181c2086c0b0411183be00dc6748da11a422e3c00982b507e21d7c53b40e1800e03840bb856b0ae2495434d8307001a0442036c1e100da) (ReplayFast.packedGroup 6 0x4bb423e841d0a6a113431884470d02196c8a481c50a6615a4277852b0042517403d82630ff21b440e0825506aa0eb212ac96f111a276c49089c111fa23520e0c47d0a6a15a429591490c621a04976841d089a01cc32d84470042517403d8263003e076c2b286d1242e0db43fc81c10a7a02a432082bb038a14cc4a483ad04aa1dc484186f90c4b1aac4ac452ba5da11f429a856909f213dc48f43ad8d6e1ad435c86bb1092218c41d8857075a20fc318884311fa20d432d86690d010eb6423806f0036107c05e86b710ae1aec41d86b91092008403a83b90af628341d6852b0796210a295c051009e012c7288faf1bea07b429543bb872a0b4416d82dd0775185621493c88c23019c0d24517a226145a306c7510e66003c359928e8c17023c06b8d6f21ae2b4c3a887530caa36143c793d301560cdc20782310c56084c3bd46038cbe16422fdc31318da4dca2face39062238622eeca01186517160a18c3c8777248c0ff83bb126116a60ff8562888b089422245a78b4215c635280ae8adf15bc1a989ea8adf287c1a88abe821f03cc251810e8adb344c2b444f5871e0e541b6919089e301348d644e987de036a057c4f1154e13d45da856d15fa02bc5dd863b0c8a11445dc8d6d141615bca8784e88adf02bc2b6863b08a22ee452d84e9015e2eec27a8bb50ada2bf45db88211036191431d8451177235b450584f1154e489c37b85a3285502be27a8bb5015e51cc1b4922a815f13d45da80af0b4115b627894f1154d13d62b684f517761a8435485a114ea2ec20ebc1d700f513d62788aa706b60e5449a84f1154e15bc2b88afd06e215b415d82d105ae296c505865306aa30246bb84f48ae30d6c3fc94850bba247c1ca456f8ada1a842d0456d977213c4acd8aa689eb1ea4880892d176513c627884510c4913c635385a089d31aa45d840afaaf6168435286652afa0d8c8cd86e9216217845de8b71090a02bc234907089c70d441b9834689231874a3d441b8922106c88840af8a6e02ba26cc5372c3111e62288479166a14dcaba86b1152111ee59a9579167511e605783630a6e4f8459b446d88da2d148578b4288db1aac599444f8a9e48d2222d233159910ee84281930df510ce21d843303bd04ee09d80f30ffa127c942443789da13c448f43db86aa28c2197c189071d0cae197832b022613e427b855906f221841c7835902de06721acc6bb07ad0cf64b69168865f18f428f832b022614d4296832f067a13e427b891907b61aac5d78b41088a298c20883590c9228541aa91812ae21e621edc6ab0c8a186c1b88bb71ada208440e86ad2242423c38686e307b617d41a2959d13fe0d641ff43db94120d64552433d867a1aac582433d89de19143558ae515f6243457c432f89c60cbc3558ba906e2122c5b9432f8d562bfa02bc3cb00ad0cae19584f909ee157c48f95b1238a3522195c80b03ff044c40980fe83531ad48a140ff8a6e06a40ff8113065603fc65a432b8a6e06a40ff8ae30a6e06a426c81ff835207fc29b8b030a5a2eb428f84e883ff06a429685370a6a07fc3f28c1f0e46150c49441ff822614d40d4852d0a6e147cab09523108207fc07fc3db01fe159a0ffc1ff15ea2a3457584f513f507fe52a81ff09162cc48e99237192507fe52a8b4f170e29ac50f8abf2be618ac0ff8be0835306a40d58113035214b429a851f065653dc1b686ab12a20cbc2458b74865706a429685350d5625441978b0106e20caa197c3b515ca449c576432b94222dd423c8b3c8353044c195856707b606a46a4432b822606a407f8d4885b31aa459b40ff86b603fa0d4c5d30dad03fe0d4839501fe25ca089c113179e14d40a9416197521a9461941538a9e5194ac9856729660cf2089c52d0a6e054c0898bfd02c214b429b8bad249a0afe3528bfe82c314b429b8c030fca48dc0b041ff970e103c42585a3086e0afc5fd41618a6e14b458983710a6a2d3c5f0816114d60df490b8a9f170e2afcaf98a1e82c32f8411a8b8719261ee49168bfa822707fc29b815302c22f4408995010d662b72089c1ff0a6e054c0b08bd10a6a2da461a8be90a8232643ed870f0f9a208c49b8a7d249a044c5ca879f0966530c61441ff8a6e05840a9851f186a11b4ab4416182a614b429b85350a3e113c32282d903fe11ec0b0832b168a56a4598432b992631f20ffc2d906f20cbc2a68a49100a04bc363947f013a1a7424a84d5065607fc065432f85b20de422781530a5a14d429b851f249a0cbc2b68a4d168a2dac1b990348adb1914208856d1926474a2b6c64522460dcc532432f967e2e7c208832e85b3113c0a985370a6a0b642b69237183e1c8c2a18c7c8adb14dc91b877e8ad72ddc5578a1309eb0d441a342d989ea14b429a85370a3e324c63e8aeb05b22cc227ac5370a3e2c0c274c37109162dda227c153089e14dca788ae30a6e13663598bd8889f14dc5ec844f06fa485c26c444f8a6e32d429a8b6d17b2136430e844e89b31acc5714161967e20c45cf415382c2054c29686ab175111ee2a684d9100905860a9847b02c1136634e86c7025e0e0ca9c84d888f714b492687f282c3054c296847b0d56191457d89511ada28243548161174a1b4c34992f288f714b43558bae82a7054c23d86a1249a30ca271c6ab17a511ee23d84e30a3e14d435591251655138e23d851f02a6)) (q (ReplayFast.packedGroup 6 0x37c09b809d034a1d3c3a8873d1b0a0ab49d280ad1fa6107c9d58fd908423f9442a827a884302740b485591df236c47ef42ad813a024413dc1691df1097e79480df026e3a2c0798201834a43743a887330a1507de9e98a8f272a023c210842b214a02aa09dd4890d664372058c4df1d1603cc06f939f21ba12a425786cf028102767f18f29013a07dc2ae80b11fbe3f4c2a691f10d623f6474584af027507de1568568816300dc04e8f29026e01147f1855d1fbe12741f780b11c8203449c681a5229a3a2c3a887530d361f4c6f08c6302ca3be47e4833326c102c604e855d1fbe3ca408e8d350316039c77c83c1248a378425484af012a479c7ec8195283e0fec32f90cd016205f437e825f054a09ea058c171286502767948137008a3f8c7f285630aca08042948e4101ce02747e9803703ee3a2c0a6816502ce1fb46f0820d01ae23bc216914d0ea20fc41f28d851fce3f640589389049107de09b8cfd021d027634c809d022f069c3d38e8a813b14a4720809d026e3f8c0a681650fda3784106803101ae23bc3aa81f71fb212c46b28fdb022e3f9a0fbc59127ae06f42e381f68a5304dc7f180d125921d3c3a8916f1b0a14a46f0808f27a64e549bf841f08c23f4c9d58fd88a5304dc964874f0e7a03440b28e8b271a1ff489e84b127ee3f62156cf29026e3f8c7ee856501be29fc3a88d850e660ab477c818b1c824f546f081651d164e34285c6b3001d0ab67948fe31fba159429e80df02a24d84156850b0a52037c9cf84a9026e29fc3a8875b0e9e45bc26f9371146649847ec84b30caa08d41fe91f107b21f3c7e983970fc610941f68577076114a67208565023a065444842ad9e5204dc7f182011fba29fc3a887670e9e1d2477c80df26c218546f087550aca01143b594091c82012c071866f2296083449882ad0a92153c0ca841f1f9e14a41b8899a855b499c8f38195153d080677c80f71e523f8c2ae8fe50a1208046f088ef01223ff2100c55d023a34d410082a7833606648f382a7055a085a100cf291df23f8c2ae8fe50dc603ac09b8201017a009c046939124ea3f62100cfe31e523be4203855d1fca1fbc37180eb023a0804319885526c23f64028829123e20f7c28b8923029a44f437d8ba1076a2dfa319c2451df23ca4068868f1c8205348f38e8b02fa3f240cd82a904d63e5c4388f688403157477c8f29023a066c2ae8fe50c6621740dc8fd910aa12c4068820108da390408b95248dc712a46a88e1e8d6310047f186b11bc210f40b28ef923e23f641f484af248a11b4293852123fe0e74a52851b23c22f82358c14501ae06943a987d323e23f641f4869f895e30143528d1c87833f8c0a280d7034a1d4434d8fd30e9e1cf401893c9083e0f0476280f7273e4da484f43c1878205140d28753032201548a68fc9281a20dc9348fe68d370fbc24e9384890b3f8c7ef848502ca3a2c34f8e4101a21a6a34fc18b03063f9476284ad02751a6e7ef8fe3090a0594745849f02d64e347628595830a0e42242cfe31fbe05146f080d7034a1d3c3a8916f1b0a1a7c34d8fe50ac61ac4720808f272a4f4c9bf8461083e3f4c2428fd90b2a53e42c8469b831a1a6a36dc4a9095e1b3e8f88fd88d631d4c3e981831d8a27342568fd91fb6107c48e469f9fbe05147f180d7034a1d446c28fdd07e64f5406d8e410316060c791469b9fbe3f8c6f080d70722059c745849f271a3b140c38563015d1a5609b8e8b0d2a3f949c681a5227a1d3c39e8d0d0d3312a4258810d1fb11a56203855d2c361a4e7a5874e8d1f037c0688fdd0fda390212cd37704b11a1e0b68de08d0b00b49824683883e109c9348fd28d033a2c0b28de08cdf0fcc1f383ed1fbe3f647e984c123e11906068856d832239021e0c3ef07d23f4c7ec839b250d096625f81dc8403034472082ad23cd072e0e58ba50a4e2fe20e5c52522b9045e20f822d1f9208ac7b482271f2e045c7e9842d1bc2072c3af8cc28397499c12281b104024b1c7454117883e02240e581170ae60f02100d26702e209147e582ef24ad072e1168fc904563da4042808100e6022428f87630eca1cdc1e081fd0396080474582f304b2003c77c81831d8908061168085257600ac8e2811a839708b47e4814304563da401a82271f2e011c10680811fbe15b41008fdd07e6037c38b4117845a3f241158f69044e3e5c0d8820d010a02040e581cd048a0bb417992671d16045c6f045b382e20e5208bc5b30496045c20280a9220e09247948f971f92059c0a18ef921d6046c762802b01e20c441dc92b9083e1c843a645b3822e02a478c8f5f01ae19041248f6902ce16cc7b8888121d63af2320c22d2a424542313c6d7213216822d6c213042a403a299cf571b4e381a295c231057a228a278c55903fd0eb633f8568838b0714425425597b245cc5e541c58a9a07142ef85c909de159c4088996838b13bc2a684f0838325f4357892e82bf11f43ef853308fa07140e085a3075a14ac0d491d109f2137c2e980bb0a6a4bfc0af95410a7a552412a86270b5a18ee48786af11fd16b62d686550c76259c4a1897f10ae148c36d463b8c762594357892a8c771954653462790fa1abc43943ad875a14ae0e085d30a6a22c21d6c6bb0382174c23e8605127e0134010804f0a6a4744aa0945d17e20c9ca3082e12b1209dc1c4956a8383) (ReplayFast.packedGroup 6 0x7f61888084828f3ca4464916f0e9e503c7e4413b9f92050c0d14085826e4992031c39302763a2c7e480631fbe051c0428ef9030a06340c48f291d8a3f9472084ad01a207d664f8d0c8277018c0428ef91e5205a42424063810a3be411180631f9204ec2648ec50272018c09d84c11fca132476284a9010a3be404e8f2901ae13140c48e41011e00e47ee80d70102022486b93ff1fb504ee04e8a28810b3ca409d841f1f92050c04287b2822f0024514408583ea3f240fe8ec50b660214044809d1d16141451484a90012045c92741fd83ea018c04e84c9145107d609d841f1f9208347ef814703ea3b14794827b1bc2089c7f181fd0ea21ccc92d85b31d1509ee9e48f28844f107c21f844302e63f747e981411d16037c7e883ae83fb3ca4153886483eb3ca46a88fc901ee027447a83111f2e089c8df86d70b41064621f84431fba2fd47e9413b80c63f240408089013a3ca40a1813b1bc206447f281f5123a3f749e4842703f907d67948091013a390401c827a832307d409d8de11e52018c106809d123a06447ee8ec50cde4f120facf290276378406b80311f92050c1068055229a390479480810112027486b8c3d0ea2361424381f50e9904ee09d8fc91e52050c031820d011202749618fdd01be29fc3aa83e500aa4f2c0fe43e5a4ce0654759413b9f923ca40a1815100c602247f283e51d8a04ec7f185090a2e02744ba8977168e083404492c317063f74235846722990f96794815100c6083404e811d033224747ee8bdb03fb4eac7e941f588ce3f72031cf291fb201247e4820d0286018c6f0803101ae07d42f18fdc83eb02240398081010a08347e48fd903ea018c6f080d70062012404e848f09363f9c0fe850307d20f947ef93ed1fa5140e06b80312b4d126e7e4814300920834837427b890e3f7209dc17702e63f2c74582f129120344720818f06863f3a031c0a71f92050c0fa8fd900c604ec13d40639f92050c0318ef903ea3f64024820d0112027428392c31fba0f9c06f8a7f229a1d3c3a4940882770834040808923c2482ca14813b09363f4a13dcfe3013a3152031c063044737840b5839480c709ec7ec81f500c63b14794815b090a088c7f180850102022404e80d708523f7434a848f02ce454c62a427b80c63f640b68f291bc23b1404e80d70a063f940c6827b0989140e06b8ec5096213140c48e4108c24e5439587411a1a05a474544c59d8a224485f425f8f260bb419b41f59fb207d412f8f291f92050c20f820d054e3ca49e481a51bc21d3c3aa916f0f8a126c7e984211fba4dc49c08e4103223f9224dc049006e0f948a642a79e52034407ec0fd1c8107d60fa841f1fb23f2469a8ec502723ca41118ef909363f949e488551bc2037c1538fdc8937107c79482231df2126c72081950725126e76280d1273e3b1404e827b895212bc5148fde84473ca47628fc9041a0214044809d090a088c7f2818b031a390444880d1129642fc36484a90a05088e79484851f9204e425882231c8206247e78d5112a9088e0428089013a034496486931fb61a020facf2903ea3784018841f1fb201247e4820d0286035c1118fdd08723f4c1f2876d1df205a482c8e8a8447035c0188fd900920f9c3b68ef928a63f646eb845904f507d620f8fd900923f24106843f08863f747e983ed006e3ca40a180df093613143858f691bae116438e822b0446479c7f28f9722ee09f40ca8191112207d224dcfd9073200dc1f680491f92083404280810112050c06f883d0e161d6c38e94a71fce18647cb81b1098a375c8f3827d0935131602483ed006e0834a29449b9f9208343ab81ef1d8a0c340c78fce8857059477c4421813a34e21e0c4ad1df209ee0c58fe484d30514ab1411785e23f2a04ec09d055a3ca204ec09d1d8a045c12fc0631df1045e7948117187a097c7204117822e097e04e80fd1d89045e08b8fe304be3f7c13d855d1fca14240a88f29013a3b14720819d01264b24230874f1fb21d2438e84c903724eec0aa858506160c6c0088f9704d207ca13dc1171e52097c7ef8fe3013a3b147ee856501be29fc262874f0ea21d548b7875b0f8a09ec0c981911f9e39046eb934f272247c413e8289005a0e5c7e98f97084a04ac1f683b1150a11dc2da8fe684f7045c7948fdd14fe1d3c8b780df0aca027476292610ad9097e7948117013a3b1426f85630c8206943a9878f04be3a2c68a830b0ad205240c3819303223be47e78e41078228cc6f0828901d63e5c7e4941d1fce102430c425f89be045c7f1809d1d8a127c79485630c82437407a9080822f045c794413b81ae03446f092671c81045e04e8ec5022e060c77c825f1d1603d413d81771bc2035c09d427b813a3b1408b818f0721097e04e8ec5022e063c0ba8390822f0274762804d1c82034408b8ef904be052487582ed04f63f742af811303fe265c185820d2ba23f2213dc17302ea024c13d85591fca00e4156c1431f9109ee2328de1013a3b140268fdf02260514607868927921a0c124425f9c82045c77c80d10a6a3a2c7e2813d034a1d3c8b7926104be3f7422e8dd71fca4eac2ac814084bf0274762804d0ab6157c7f281ff0282118409786ce822f0274762816f0b29030e09e80c2813b027412f8fdd0abe3f7c2ad8fe5095a3ca408b816902e6126a12fc25f013a05cc6f0825f1e52))) (q (q (ReplayFast.packedGroup 6 0x13470c80511cae12bc72e84a9009e38e406181050f22010c3649604820b014472b8e5b009e01342fa882b1c3238e410981390209048e0268e1900a2395c2578e5d0952396cb0280511cae01340278e191c72084c09c86c90d76010c193879105c220a408240fd9cb601340278e1900a2395c71c8213027200dc07e80430f22041644f8e2681fb00dc0288e571cb60f9c0268e19009e0c9c17085f51c72084c09c801b0042015407e82ef1c62439c174906124be098c6d540fd80a2395c1cc803707ce1a740278e390426013470c813900e631dc02a8e4d01fa38c49468f670e9615cc92f8dab0e2a109c8f440fd85e6548470840c380a2395c0268e19095e397403a8071095212c45518e62817f494409140b185ea003a004d20d00121eda04fd3dd018d02763d0800912d5026e212875880ef4b04930406b8e8e1cf43eb874f0c22139a031c09d1e5202fc72080fd1d8a018c7ef806b1bc2035c04d8fdd00ee3be40c584851fca12b404f891d087213a47e9409f80c63f7c07e8ec5017e390403b8ef903163f942568f2900d6378406b82231fb101de05f8e4101363f74794806b1bc2035c03b8d8500c63f7c07e8ec5026e027407b874d083e24747ec8c9f26d1026e03580771b0a018c7ef80fd1d8a3ca404d8ef91ffe1b6c4d5409b80c63f7c1f98f2900d6378406b80fd1d8a02fc720818b1fca12b406d406b80d6026c7ee406b817e390403584a900c63f7c07e8ec5095e3f648f88fd300ee1d6c04e891d087e4ec420f8fe3072e127422a409b80d602fc72080631fbe03f476284ad1fca06547e7818b1df23ca4058817106863f2a035cf2901fa3b1409b809b0e7a1d3c08280bf1c8201ac04d87470fae018c7ef80fd1d8a027448e89cd1fb101ae04d87470fae018c7ef8f2901fa3b1409b806b1df226ac7ee84211fa60fbc273406b81361d1c3eb874300c63f7c79480fd1d8a04dc0228485032201ac273409b81fa3b1404f8f2880ef03f47628f290e7e01dc04d809f8ffa387c2158e8a81371cfc04d8fcf01fa3b1404f83131f2e01dc3a880631fbe3ca409b80bf1c82027469a84af1fb2479c15282ab0186041653f8fdc8187085c48e409f80c63f7c79480fd1d8a04dc05f8e41010a0f04092409b80c63f7c07e8ec5017e39047948189032a3be44a78fe480ef3ca46f080d70ea204ea031c0fd1d8a02fc7208063013a34d40828fdd0fda05347458fc9013601dc9958fcf06223e5c154809f0ffa06547ec84b11fc9027e073891d14d218c404f409b81fa3b1474580f31f923ca439f873d0e661d3c99a8fcb0282035c6f0842102d63be4061809a828303f476294131e51041607e8ec502823a2c0798f2901be02fc7208147031204147e74147828e3f9407e8ec502823a2c0198f2901be04dc0228ef928264d8442a939f0ea60c2c7ec84a91f9238bc4408fe721863e5a0a3c0fd1d8a3ca406f80bf028e39020a0cf2901be03f476280bf1c8205047f281478316065477c8fcf01ee04160828fc8828302fc72081411df2059c46f4141829a3ca407e8ec5026e02740a08de11a524f24254842712d63f4a0a0c0fd1d8a02fc7208f2900c6038c742829108063f647e984b127164ac470f40fd817e03f207cc4ab01b5030e0bb913c817f030c05f8ef91e52034404e8393030a06347628fe501f205bc0b3816b1d1637849c68d41227a586423080090d9d03e605f8ef90726061476280f902d23a2c0798fcb1e5203446e08fc881f33f2c79480bf1df20e4c0c28ec5026e4b243a8873301f2059474589d71f9103e679480bf1df20e4c0c68fe5030a3b1409b8fe325921d446c2874f22de030c0688de10302023c9e3939526fe02b407c8fdd08c23f4c20f84071fb2131c61f40f9813a05a40b2896b1fc637847e9808f26fd030e05f8ef91e5203447ef8485028a030c7f281871d8a03e4254816903ea3a2a07cc0bf1df23ca4242816d1bc2023c0618fe5031a3f3c0c38ec50a263f7c0a280d1013a05a40b78e8b1f9603cc2fd8ad307c23e5c13e82f50aae3da484285cc81873ca47ef8145017e3be424292c90e9e45bc06190430d0d030e7948fdf028a4b243a987d30ea236143a7916f017e3be4242851f01a202747ee816d1bc2023c05680ab128e4e5431582310caa11840b18fd907de0fec27384a9095a0f7c762815b08762d7a05fcf2901863b1409b8151017e06641c980d1013a03e41c081a30aae1d3c28387490ed503e60618ec51e5204dc06884a91cd9030e79482ad018605040b98de102ea43ac176839303263f9407c814906da3ca469a8fc9281e30f4305875108c20c2c6c28fd902624cdc26684d1056609220a0c0c321d6024c794839303263f9401c8fdd029201340a88063013a3f8caba92c90ea230f46c284611fb20fec045851701d631547ad8de081873ca40688e8b1f1e3a2c794813d187a3ca474580d12c36051c32a8e8b1e52026c09e81512916089c76280f5012602fc3a787510e9236140aa850701860db40ce853d04f6375c7ee92ef1fbe050492d8421220a37843ee874d2a164cda13dc09d099e155c8f8843b03720502061c0931d1603d43a7874902aa104c0a382350ea2361432a82271d8a3ca404e8fcf03263f9406184610a123f747ec8fe318e237843a693370c562064a1142279d1618347458f2901a2586a111c3e901b5) (ReplayFast.packedGroup 6 0x22f443685ed234e45fc61e401980de014400d804b009a374c492944b18720de41be81511109005e00b80191215005e007801700a2012c0218381047100661c088c1089e070200bc0190d42005a00cc0c106da0064443844f10f100661b7836d2a1a014c1b6844f0cba0134039837b1195005e0608019002e064432e8289111a21fc321827e8513192413f8920802f0064060865d003a006c00f802100e601d436485e910da580432e80170b56244a00bc36d009e012c00b401981821974026807300320644323827f111a0dbc1bd88d484ff0a24027804b08a2466ca8d8363110e23cc4c0894d04fe08d430e83430a1d0a260378073248e0b7a0c8c2a7139100660c8801913920d9c4a286b3115d006632e828900e601d436485e900310a2636489c1241613644a1419180e6197403a86c90bd2030403782df0322006443f8857057a018a0c8c36d13920d8c1c8401980a2012c2d58019008503061b6865d00a201cc03a8bc50cc21afc35a85e9215603044e489c1124225bc4e885ab238d03061b686610d6a1afc350805383821682007c0c100a6003c144898b0d82064445e836f10d90a264928373055621b2007c053018219940288021009601d40219031205e0f9c0078e9706d6107c15283b92059003e14482ed018240c4028902f07ce012c02180d5009a3b5c0298665001e1cdc3e2847485130304818828900a6548474b8051205e0f9c025804301aa19948b1804d1dae1cd4356800e86d7035423987bf0f8245bc6c2926127a63c0c0b28df2854b1094213903902e637ca144c0530ffe2482029c20f0096010c02880c104720a2415282ab111a1144029434b8096010c028804d06950a9606082a4869756ac76e42a5841e012c021805104720a246e9853d05560ba443b94f72a3a104c41a81510a221f844f9834a847340c422d902e838301c403a854f04710306028804b018214f46e981c1121614f43c38925038a240c2a0960f120d08e6280856683830144025853d1ba6246c35288fe818303040e0838113b655e44cc41c1838256940e080c1124a0df4107805112b60de4b32420f8096010c028804f1f6a116c7dc41c181820e0435089d4818307041b680c100a623fc37a881d2242545429c853111ba339448340538c5e48f41b5919f00ea00841de801d00e2046c025804300a2013c020804d00a6035422d89051dba3ed48228f7d026a03cc1f6820f0e361284251905d0472418a029c2a500a50dae91e801f004242c48f0836b0a72511a029c02100ea0ef48cf904b00a63e0a152c04b008601c4028807503ea195c44a8501064e0f1c834405380a2416c0258043009e01cc03a85e720e20a9402940c1838203041d743c780a2013c026905b1dc23ee42578d7e854b116c2c38fb88183030415289d10d5226a2152c6a10d4626ba060c1c101820a944e843c1a2fe4532060d2db038203044dd8379076a233a060c62d0096010c02886a1064e07040609147110d03061b691391042206c8d9882f00a2012c0218041009a03048f6917f229a252c1e38bf6864f400422d8ffa83830144027804b12b607046e98913140e174c31d41c18dde07048cd815f064e154464a83af132a1bbc1938551224a1aac49743af92421aac47f432782be155c2978326838301444ad836d075e207489083c107ca265431791532a2a48f443d851f0a62070446e94c511cd07068a281c087cb0f04abc8921038a0f04028895b2af225bc47b89c106da0ebc410881b004201d48aa85a30d12108429683e5077237a2210c651130a474c4a943c180a2256c1b683af103a448440f87cd00e201bc010807300ea0dfc1e084210a3e1aa41dc857b12f653144874421838a01444ad80210ad2137c95d857b084210ac21c89070a4a237221cc79f0d5624aa215c97f0a4a23c2210c05108410f060e2805112b6008403a852d077215ec1e084218d52418c4b28d69133d0f060108075077201444ad836d075e207c3e688211036013c1e085a30d120f946f4846d11e223744709187093a1e7a1f2c06f00360b5c05e43c18782149c4a188ff0b1a24aa1e0c46d11e2455446e43afa2b244e4489437f8d5602ba19fc527015d0c9e038806f00ea18c420b9577088e1a4427e84db0da90ba60ad951c855b231c9ee88768557013c02594f483b7056c0ed42a993120dcc43b4217842e2562153c45118650a9635086a512a509ee31289da844f148c49542238796270210bc3b5118507d6028804f0cae50ba0edc3792a390646a6c86590cba012c03982d106fe47620a3ca6d2c2105060bf9543030104ee07580bc82471a84520410595ba0d4451640fd93c60d5454640c38b42205456f87f5264d02fe2bc8b7d0565010e724804f009a38642fa8043018603f405f8e1081fb030c021804f009a17d471c82131c3204e407e81651c4e38749b18e1e8187007c03982ed018638c40ed80fd04d6098c1ca40fd9c4e010c027804d0bea38645b390be8187010c0268e1905e60bbc7088e4d02e2059c7138b67273e3872021c04d1c32014472b807100ea12a425784b11cba398c5518043009a38640288e57095e3974254804f0bea38e4109813900e201d408287910a021b2419f4043809a38640288e57095e397425496050186010c17680210d921aeca908e110da20bcc07e8e312522394a021c0c30246)) (q (ReplayFast.packedGroup 6 0x3c19e8a590ca608d40e380af06862bec4a88371221620843be827b06d613d2007c1c7015e0d0c57d895106e22eb4504800f1812541c5d4433d838e0d2c16491c4838f0cf422893e129fe2eac5d28ba90b6255d4552920b141209141768351038e317219ec0af0a6e0cf45d7837b068625421bdc2a517590cf619e9465179e0da40ff436b83da2e9a1b3c35f2b7d0d0e1b38377175a485c1a1436794b208d432983730fd60d3cadf434b975a0d0e3568aa4867b204c5d4432b85ba085a174c14b045d0b961a885da856f42c42f0400f801e0eea157c00f09e10ab600785a88193003c06442ab801e106a07fc00f01fd0aa6007833c854f003c21b4113801e044a0ffc00f03fd0a96007832a8513003c2bf427f801e13ca13dc00f0dc100fe007803e84e3003c4ce4109801e0422136c00f22d508f60078fee8473003c48c4237801e273a117c00f11f1089e0078270840b003c1024217801e274a107c00f0d1507d6007903283b7003c2cc41c1801e22b206cc00f137d034e00789b48183003c4d640a5801e0b9204fc00f1341022e007899680eb003c11e4073801e205a037c00f0149014e007897280a3003c8a8404f801e1252026c00f12d9012e00789388087003c4984041801e248a017c00f101d0086007891e803f003c017401b801e022a00cc61f0a55005e1498b28801f005c00d8053003e003c232804f009600641be82af05760b2442f801d8c8a483a00cc01700a60df415589c90d56251200bc0530036005c4468a5500a600844e48075001e01bc24480191242006c1b99555103a448441082350f7a014c490801b0032007c00e800f08ca012c02692ff130a104c288846329be054406c89af032e0de48fa823680430064029892100360dccaaa88210f7a007c00e800f08ca11f447b840f08c6070406c81f5046d005e021801d001e010423e801b003e005c43688dd0ca60dcc2a486f9221a241a00bc043003a003c020847d0036005c435854911ce0dcc010848a802f007402180410032007c00d805100e6555440e8017224207d48bc8549118e0ed44c040738086007400d86ef0a92449c1544051801e0074021855d0082006c00f805112b649340398937002f103c00d86510032007c00e800f08ca208440e87bd2242118c8bc8549002d01ce00d801d10ce152443b83710a4a122a021c01d001e010423e8019003e006c23280510086256ca25836d00e621b4435887f0ca2555420783cb25c901ce028895b003a003c23e801b0032007c32986f9104220743de912100e6027c478880b11fa22ea04fc019003e003c232840f22f2118cb07801680e7007c46e960f22f2241a021c04306da512a021c01d001e010423e801b0032007c350891b11e6555440e912122f2583c4c0404180ea003c03784890082220c20f8019003a014402680730086157404f91df00c6030416f82450176369c3e4404380ea003c03784890082245c441801b0ca6107c00c801f00de0144025804d00e61ed4021809f1eae3ba4832881d00c604dc22f95c705be02ec29940418036007c00e800f08ca0144025804d0c8a186c27f88210f9619c4335821f0086034c04f886d104e01042ae8f571dd24194a0981371aca1d52020c01900a2010402691df018245341e28f72818304dc0a28ee2813f012c0218019003e00740078051009e013446682811f823ed42ae84af1f75014e029801c803300740298019003a027c481854912ba006c0609124813f006400f801b2abe512c0a8837d0bda21d200fc019003614f400f85412abe0544a25837906fa23149ee8874803f14f400d804b009a083c0cc944b02a20de41be82ac803b007c465801912be006c00e89790dde012c02683710de60544908401f86f22fc200ec00f0b4e00744c7801912be006c0ed82e911960df41364019844e027c028804d0032135400d800f0096504400f8a49046d027e028804d0032135400d86ef001e012c11394110abe08bc5248199289605441be82ad013e148c10b894c845f5164113c04d0032006c0258a490332512c465815106fa4f7443c4019801e01bc03a854d091a1534485801b0472153400c8227132a054429e818d055608bc1b98878845f006c89c881d211e0aac00d9093069a43c411795ad106900662a680188473012c026819706da15341138551192a25e4485848b003508de46a83b513a1089e007919b06c6454c6574223a0ea57f4832420f8a7a583a0e0c051038a256c06c896e83232f24885401d80de014403a801c81b3088c49040c192ba089c4b7409f8036012c02680431eaa41e477380d10a8604dc0d2874f22de027c9f3401f80de036200ec95b0919006e00d801f003901c67d383111fd9007e409801e8043149429188e0803f01bc039913f003e564c16f401f87020d7c1c7401d8036014c13d401b801e01bc03a8999091a56942d340199ac6003a00bc97f0796241a007c00f0032007400d801f0042005cb00405380e201bc00e83630a6e473c8cd920b12c1006602980178696083c00b80190a7a012c021805123da38f409b81a30e9e45bc39e80c104720de41be819106220c9a0c8d36111b217b443340c186260adc9b94053802e006429e804b00860134492864500a654740a880c117e222f2060c371100e3b5c79c8237026e35ba029c04b0086013c026837906fa) (q (ReplayFast.packedGroup 6 0x55e1108fec81cf0c2c79b810102961b2427b86bb0ff23fb40a18083034a3f2c3a7910704da45bc0738df081d703d4811855f01d504be0a580c528421b2479b8d6100de040c7f6806302620c2c04140eb81ea408c06280eb22323dbc0be40eb82960314a1086c91e6e0c2c3fc806f01d63fb207ac0c500da3cdc14d902909be05140978567055a158c08984390906120407a8127034a0f7c00d8755203608341f484ab26b904be79b814509be0314036829b20521a942d381571d2652e424f902723e2406c1f484ab05861f443ea87ad0f8a0f4c1e6839726a204bc80f4157a49a4462073c06d272a3932062c0c501ce10da097c0df069611d423885af083e51ac81540c581c60312080c0d704f237c2075c08300c503160368f37018a3c0461e83a2818b03ac80f806d1e6e060c72680d1018a409c0b4816d0bae3a4a075c4a90992040480d40e79e6e03ac749813d0536039c2b384c92036407c254810187ce01b479b8a7f0eb21d3c20f87ad279e4e8480b8397257503ae073901f0536159c264901b07ce012425f84cb1e6e037c2b28d6121d605cc7f682b31be2038c7ba80312ca1039e14d80e7025e0ab2073cf370872157c81380c58296132480d84a9018a038e79b80c782863fb2062c06d1e6e0a6c81481a50e9e1d548b7871f0a8e142478081850306404c72680c5018e0fac141902b00de3f2a036c29b2052055c071806d01ce03ac264855f20361184726818302f903ae79b80e70872055c03684a901c60a6c81182ad0ac6044c36391d109024bac80b94b907de3472036c0e31e6e055c749813d053640a403681850306404c72680d108ba118480f901b23e20fec1ef92c9202e1d3c8b780f51ede157c8139401001606049b980eb1f4e07e472340f5855a158c08981270482022a036c0e31e6e055c749829b20523c0407a80e7087243740be855f297205e429a91f100da406c2308e4c81cf0a6c814901f08ba0e8a071c1571d263cdc14d902901ce0404780817902fa03d40de901f01be116422e90dd203639348f880e3297228a472341bd9d2610e469c8c4f21ba101ca5c410181ce0a6c81481850202060c0ad8e4d0b3611741c39137203e01fc09840e7825e04a479b81571d2604f4019829b205202bc35285a1037a13241de901b1c9a116480f843901ce1fb479781a5041a085c3aa8d65205506f635c8e93204652e424f9027087606f49018590887740a480d84d308b2124c9a8901e8873358406e80d701a23f2c6f88e4d00da479c21a8441049910ae06f842a82af052414d90eb02ae08ac88c82ad086f46a42d3422b853640a40978387249a169c2b395470ac6044c5bf808b247208aca694157a1d60a6c8148d6102ae406c23083a39c9a063c1c7415789920c649c893bb0746055a215c14507e621a21dfc587161d0ef614d902908c24eec80d42cb883e501214dc193071d08767f68219043a3dd204ac2990fe242e42e6802924725142036c09501c601b406540f987d203e20f8c1130ac501b613e81f100c6499c1228f3700da3fb20f8d267048a02540718ea11eea479c68d827d05960a6c81585c10e0e3e9c80b901b03624d5494081f084f303740688fcb1c9a0efc0688e4d012a03747e580df203e03346b0843508820ef210ecfed1ac2084c10e82211f4e3f2c13c902a884347c480d441b87d20fbc80d839b202d106606f85e2880b561418043ff883e28f21f2cb4d0a462daa1e3c3c7038e149c5fd43c78a4214945e543c5845615e49f99290877b09340654279a52200ac13c43bb8d6e1b0c28043af861642fa160d36925620b021d4d60909f90b0625782c0874b03445864051845a014205fc405247202fc11585790d764eda0e0c26503820e921c8c4270f850dee203928a86eb0cdc1b5c78f2afd01de230807683230dcc15e819086c345340a2813709690d2e06f845926b90d0e020811300850b6635286a70d462aa215bc3a90b2d0846108811a82a70adc5a0815328e611b20a9c343056e2d0425483690cca02bc5e78152856f0adc59e847906f50ade2288b3f07fe0adc52280af08a22cfc1a186450d522cdca8789ff1ada2b9411cc23924990ade15b834b167a1adc42782d886970d0c1a58b3f05b2168c2d88b3706c2489c1b5436186962cfc4c38a9086970b641a18451167a16c459b863506950b661b0837515ca0dcc1a182d9167e114459e910b10421f2c45f89ff28621a8c59b42d9868619144ab82d913fd0dd615b83b5167a114459f83430c361adc18583751bee0af44ff86a908322cda1b0ca910d4e2cf422886ad167d0d2e99380ae856f0d0c15b8b3f167219141b9898712ae2a444ff83610b4616941a5436186860adc59f8b3906e619144ab89ff130e2a446b58ae505b350c416c42b796720d0c2288b3d0b5635ac57283790686114459e8b390b5619941b9910b10421f2c45f89ff06c20adc81e434388f60d0a1bdc6a1167d0daeafb89fe86872cfc1a186a116790d0e0578b3b038a2ccc1a18b392b4a202c5a08ae516560dc4aaa88fd1042291440d863e8697489c59b434396760d0c54888fb0d4e2cf21a1cb3b11f60d0c5a086bd228602ba1a1cb3d29e211ba19ec6890ad20b7416d804084f727e41da8a10838f071c007835b0695071e1b1800f815e071c5d687f3001e18f45d7400f801e09ec4f78ba884f7) (ReplayFast.packedGroup 6 0x5fc197815b031a2d7c62a8f531116397c70181472011040660e85d3070901b607e80ef01d60b5c16e806d0202052c07f8f7702610406168806d071246d451040ff8c620b6c01080dd080651848de403d840642dc012803d017901b607e80ef01d601b40bd8f6f07120b7416d80f505a239c4aca406d871203f416e82db01d603d407782d108a244640a6896b065603741488293083a256c0b3817126ae146c85b8c5500da37a457440fd85ba0b6c07580f505a21b5c5bd867b042e19d4077803f07124fac30282d701fa053c05780ff02f6026484e91e70aae067207fc18702b62d7c74a40fd87121814168814902ce099c0cb40f5808203fc1d686d681e33aac03540ef85ba0b6c13f91a881d70de416d82d105ba1fe410b85c9024e08fa073c0e70dbe0d4c07e40e793f60d4454640e3a01a0c347e040dd80de08bc36b40db861e31ba063c15d1859031675e824f1b7d01b63bb806c81370c246ee8dc703b20b7a048c2bf001d020e0a6937880db3eac3bb8ed506223fc2035c06d1da201ac74980f3026a3cdc080820080e3008c08d406b810601b47688f37026e0114038902301363c040358101273e4d840d284a9095e0c2c3a9875520360abc3e9902723e2405c6aa935306663fb2035cf37010614f4038809b1e0201ac81381731be2024406b803100d601b476880f7204604dc02280af27924fbc6949361034a1384062874f229a405c3a4842307560554382850d0466079c0e181b280d701b47689023026e02bc24e9017018a01ac70f40c5a04601b476884a9095e108204dc0831e6e026c0b4902702ca1ba46f880d700da3b4409b81a502b6062c3a88c550596393204dc1691e6e04040389023010601b47688137204e15a40c58e4d034a1d443a98d850fa605946f893d3083e10b480b840127560ee480d841b0d3d01c603890170806020c04d855d203e3cdc080814d00da3b4409b8d61018a3c049cf81a509521d4c280878f0d92031c7f6821d04ee0bb41a040c7880604040368ed1273e12a428086c9026e01146fe83bb2056000410e921a80e33cdc080806d1da201c4254939f1e0203160b280c480e3020c04d855d203e1564813842507da3cdc080814d00da3b4409b80c502ca3c049b081a50eb22f6c3a88755041a1d6c3e2807103c2406c1cc845b076239342da80e6818b020c04d855d203e15648138f37020237c40bf806d1da204dc0d287511b0a4f540c58e4c813705340368ed11e6e04dc04d816902e63c046f880d71a520694254875112d60dec6c290171132407a04dcfed0136407c0a6806d1da23cdc09b8045018a13f44b583fd0816405c80d902b006e088420c40c59e6e026c80f80df204e01b476884a9273e3c040b28df10852036a04dc0af2c321a940a6808300da3b4479b81371ac2101c27e83a9095212ec7f6809b28a203ec7808439273d026e0a682ed05660814031883701ba24ea041cf372052031404180c7204e1ba404d84a929aa315420f810101b701b47688137034a4e7c7ed8f0102ca37c204dc0c7204e05340368ed1026e13f44b583e307fa101c80b901b203e116404d40c780da3b4409b804502d23c040b98df10062035c69481a510aa4d8425487532036031c0388718818b3cdc080806d1da240a409b81a50e9e1d4439e8d85018a12a4258901b01b64d8408f8f01001605a40b290270aca37c49bf810d202d036e06284a9205201b476884b12036036c79b813702020114063914d00e301c40ab902a81b700dc01890171be204340b98564818f01c481583f107ea405c086901e80e30c2c0368ed1218601c2062c06d1da23cdc09b8101034a1d4c3c787511b0a1d3c39e8083029a4e7c85f93251e0203c4001800b002205a40b290270aca37c49bf84071fb6405c20f92bb023606eca1d82ed018a14047f6821d0d920d02062c41f2756406c9f690b10ae64aec01687510ebe1d4c03684dd09de1b0c1e380c525320734815932f1ee90316185820d03d6081c7d3408380da3b4479b868d01060ab408083ae810701b434690231e6e01b47688137085601ac80f82f71c3e002c780816902ca409c6f888ef01ae1d447ed80db1b0a107c21683f7083602ac80b902b25ba03bc124406d818a01b488c8149010608ac875406d818e3a4c79b808320460514071806d01d63934964872721b903ae79b80e31d26031c7a381831e01031e0808f368107038c0628f37010644647b78e93243a3c02041c14b018a020c28080e307fa101c80f80c7015d020e071808309ee02ba041c6bb0d920c2c79b8fed0286020c7e5814b1e6e0a6c814820507ae09b480f8e4d1be2023c01c40e3818a01b479b80f52046052c07585a70f6e28a427e8e470806101c205901b202e407c8158049006e1fe47b7813101c63c04014873b187a087c10a8e4d1f9638a47d340eb81ea408c0a580c500da3cdc07583fd06321b249dd830b0d76060493d812f1fda405c80f814301060fb43ac8fcb084e09b46f8418181ea408c07593bb0ff20c62075cf37020203d4811814b018a01b480d804901d6407c1f380c722323dbc09880e31d263c0401581a50eb200cc61e874f0eaa107c8a68e4d0f5a1f1495d820d08ea405c1cc8427079e37c42d780e79d0a102c81540c7a0360f9c0248f370202052c06280e70a024de42059017205600dc0ab80c72299))))) (q (q (q (ReplayFast.packedGroup 6 0x12320aec67f1011055e0208562827b096488c4135827a568201fc167007d04be22890af0b4d03fea57882122b1029e17181ce813b391470682f31c59017e09783b680bb13bc156405b83fe15a2019c033113a1acc057403380ba00c4019805b1b76029c02f88e90066016c7539575067e264a02fc05d006600d402d8e81006236ec60580bb087a0f1474f80fe80bb00c4019805b1b76302c01a8e8104c602bc2d383c500ba05dc1c2405daaea1aac4c9405b8062017402f82ed1bd615c402d8dcc80bf017c44e8035006201746ea80371bf204d46359131109a055c035809d0dae1b2c2d04157869e0d5c858899280bf00c402e80351baa04d492382611326216c035405d82ae0bb409a80e9006e04642d386c902ba3fe47a2805b80b6017402f893a82bb014436b86d108060ea20abc17100d605cc374885b132504d602d805d006200dc09a81570b6637e46f58dcd035a0e541af83630ea6027463589930fa6380470486ab09d5055e01880350b66375209ac5b3006200d46ea82ff072903fe3448990817b1a1496e407f8cca01fa04ac2e729d902462938525038d00fe0b4803e80f70534010840305ba0b5c03d81730816024416d822f083a05a401e84fb222202f429d91dd2b3644c461d90eb07aa12a40ba8da307c60a441c780951c6a03fc1e087a4817b18c4225409180f605a41538559047501eea8a814d0042102c20182db045e0b7416882d7007a107409a81410aca153c05e807b02ca059ca38818d10a637a40ab400f801e02442908146801f1494293800e82af307c0aac6ab02a502f60c9921721d501ee0a082db029a08bc2b2854f0a920a9c16e80210806102c20e8135052254541f182d105ae065c1c4837902fe02f401282030b3a53bcb1b807a828f1dfc65a407b81fe01ec0a388a7078e3d547738e3d26f9051e3ce9187105a072c212857520e101ee03d8152828300f42d34135a8c207d2085c03d072500ae02290a8802f147c085802b02be054c09a8525038e172401e801727bd04d6015851f2a2a56945ec810b0cae17240af8153007a0cf411b91c52bc20db42b5410b8056147ca8a810b026a56945ec41358a3e5454015810b179607145cf8b770cd2147c19e851f2a2a0714015810b173e2f2c0af815308ca2ddc20783cb0c9a06a45ec85450cee118c2d187bb0f7a1b5c16787cd2206208426f90fd04aa12dc0f2836d062649ac581410b821601b4015815f02a614940e3854929060ab414985df005d042e015815f02a614940e3851f28ad00ae01e851f07260db41ca834f2b4a01b4015951502be07142df81470ac6159426f8483026a05044ad83c327224eec0138c3902a205545ee8a5519261be4853810a82ab149c29194ad08da2454596407b8d5601ea0a3c06d007a014c2df85c9028d005e344954d002d051e28f951502be07142a481a902830554236807b0a4652b45738a47169623f4596402b8ba600ac36b407b80f611b2015c02b0ba613e427b855d041d01ee5988b6d15d6293447e8b648057057c2bd93ab12b629d4316807b0a3e54540e28141005650ec2b18565005e075c89781d51e2a08a4a2894a3272605ec32d8305028e05562908527078e2f846018a6b170e23f458941479b4a0bac2368147148606b43a88d85094a2e120a3c51f0a7a055429f8545028e2d420aac53d0a3e2cc42918b2d028f50ec0a0d2bb0ac504d627c82172a9a03f4149851481fb55e415285590f0e157c28f84df02be071407e852d026a300c5ec8b6d17de451435787db184e1f3496d8b9b0f3e30c209ac1c502be147c2af82a501fa14b409a810b007a56c209ac4df026a071c0a991450fb61f3425983c312b62f2c02b8b76826b137c01e95b10d12168c2e48c1b0b961abc5c8410b973e1abc5f340fd81fa0a940e2852d192503f615285590f0e07145f7852d1b1a300a07ac56901df01b40ff40eb8a9a07c204cc55f022501b6430803dab4a03f43188099007a03bc16e80eb05b603d4168860500da0e240b7852f02161b5c33a855704ce0672085c2d105b603f404c806d071200f40b7852f01de0b7407580f50aae44a2080c0f3152903fe7c085ad1f3d03f604c82dd01d60b6c07a845105ae0b445bd80fc81330d6c16d82d70202026436b81190655026616e80eb05b603d401e80ff0a960b5c16880ef088a464c1c7836d0202042c28f845109be25ac2bd80990a7a17ac05794bd0df2207c40e87ab0f9a423c2538621026a1e7c5f18b071812285a09ac0af0d5634aa05fc0bf2481043e09a810e825f1a5c15a411f85b229e2086c15f2ad903fe07580ef05ba0b6c07a803d00da0b5c08082d10c6214bc0b4811902e6155c11d8021065603741ae84030dad03f675585ff144a30645aa8347171903c62fa8e488133056c30282dd01321b5c149851d2b16107204cc2d105ae0b7433a867b04ce026411d817880db114416b82dd05b603ac07a80f0807b0b7416d80eb01ea03bc16882d708a203f4036838f021a050401e9193023e272c0be863101fe0cbc0c281331c2a54bc0c6880d16be04bc21e80af1d560e2c74884a3202904be7558b5f203a3a4479a8feb1f4a406406f80330426178a08fc2dd05ae0534a2880ff1eed0436036838f05ba0b6c07e80eb01ea03bc16b8451020244640a6896b00420cac06e829101fe15ec36892d92836) (ReplayFast.packedGroup 6 0x2761c480bc807f169c04383892116467401f819b02920e24117810b0dae4fac04e903b06fe10b204ec9a7045e0d6c04e835f07120674384835b01c603840574183861e0dc419540e1a0a60f14333409d96be482428e839d015e06dc3598a9c807f08bc04e803f029d02f61689594813b060c02ec389033a05ac13d835f06b605bc0ad8167045e02745af805d0446130a04ec35f06b60e240ce816702b605ac0b7822f04f60b44166826f1ede038404e930b1ab60ae45af82a10c4e02f45ae80af0d560b82070c833010e269a04ec1f901c22d7c632809c81c30c642f28ac315922aec0708a9283f309f420f8b5f03f109be1af835b02b605ac0b7822f0616049c15485a7242609bc926405d8282017404e841f1a5e319213dc3890e020d7c0f640e381c62a2204ec09d18a239dc87d93d284df1b24205847f080e0ef46d18b5f1ea6401c769894a845f04442d34223a426169a0f6d4732b060e1c66b883283d709241a989e8834b09241a8827e817305140d280b90ea9076629692ff28f106662a6819a822f045c90a4123a116102c16740c582f210fc0be40a7818e029c21080c5060d029e053819906e6048a0ccc3fd0d422c9a063c0c7018a07ac5e640a786de1ea40538123a98220843be828f051608c40f68072818b03141aa86ab04f5031632580c52a320ed4a8189de818b01ccafb8122814f0f6c1fe409b84265742040c3c7076a039a031c3510799017618c8a37159257dc4f640578b9e47c48fd404f89de493402e402780ae076401382bd15060bcc6ba8a40804f009c0ec8057069e2404182864512ae546417b40278cca07641228063071e01ac6238cd706a2030c96a80270136064c0c281310b420ab418f80c5013203b4117817f014e020490380b5009d03160ec80571ba622e45cc837b1ada2bca04dc5a100c6009c03582450cca0e3c1a880c303b211141b68cd7188e015c30f80c501d2026c0b281990a9a22e4280805b08ca19c4400908322160b9a062c1d9014a03148d382f70d562c02062c1a722fe2d9c3a984bd0f1e0d0419d82130bea3b0c6ed87791d11029612286651e6239246f581a722fe2d9c047824f0ea235bc7b88d85045202b416f846901da4002013c06b048a19941c78351018607642228cd7188e015c0ca8189031e03946429107041a08a449392d90d3a0294065953b004e05fc06293d1008a30ec11184a909ae14142af82bf1e62403c137917f05f50afe09c83411c1e1e3cabf8f20844707d45bf850107b2088a12bc38900c5076615f83050c920af430f94f101860d441b1825706e6200ca1185db10021e640ec86710efa17cc92c436390061dc2182c05705cf06ac17342bf85e61aac52f40578702015c2d0420b870206e20fac3630d562e720dcd59300ad058615f81c680af23042a786ff226e2f3c2279085087630cc0f881f509be157c0dc85dd02c2082c02b8af0841705840f6820b0d4a2dca105cdd304160c120b0c6a5178d015e28f8691179e2c2402b948302c10c167e08fb508b23ee20fac1f10aca0c140fa8832860b0c149eb819b00464dda21dc8c106d2153c0f84439807a4e4a21ac6ab038d10b61db830e828f053411740c18a920302097c12f028d003e097800e818f04bc06340e7825e039a1f2c12f07c904160978104885704bc2b74429825e1c8a15fc12f057d109e0978c1e884b04bc3f24423825e288a210c12f0cc5107609788da883704bc2c04419825e1f62204c12f10810ff60978cb485f304bc17c43dd825e18a21eac12f29ad0f4e0978eaa802b04bc00a43cf825e280a1e6c12f21c90f2e097912c878f04bc53d43c3825e59821e0c12f14a90ef60978c54877704bc8d243b7825e46aa1d8c12f19250ebe09788b2875b04bc58543ab825e28e21d4c12f14c90e8e0978b80872f04bc550438b825e28ba1c2c12f16d50dee0978b9686c704bc5f5435d825e304a1abc12f17e50d2e0978bfe868f04bc56e433f825e2f62197c12f14c10cae0978b16863304bc5634313825e3042187c12f18310c360978be285ff04bc61642f7825e2c92179c12f15010b9e0978c3685c304bc5aa42d9825e2e32165c12f14dd0b0e0978bee856b04bc61842a5825e2e6a14dc12f170d0a460978c02850704bc571427f825e2ada13cc12f157d098609789f484b304bc29d4255825e2a5a126c12f13c109260978a18848304bc512423f825e2f5211bc12f160508ae0978bc2843f04bc5e8421d825e2f2a10bc12f173d08560978aae841f04bc5094207825e2dda0e8c12f03a108163598201825e005406141ff8ac608bc2b24073825e27ec35589f8809f013c45a801f00e654ca0fcce0707ba398a0fac14b033d07ae3528c2e8093012402284b883cf15f42c185d5073907860a5828c83b308c43ba89bd04ad075e1b8879721ed07568059001085237aa0b0c6b502c1073e8068efd0a12402a0e1c651038502264e18dd0810302240408488839b378ca348ff681ff150c07f41cb8336067487585d081df03f407741c3846606f62099087103a555a089c559022506ee17086c506ee3792083c2630ee5036634e82e7020e0362053c0a7003506de751904b094241a20d9c3f3282d06a60a6804a8317570c0e4418184c608a49b387730166086c33e843d036d05de04c8c5682eb110421a80bb049a0b7a0b8c409000e)) (q (ReplayFast.packedGroup 6 0xe2400982ed0c464bc418092d9159a0c2434e81190036003c098818f032600147778f191e42389c7ab92570eba45bc5688f4f05d20fec269400587020b2400992f1001e063c02a83890c460c2408c81310952064c18082d305aa006c09183e3001a2b347c081430076453401b8035000a3dec7788e311f1601dc1fc8f7c80772d9c71e817305d22d8a007c2c9002600341698389159a3e041768245001e3ae478c91a70272021a007c2d305aa004c1c483090232006c1f182c9001a2b347c082ed048a050c0418035010e003c023831111d647946df80d123ce03c2007c00d00260b4c1c482c9159a3e041c082d50612046400d83e31d8600ec6ed825d06120c0497887e7023205cc00d82711f7e048c00781530d4a0f92043c3370f161e3439e875f0392495c00888f51d85020e0a18f811d7a3bc47af807d86224d8c0fe401385ae0b5416482d3048a00341c4806b06f2004c04180a50286010475e8ef1008a03dc1888f5f254e5514104802d0052161403e82f1065a3a0408d94510fce021c7c283b91ef600dc1f782c124323df48688f8280fb0de416982c9041203dc16a800d04021b2403e8065181a5224a09859305123a043a78f7d029a1cf49b48f8480fb050c1b58340808300340a1837905ae0b541698245071201ac177821904021b2402083410f1a1e3c3af87530392495c86b81a3035e034406f95451f72376c0788d2300fa05d485e40a580d63ae478c91a702720bbc10c9545040206bc364818a81070de40068389031e43ac0418eef1e3239e41d98871035e4dbc790408380d6050c05a82ef0432080436483410f1a1ccc3af80a5039206bcaa24013801a0e240358083031e43ac009809d016b3bc47188db91d01020e1c4806b0592003405a809d1d7a3bc40418d2723ce375204ec2ef013902d675c8eef1e3204e407b82ef04324e6c058c6c9040102960e4925700224cd474140139cf23bbc0098f18813b08640a1837481073c6475e8e31296a3bc2006cf31001a37ac0418189031a0614724900d22fe3b3406881a30e9e1d4439e8733011a3fec04e8d0d02ca3a3a04ec4a902ca05b4747900b021e0292046c0d103461d3c39e8461096235bc005932481070de47988efd01063b340c781931c924034068808d013a331c930409d88c24eec7fd408d9dfa020c766818f1c92024c79880d10326403404e8379001a37ac80282ad028a586407c80391e8e3fec8008e8f2bce0fec0a4802081073bf404e83791e620e24035838106da0aec08e8045026e02340ca8e4901a228cc61e81a326c219543a787550e7a1d2470f876b0952141c1a28557062a0abc0f4817d010640148fc9353014b47c47fc40838aba020c8008f171ff1023608e800d2a7637aa006cf3101ae02a41c4806b06fa02d40d390010e9e1d448b78d850162093c7b88229011a0034122838900d6199438180a4801b3cc405a9001034e1d3c8b7808d0ea2361439e809d06f20df41c0800d01ca0b747248c3320864e5406e8b15201a0c9c26080ea811b063c0c98e4920864032006cf3101ae02a4766800d001603dc07980ad1dfa3a3c0b481d4801b3b34798917f2002035c0548121095203747248189032a032c77e900d011a4f2442a800d083e4eac7fd40dda00202a40479395001a47c419340b586f20df41c4806b1e62035c0d387511b0a02c41278f7124663e7c0238229048a1d4c01893f9201e16b41349005028e0ba47478ecd01e60d441f0409d9e620df41c4806b070200f404e81a71e6237ac06b836d0e9e1d448b78d85016209141278cd7188e3dc411480dd190a400472481f727a6410c5478821083e07548069243022619b2058d26d01563bf404781891c91027601e8f3106f20df41c4806b01c23dc401a809d041a08b411282d3059e1b5c149900f1f3e101402383d309de520c21580b11d1e05940b99119039e45fc2ae921b200102c60d387510e660bd486f80b11dfa0614766409d86fa00f40748773013a010601e837907120d0c02082ad01ba0634a3a94b2813b00f41be877301c20e2403580b5211601f4180809d200102d601e837d0ee609140708f7101d23cc41bc8389034e02ec3a890bd0ebe400405a82ed088a495c7cf40e18452041a05ac03d071201ac1e9809d8176074203ec0e902ba1b5a01fc6130c12180421e807c803f10cc868401d803a1ad48cc81b9003e0d741b486d2803f06e41bf401d8aaa48d2006cdeb001a3fe2004c1410b4e04441c4803f00120274070835f06b617fc29e82bb0aae007c1e783d50039007e0ad86dd2aee14bc20b869d0d22126424b93eb052628a43db827708160b7c113817b234202d40cb801f0e120a5c15181e3037d0386070835b068e1acc10f40e186b6036e356922e813b00241ad8ac90d5a0c3a004c14128e60d7c2d390b519ae311c04e822d05be002491540bd84ea519a04ec4fd0dad00fe1c4803f07a2560c380838706be56540f68cd701ca563a02ecf311ea2359c7ac403f828200fc117834f06be0d6c04e805d0e1202f42d389830d76048c1eb40bd826244640149427017a036c56489ed158635d418c40db980e1ab4187954f06b902f65448b19160e199c2a28aee813b0d6c1af8389033e1c2419080db2a520caa01fc03f029602741178389033e0d7c1ad8709064217fc18c8241061e0c3416c81832be5) (q (ReplayFast.packedGroup 6 0x33ac020803b234e089414c8203254e082404390ad0ee6009432b8f4f029a02f4513403b8712001403580e7001e0e241c0800d000a00e403380690026373407483e324720c0417195450082469c01d8119045a006a020c00f07120e0400680050072019c03480131b9a03a402c83e300d63c6417780352232052400d822d1eb201741f584c91e91004e78c821900d60bbc12780130f1a0cdc1a086c9076a28c201cc00d071201ac0078f1905de00e491c830105c655147908041234e06140c78eef00a23734067824f0ec21e02028c03907124b64035800d000a003c78c830924720c0417195450082469c0c9837d030a3bbc0c78e2700a21b447ac91191e420e0403782db00ee13247a493090b0e031a03bd1d503e21682037c03907124b64035800d000a003c78c830924720c0417195450082469c0c9837d030a3bbc0c78e2700a21b4488c877300f6271c8ea85a080a33d5c0a4822d00de3d3c06a8ad108ba1ca439780130f8e373423a86650ee501060078389007248e418082e32a8a3c84023869d0612188c0068f19043201ac1778035000a01cc08c824f1b9a03a401d822d00de2444028801b1e9e0e9c2058e271ea20354468403b801e0e240359239000a0c041848f1900e6093c6e681651dde05cc7aa827102320b8caa28f2125b2003410c82ef07020db47ac86d100760cdc19c8c8f23aa063c0c9805f00f613241be8f570ee63d249848509077d00ee0d8878b0f1a1c743af81f303de211432782f712ae2c9a01cc379001a0e24035800f1e320bbc002838106da0aec01c826113ee278c0408077007a27c4322861b176e20843be87cb0ce20df44ee957324b2115c4f24039807200341c4806b001e3c64177838105060944002836d05760df41d594e30832194c8468821007a1df43e5810524b219c422b839680730e241aa806a801f00341c4806b001e0bbc01c803b0432050c0d187530f1e02c41a0403980760de4007800d07120c0418482e32a8a00e404183e30232008201cc38906f20c0417195450d2e4b6401d800d001e086403582ef0286001403e8041188e068c3a787510ea645bc3af80130f1e0cdc1a086c90106023404e935f013215cc2db818503260a34a128e091e1e41f4732809300720e948389067134e05dc26492de813b376c3b9822d1f860fd41f88fb91f6210f48b240998d920c449af85730b6e5094775408d988e063c883808d06224d7c2db8eea811b479c6ed40838286068c3aa8219006a4534194804700aa063c761407d87125382020c29f00aa00ec006800f043200d40a18389061245341f18119009900ee020829f031203341bc818f032a00ec1018025187100ee020818f053e062406b80df001a003c10c838900d60bbc002807d27f2020c7048dbf1bb6370c188803a80fb050c7708f0700fa3ee2041cd31008303441bc800d071201ac00782ef000a033c71e8c7706fa4fe473280871c72010470c80f115724a4c708874502ca021470e4041800a31dc1be8087071206140418040810f4d9c11292a704361dca041c149006d01060c98e63030a3874002837d27f24d9c63b838900d6010401b817316363984284842a808300141c4862325b20c24368805f07020aec0b98b63063e01ec2cf80a6807707f49498744806f03140be80b30132311c95540138ebe3614177824f218e02aa007c37906fa004c7af800d1f02050c002838900d6003c75e831101ce0bb41848083066e05940c4878f16ce2f92007c005001e311c0068143071201ac0c2818f03263bc405a8e3104763e2c0498c3d007211847c189a71efa1324156400f801a0e2403582dd05b600dc0c2818f0326003a01bc0131ebe0014006838900d60e0475e831101ce0bb418480830312063401b401387120a642228013001a050c002806b07020db41e3803b007a02041a880c2807708940f282bb0e121dcc16f8e311baa03b404782471f062b4c01c90ec802700141c4806b0702004c1128299159a0de41018081005201dc01e803b0e121dcc7408b671eba010203bc3cd0185004e1bc8f5f001a050c002838900d601cc1888ebd030a063c0c98ef1016a38c411d8f8b281e024c61e80d10072004c2308f8301d23df400784c905b607c494e403b807a335c08d40138ea2004c6c280ab1ba9004e10c806b05de1d443a98d850ebe1e3c00990c724ae0cdc0d780ab1bb60c2caa2401385de08640e4400f828638c477880b51f16024c61e81490072118400d8f8307f63df2002c2c905a60914006838900d6003c0028eb91e3204e4177821900260cdc3c5878d0e7a1d7c0e4801111e9004e18591a7159a0292002c00503120914006838900d6050c009803b061605945b381ad0ea21d4c6c2878f00820bbc10c8336808338c458e8dd48077004c0068143001e00140c4805505aa0b241698245071201ac1c0818d006e00d4177821900762b3404380f1023203447eb801a807700341c4806b0082027201bc14300d63af47188f8b01a20234a098f7d0e9e1d4c3c780371f023d7c18890bf27ce0cdc2a282ed078500de07d8acd0412164ca2886d702d22d8a009c00f000a0624122800d071201ac184801300823af47188dc51d01004e0a1801305de086419b878b0f1a1cf43af81c900224af447a8e6a80273af47188e8101a204d2007c185000b0b5416482d3048a) (ReplayFast.packedGroup 6 0xdf4159817901c2076c009401b98ee33ac2e28cca8027169c008c389000606140c9800b000a08a41be803d0ee60b7c0bc817f2232132c25f804f21d60aac36882b304b20f142fe860f2605002e0018193055a0e24035800b07a6003e0018193055a0e2418184372231002e0018193055a422c2d340078052509a001c013000a003c13182d7059209140068c8f04520e2403583810036033c0018ceb000e37347138031011e02ac39287350e82275c0928e790952002c7ac801123be163c9d683a104c9004620581a8801701141108e2f19423d3c0a38f5080070114131824500d6504c3a787510ea61cf438e8d850e661e3c4eb801f006a002c62d8dbb01f600dc85f88f50952000c00880391bb606d49198317063a00ec1108e09053a07040ee403ba29a252c19b84e505da514470040398952084c0f9914d0b0a0f241f183df1bf500de18583112466376a005c7511b0a1d3c39e80ab0016023c47a830b246603c201acdc3163a387200fc88126c249b400f401b802600140078263059200340c4801b006a035c6e183792466376c6a881fc806b001400782630036414403281890026096c16b82d5059200346478229071201ac67580071dde3d3c08080f71cf24e6c0ca80cb028e02848ea81f102e1006e0c48013000a003c13182c9048a003400d80071b9a3bbc07b926d16a623d200dc01b1b8622049b0801fabba376a00dd4130ea236143a7873d01564cdc00588f506f20c449198ef4802700140078263048a00346478eb91b7e035c0d187511b0a02ac99b808f1d62062470c400f801a003c00d8ec30426011c75c80131b7e035c018837d191e0014114838900d6068c8f287510ea60f8c6c2873306f2007c70c808f1ade4f4c233841f1dc24fe47758dbd07e23b7493b8ed8803f062464281951d62234c735814d055a04641e9401b86fa006c002400f86fa0014007801b86f248ca007c00d0036084c1108065001e0df400980051f86376c9fc8fb9003e38e4a09808f0ea236149d280ad07fe3ec200fc00d0036084c1be82211f86348c002822901ca0b7c9fa867504cd006e0078013001a323c0028389003644c48679057003e0c446ed80d7006201140028229071201aca0991e50e9e1d441f1916f1b0a00d471c808f151e4e549e980ab04a6195420782470bee1c4427a40358232321200dc00f06fa004c0068c8f000a08a41c4806b00360b7c06680ed006a504c3a9878f006d00d60228c8f06160c449198ddb1f7200c478b921b1f6215e47e1401b801e01141be8013001a323c0028229071201ac16e801f06160c449198ddb0062035ca0991e50ea20f8c399801b13ae3a0c0a68fbb07e60fdc7dc93f91f85007e0078013001a323c00f80cf2b6e0e2401a806a803f00341c4806b0312007c01bc337006b0bb4019c37901cd007e3c5878f0e7a1d4c04290d71b85003e1be8013001a323c0028229071201ac003801f01ca062416f8eef01ee003c1bc88f501ce097c3a2400f8426003c8678f20803f37340188ceb000a00341c480cf003e3d3c019822104263d6479081b524664c2c8678a85017e15cc7a491ed1e8a0e641c840339b9a00c4067801f1e9e389c0478045000a00341c4806b020239e40198f59006a0f9c1f68f491e8a0e6c948403580621c549b28d8505da4e946358f4480673d3c6e68e27011e033c0188005001a168c1fa8e2f21ce4d9439291d505da4f4c9d2807b284e107c7a28c471885007e0228005045200341c4806b01da4fe416f8f590442040473c807b1ea247541fb90e680270df40098005001a0e2403580e123ce00d400f830b246603c401989b3007500ce068830b007a00dc1888fb928261d443a9873313ae3a0c03d805b1f7600cc2d08333036500de02a8c8f1d86084c77092db0ae619940d68f170ea63b643d785791dd60fd42de859114a1007e00280e123ce00d401e8013001a0e2403580371c3232dc068803b25b6173476182132ba20bb417880b71cd601ec00f4037800a0384009800d006a00dc04b816500724fe43fd94ee8073323c96d85cd1c7a011409a9413217e38447418ea30e9e1d54254821327964f9c74c907f120900de0708039007638f49b08037026a01ec73740379c7a4d8478380e10cca00dc1768f09016e107c05c403ba7f2060201ccc77296a332a01bce3d25b64d842e6809b1de900d601e838920ae58dc03d80251d42007e8e885a68027003464780051d72001c1be80e123ce007c713801302ca3bbc07b88f50e8a1e4c01a9131219e0bb47908213066d00d600688f50e860014007939b23aa15e49fc8f4502563d3a009c00501c200341c4801300d5007e002800d071201ac07091e700f6004e73c8dc701e62a54007c22104263d6479085c30b99001e1858e7d234d0016006838900d60e04002800f19d63c6417782190072019c03480131b9a00ec73c8379000e00dc75c80f3257a469c112829904064a9c10480870ee6009432b8f4f017a0fb47a24007801e0e241c0800d000a00e4033806900263734074805900d63c64177803519d63d4402e83f307de0fa47a78f451e924d9c9fc803f000e180c00f4037801a0e24007803b0702001401c806700d2004c6e680e907c633ac0a58185009a006c01b822d1e9e0fd47ac403b86f2003c1c48381001a001401c806700d2004c6e680e907c6)))) (q (q (ReplayFast.packedGroup 6 0x44097405f802206aa023c011081100d600883fc803b0044558400980121abc057400986fe367c0018011061e002401a8645003a004418783d300fd0076008800906560c3c01a86450c720b640238151176e106c410801d06be487a023c01100120cac01a830f176e20841af864505b200740bf851f008e01d48928356808f1f2c376802d00d21874248840f056e10ba00ec7cb0dda18e405480bb005a01a42184009802200241bb830f006a19142d386bb27c60254189801d0de2208440d87cb153e090430f82332ae2011c2d1805f0c6e00b484a82d880bf43a435d857d2bd6045c191404780220c3c32285890cd6114c16c401d80220c3c1db801d0775002616580110ae2168435d830f06e600d4322910b2a0620841a783d30efa17641c695b9001100d60428011006a01e4045403580220c3c165865316f600d41ab804700d6182402f83bb005a474c057406b802201ac0454047806a0c641208011061e0b2c1dd82e4806b011c042832b0b4e01ac01a860706260b6404380790595021e008830f11fa57fc186408580da169a01ec1a506aa07aa011c17b00ee528c0118103011a04ec01e407f810e090203ad1fd2872100405d852f0dba056c00d95770d220e7c03f80750109025e008833f00061acc141405d881e104414d40118022025a016c1550059012e40e908f21e100b600182550d66054a014ce371c2e0c4472140258096017200dc5490017516400580d3004a006cae093d725ad006e005815b2aa5002e36e800b013e14b4a41869d0d2215942b1814b03c250841c181fb24d5002e00586dd0a5a520c2b0869100360782005c52d0182158c012802902964f5c098802d2962056c00585190636184c0df8099000654f204cc17b02fa09ac09d40978416169a049c0910a420582047c42305e502360bd8fa928cd022e17c85a0810f5464195407380e60ed41c54085842205ea003c287151d00160028006806b00d4003403b8076001a041c0ef000d005e00b80068103042c003407d81ea001a03dc0fd000d01b60368006807300e400340218042001a03cc617000d01de0af800680df0714003406b8872001a034c66507a9019e332807880cb199466b4063aac2001a02fd5ad000d01768a3800680b7022c0034037806e001a029c053000d00be017800680b3181400340558ba6001a028c5c9000d013e33c8006809b19cc003404b8c62001a023c62d000d01162ef8006808311f4003403f8906001a01ec689000d00ee0028860807303bc19e4037800a0e4a01ac005231900b606c810880430014976401f86be0032003c00301b6001a00ec37921350036006839480370de4005854902b6066c00d81a129d1006e0ad835f1db60762008c3810039002e2a4800a80130de419081270479001e10f86b3068e000e8e28003242d0016003803d000a14d42d34005800e18c416b82d1007a0b7400182bb002200241ad81b908fa018437581db0ad254c429e80cb09be517c010814b032e05440b582a11162113497a840d0b46001419081e525b60d6c00d801f2b9e1aac51a86a714bd007e00f80370c9a162c3f48cc114ce571c50d401f8d562f3200dc01b003e0dcc16182a519820ad200fc3ab0d660cba00dc34f06921e6c4f9870f104a004c288829080270f0437c40058f2a109420e840907fa17c40024011800e00f408685a68017056c0ce4007801a004c008800700120d6c1a7803d005a007c01a8039007600fc893854305ae0b4401e85db05e60cbc290800b023a006a01fc6b3038d00ee004835b000600f40dc8ae0807300b4003835b00120b44001852d039500d600181b905a200f415d80350e2500de3558b78806b074c3298373232a1e643be90a324b100ce359823e805b14f40088003001206e41ad834f05ae0b4401e802d15c200d401985db149500d62ed89de80671ab417984e306f500b61ad80148037006cacf87db0f9a48a419784e3041d006e1d484e30491004e00380090006271c0cc401186b600f4100400786b600f410080130cfe00240b7856502ce0044153800303720b4401e801b005a1ab421083fd0ca61524003401b802600240b7835b02ce004433d867505b6006c00182d7007a0c9419080a3261604540ef81e7023d00b6004800303720b4401e84090d422402009c16702de0d6c00882d70026100c9f683b9005a509c9ec401382ce0b6c004816f06b6004400d816b00060b4401e82dd02b2032c0cf855d002637a40a986ab0709004e001819f0aba368c16b8db505d60a9c01e80132616509c70a802d04024e4400f8553039a0cd4739401f840a054a00dc14b030e07fa009cdb50cca067c175855d1b46004c2a98f111e86384c8af8f4e8027368c175866503461d543e284151bd2305423b401180120b6c2b185690116061c0a7400f88320a0a006c003071d002e16880032b29001e20e8425025e238c21340059ae20d34119824c80070de4006800700060e240c2800504c6002c094804b025a08a45e0817f05fa003c17484cb080613b409e82731e7900360018005000e098c0c290eb1781002e88c8178800f000c00283890016052c006805f000e04c2006c01100060014114800b05d2064c0c7800d071201ac2648dd3002600cc1e5833100c5004e0068003030a063c0c980050452002c17484c91ba6006c25f84cb0712) (ReplayFast.packedGroup 5 0x134027802f00b60ac40ab8007000a21bc099819500c606340c98d9b2a12112453881ad229a4b9c3a78ab322de39547ea94031f65009e0038009002e020c00282ed00aa007c9748e9b0d920144000806f254a0114036805900ee01f402192e70d9a09dc0f080cd027e22241218ea9116e453200ac0150066030a00cc073012d0046003800522e9001e0088007012d004600380030021001e004801b000e071c00d8003000e1aac3598278800f002401392370032001c28383b10006007c01e82490bb6075c1d480350759001e02384130032001c00186452312208400f86b32ae20982023c019000e000c359839680331aac003c0490032009c023830b06f2000c00f838f10c2019c90980650096015c79881a70e9e1d448b78d85004e218435d83591c92001c1368dea80af0c2c01386c900ae3c640d381430ea61e3c356833a80af009c35d830b0d921ce410c805719d6084473c4057804e1b240d381430fed012e01386c91e723fcc7bc81a7028608643fb404780321914001801f008d012602480190c8a000caf88047808e1ab44f340479ada1ab4543401980320d9c00c804b008e081c10b820f0192187c11980ff0439011e103832f041e0dcc023404b80320de42a0804b071e0d3c2ed832e80970064024c009006b08e401340198012006401392372be200d41d683a304920dc4023c61f038500d600c95f1000608dc10382151dca083a00cc32f040e011caab882108261914013823529be08ac00c92370011006610380472aae208401383dd0d6e17bc02b820f0bf20062013c05f006a1914004801b00920d2c025802705e60dcc11a81bd06f5009e02f8049004e0e2c004801b069600d4322922106f600b42a1911b047d009e02480270012017c119806905ee012c00d834b006a0dec20980ff05fe032455e81f480d3002400d805f00920d2c01a8645176e2084034838b06f6104cab84069809201a403a80c280d3017c02480328097017c024861f003e0e2a024c04900be1a9403440498092002400d803500be57c43528015038e083c0dd861f0466087407f82068093002400d86a500fe012c0428049038d012e1bc8009006a51fc0a8837300950216352805f042d0126352805f00921a8c11586a728620852024c07f06f253c402f80352312207c35383730a821f3402488210f961df432283af04c2187c0c888bf27ca16e42dd80d506c23ce203fc6a500be0cba01ac03500bf1a8402f8769010a002400d864500ea01fc3558a10810b53c43ca407f9ada2c0458886d915e501e600d80088097012c885407586ca0032035c091012601a2008c0110529003e008800e80d3)) (q (ReplayFast.packedGroup 4 0x20741a7908f23290006003803b0001001600380048003001c004800100161b5c04082ed00a6001401c803f00260614006816705d6005c03d816b10de007c0d680190e9e3b247468de70e7a0054995401f8012001c00580010dae02041768053000a00e401f8013031206140068167003e01ec00b8aad0485006600480070016000436b808105da014c0028039007e004c0c48185001a059c175801700f605ac437801f10721b240d6894b0eaa1e0c12b82c5002a36a404482812616376200ac009000e002c00b800500021b5c03d800d05da014c01c803f002605ac4378081030a059c17581ad0eaa1e0c00f88390312095c16280150e9e45bc01580310496479400c8e2b261600a200cc007001208c40058077005a18ac00086d70072119403d8017050a4e5483d83f102c5005600381ad0ea236141638e3f163a377a009c0070012007c27c807b00b2004c8758022802754ec61c807102f5002e0038037000e0024000801300160db4010802d00d6009a009c00d000e002400d837d000214f41b68021005a0d7c356809700ba006404783c10c56004c118908880031ab41768001002900be0098096804f1ab404b8161091610a2000c0070012001417686c900de005c03b805900da015402280510106020400f92a500024ba474d8027007e) (q (ReplayFast.packedGroup 2 0x2400380168003000c000800b1535003e000800300160072006c00300020802005c6ab000b00148e28001000e002404b83970022002c13f9555103a448400d803b04f2003c00b959e801700440048001001600b404b945904f20854ab2839680170024003800100820094030853d0022000c01783ab001a) (ReplayFast.packedGroup 0 0x3c8005001e00040019124800b10d40024003801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32033 : (runProg 6 (evenMask 217) (s32033,get4 s32033 0) p32033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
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
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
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
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h48 h58 h64 h78 h79 h92 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have good : Claims4 f s32033 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R (R (R Z7722 u64 64) u92 92) u128 128),(R u1 Z4 1)⟩,⟨Z961,(R Z5131 u48 48),Z961,Z961⟩,⟨(R u68 Z1857 68),Z5836,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z169 68),Z4237,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,Z5310,Z1135,Z1135⟩,⟨Z2073,Z6130,Z2073,Z2073⟩,⟨(R Z2906 u128 128),(R (R Z7094 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4518 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5470 u106 106),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R Z2292 u106 106),Z6390,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3261 u128 128),(R (R Z7361 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4640,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5723 u103 103),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R Z2610 u122 122),Z6646,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3546,Z7554,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3884,Z7759,(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R Z5172 u48 48),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1928,Z5859,Z1928,Z1928⟩,⟨(R u53 Z2758 53),(R Z6940 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4288 u48 48),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1164,(R Z5371 u103 103),Z1164,Z1164⟩,⟨Z2151,(R Z6190 u92 92),Z2151,Z2151⟩,⟨(R u58 (R u57 Z2947 57) 58),Z7160,(R u58 (R u57 Z2947 57) 58),(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4548 u103 103),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1388 u92 92),Z5502,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2353,(R (R Z6446 u64 64) u128 128),Z2353,Z2353⟩,⟨Z3372,(R (R (R Z7422 u64 64) u80 80) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z757 79),Z4678,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u65 Z1698 65),(R Z5760 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R (R Z6710 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3620,Z7589,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,(R Z4146 u103 103),Z7799,Z88⟩,⟨(R u117 Z1065 117),Z5219,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1966,(R Z5970 u80 80),Z1966,Z1966⟩,⟨Z2806,(R (R Z6981 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z291,(R Z4330 u106 106),Z291,Z291⟩,⟨Z1195,(R Z5397 u48 48),Z1195,Z1195⟩,⟨Z2220,Z6270,Z2220,Z2220⟩,⟨(R u121 Z3038 121),Z7223,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4570 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1420 u32 32),(R Z5671 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2413,(R Z6510 u92 92),Z2413,Z2413⟩,⟨Z3425,(R Z7464 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z864,Z4704,Z864,Z864⟩,⟨(R Z1764 u106 106),(R Z5776 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2692,Z6773,Z2692,Z2692⟩,⟨Z3690,(R (R Z7631 u64 64) u128 128),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4186,Z7828,(R u4 Z151 4)⟩,⟨Z1113,(R Z5275 u106 106),Z1113,Z1113⟩,⟨Z1995,Z6050,Z1995,Z1995⟩,⟨(R u117 Z2847 117),(R (R Z7033 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4476 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1265 121),Z5416,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2244,(R Z6334 u80 80),Z2244,Z2244⟩,⟨(R u58 Z3177 58),(R (R Z7282 u64 64) u128 128),(R u58 Z3177 58),(R u58 Z3177 58)⟩⟩,⟨⟨(R u79 Z638 79),Z4598,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 Z1541 96),Z5698,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2502 u80 80),(R (R Z6568 u64 64) u128 128),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3491,(R Z7501 u92 92),Z3491,Z3491⟩⟩,⟨⟨Z915,Z5071,Z915,Z915⟩,⟨(R Z1817 u103 103),Z5794,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2713,(R (R Z6828 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3741,Z7682,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3832,(R Z7728 u92 92),(R u1 Z11 1)⟩,⟨Z968,(R Z5149 u106 106),Z968,Z968⟩,⟨(R u68 Z1863 68),(R Z5840 u48 48),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2745 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4245,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1146,(R Z5320 u48 48),Z1146,Z1146⟩,⟨(R Z2079 u103 103),Z6154,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R Z2910 u128 128),Z7115,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z436,(R (R Z4526 u48 48) u103 103),Z436,Z436⟩,⟨(R (R Z1340 u92 92) u122 122),Z5477,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2299,Z6402,Z2299,Z2299⟩,⟨Z3323,(R (R Z7391 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z745 79),Z4648,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u96 Z1634 96),(R (R Z5732 u48 48) u103 103),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2634 u49 49) u59 59),Z6666,(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,⟨Z3577,Z7562,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3910,(R (R Z7767 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),Z5181,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1939,Z5864,Z1939,Z1939⟩,⟨(R u53 Z2762 53),Z6953,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z228,Z4294,Z228,Z228⟩,⟨Z1172,(R Z5376 u106 106),Z1172,Z1172⟩,⟨Z2189,Z6210,Z2189,Z2189⟩,⟨(R u58 (R u57 Z2951 57) 58),(R (R Z7171 u64 64) u128 128),(R u58 (R u57 Z2951 57) 58),(R u58 (R u57 Z2951 57) 58)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4554 u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1392 u92 92),Z5508,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6458,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3384,(R (R (R Z7433 u64 64) u80 80) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),Z4684,(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1712,(R Z5764 u106 106),Z1712,Z1712⟩,⟨Z2669,Z6727,Z2669,Z2669⟩,⟨Z3639,Z7599,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4156,Z7806,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1087,(R Z5251 u48 48),Z1087,Z1087⟩,⟨Z1972,Z5990,Z1972,Z1972⟩,⟨(R u53 Z2810 53),(R (R (R Z6991 u64 64) u92 92) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4342 u48 48),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u96 Z1210 96),(R Z5402 u48 48),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2224,(R (R Z6290 u64 64) u128 128),Z2224,Z2224⟩,⟨Z3052,(R Z7244 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z574 68),(R Z4578 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u29 (R Z1470 u25 25) 29) u61 61),Z5681,(R (R u29 (R Z1470 u25 25) 29) u61 61),(R (R u29 (R Z1470 u25 25) 29) u61 61)⟩,⟨(R u79 Z2431 79),(R Z6524 u92 92),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3441,(R (R (R Z7473 u64 64) u80 80) u128 128),Z3441,Z3441⟩⟩,⟨⟨Z885,Z4716,Z885,Z885⟩,⟨Z1773,(R Z5780 u106 106),Z1773,Z1773⟩,⟨Z2697,(R Z6787 u80 80),Z2697,Z2697⟩,⟨Z3707,(R (R (R Z7642 u64 64) u92 92) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4206,(R (R Z7836 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1118,(R Z5285 u48 48),Z1118,Z1118⟩,⟨Z2033,Z6076,Z2033,Z2033⟩,⟨Z2878,(R Z7042 u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z372 68),(R Z4485 u48 48),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1277 121),(R Z5447 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2267 u48 48),(R (R (R Z6346 u64 64) u80 80) u128 128),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R (R Z3207 u122 122) u128 128),(R (R Z7291 u64 64) u128 128),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R u78 Z685 78),Z4608,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1545 78),Z5703,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6592,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3500,(R (R Z7511 u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨Z922,Z5079,Z922,Z922⟩,⟨(R u4 Z1827 4),Z5812,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2717,(R Z6836 u92 92),Z2717,Z2717⟩,⟨Z3786,(R Z7693 u92 92),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,Z7737,(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R Z5154 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1879 53),(R Z5845 u48 48),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2750 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4254,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1154,(R Z5353 u106 106),Z1154,Z1154⟩,⟨(R u121 Z2121 121),(R (R Z6166 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2937 121),Z7134,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z464,(R Z4534 u103 103),Z464,Z464⟩,⟨Z1349,Z5485,Z1349,Z1349⟩,⟨(R (R Z2321 u41 41) u61 61),Z6422,(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,⟨Z3339,(R (R Z7400 u80 80) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z749 79),(R Z4657 u48 48),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z5741 u103 103),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2646,Z6678,Z2646,Z2646⟩,⟨Z3585,Z7568,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3966,(R (R Z7786 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),Z5191,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1947,Z5868,Z1947,Z1947⟩,⟨(R u117 Z2782 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4302,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1177,(R Z5381 u106 106),Z1177,Z1177⟩,⟨Z2207,Z6224,Z2207,Z2207⟩,⟨(R u58 (R u57 Z2955 57) 58),(R (R Z7187 u64 64) u128 128),(R u58 (R u57 Z2955 57) 58),(R u58 (R u57 Z2955 57) 58)⟩⟩,⟨⟨Z543,(R (R Z4562 u48 48) u106 106),Z543,Z543⟩,⟨Z1398,(R Z5661 u103 103),Z1398,Z1398⟩,⟨(R u78 Z2384 78),Z6486,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3412,(R (R (R (R Z7443 u64 64) u80 80) u92 92) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),Z4690,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R (R Z5768 u48 48) u106 106),Z1735,Z1735⟩,⟨Z2677,Z6734,Z2677,Z2677⟩,⟨Z3647,(R (R Z7611 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4166,(R (R Z7814 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1094,(R (R Z5261 u48 48) u103 103),Z1094,Z1094⟩,⟨Z1976,Z6010,Z1976,Z1976⟩,⟨(R u53 Z2820 53),Z7009,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4361,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1217 96),Z5406,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2235,(R Z6302 u80 80),Z2235,Z2235⟩,⟨(R (R (R Z3100 u92 92) u122 122) u128 128),(R (R Z7256 u64 64) u128 128),(R (R (R Z3100 u92 92) u122 122) u128 128),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z599,(R Z4582 u106 106),Z599,Z599⟩,⟨(R u29 Z1505 29),Z5686,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u79 Z2440 79),Z6534,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3470,(R (R (R Z7482 u64 64) u80 80) u128 128),Z3470,Z3470⟩⟩,⟨⟨Z895,Z4724,Z895,Z895⟩,⟨Z1789,(R Z5784 u106 106),Z1789,Z1789⟩,⟨Z2701,Z6802,Z2701,Z2701⟩,⟨Z3725,Z7662,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4214 u106 106),(R (R Z7842 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1123,(R Z5297 u48 48),Z1123,Z1123⟩,⟨(R Z2052 u48 48),Z6092,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z2883 u64 64),(R Z7070 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z387,Z4496,Z387,Z387⟩,⟨Z1300,(R Z5460 u103 103),Z1300,Z1300⟩,⟨Z2275,(R Z6358 u92 92),Z2275,Z2275⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R Z7319 u64 64) u128 128),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z695 78),Z4618,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u29 Z1566 29),(R (R (R Z5710 u48 48) u103 103) u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6606,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3527,(R (R (R Z7521 u64 64) u92 92) u128 128),Z3527,Z3527⟩⟩,⟨⟨Z940,Z5084,Z940,Z940⟩,⟨(R u4 Z1834 4),(R Z5817 u48 48),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3795,(R Z7701 u92 92),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,Z7751,(R u65 Z23 65)⟩,⟨(R u4 Z984 4),Z5163,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),(R Z5852 u48 48),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4278,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1160,Z5362,Z1160,Z1160⟩,⟨(R u121 Z2128 121),Z6178,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2942 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4542 u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1381,(R Z5493 u48 48),Z1381,Z1381⟩,⟨Z2345,Z6434,Z2345,Z2345⟩,⟨Z3353,(R (R (R Z7410 u64 64) u80 80) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z4672 u48 48),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u1 Z1663 1),(R Z5751 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R (R Z6698 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3594,(R Z7582 u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4130,(R (R Z7793 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),Z5206,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1961,Z5954,Z1961,Z1961⟩,⟨(R u117 Z2786 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4310,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1181,Z5389,Z1181,Z1181⟩,⟨(R (R Z2215 u41 41) u59 59),(R Z6234 u80 80),(R (R Z2215 u41 41) u59 59),(R (R Z2215 u41 41) u59 59)⟩,⟨(R u121 Z3028 121),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4566 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1416 u32 32),(R Z5667 u106 106),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R u78 Z2394 78),(R Z6498 u92 92),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3418,(R (R (R Z7460 u64 64) u80 80) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z845 65),Z4698,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u106 106),(R (R Z5772 u48 48) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2683,Z6745,Z2683,Z2683⟩,⟨Z3682,(R (R Z7622 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4174,Z7821,(R u4 Z147 4)⟩,⟨Z1102,(R Z5269 u106 106),Z1102,Z1102⟩,⟨Z1982,(R (R Z6026 u64 64) u128 128),Z1982,Z1982⟩,⟨(R u117 Z2834 117),Z7023,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4368,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1224,Z5411,Z1224,Z1224⟩,⟨Z2239,(R Z6318 u80 80),Z2239,Z2239⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7271 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4588 u106 106),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u96 Z1537 96),Z5693,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2481,Z6550,Z2481,Z2481⟩,⟨Z3475,(R (R (R Z7488 u64 64) u80 80) u128 128),Z3475,Z3475⟩⟩,⟨⟨Z908,Z4730,Z908,Z908⟩,⟨(R Z1813 u103 103),(R Z5788 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2706,Z6814,Z2706,Z2706⟩,⟨Z3735,(R (R Z7672 u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4228 u48 48),(R (R Z7850 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1127,Z5303,Z1127,Z1127⟩,⟨Z2067,(R Z6110 u80 80),Z2067,Z2067⟩,⟨Z2897,(R (R (R Z7081 u64 64) u80 80) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z415 65),Z4510,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1319,(R Z5464 u106 106),Z1319,Z1319⟩,⟨Z2287,Z6374,Z2287,Z2287⟩,⟨(R (R Z3237 u59 59) u61 61),(R (R Z7342 u64 64) u128 128),(R (R Z3237 u59 59) u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4624 u48 48),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R (R Z5716 u103 103) u106 106),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2602,Z6630,Z2602,Z2602⟩,⟨Z3536,(R (R Z7538 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨Z952,(R Z5092 u106 106),Z952,Z952⟩,⟨(R u68 Z1848 68),Z5826,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3806,(R (R (R Z7711 u64 64) u92 92) u128 128),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R Z7723 u92 92),(R u1 Z5 1)⟩,⟨Z964,Z5136,Z964,Z964⟩,⟨(R u68 Z1859 68),Z5837,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),Z6878,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z170 68),Z4240,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1137,Z5311,Z1137,Z1137⟩,⟨Z2076,Z6142,Z2076,Z2076⟩,⟨(R Z2907 u128 128),(R (R Z7106 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4520 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z5471 u106 106),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2293,Z6394,Z2293,Z2293⟩,⟨Z3263,(R (R Z7369 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u79 Z742 79),Z4642,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u79 Z1596 79),(R (R Z5725 u48 48) u103 103),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R Z2611 u122 122),(R (R Z6650 u64 64) u128 128),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3548,(R (R Z7556 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3885,(R (R Z7762 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z5174 u48 48),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1931,Z5860,Z1931,Z1931⟩,⟨(R u53 Z2759 53),(R Z6942 u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4290,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1165,(R Z5372 u103 103),Z1165,Z1165⟩,⟨Z2154,Z6194,Z2154,Z2154⟩,⟨(R u58 (R u57 Z2948 57) 58),(R (R Z7162 u64 64) u128 128),(R u58 (R u57 Z2948 57) 58),(R u58 (R u57 Z2948 57) 58)⟩⟩,⟨⟨Z517,(R Z4550 u103 103),Z517,Z517⟩,⟨(R Z1389 u92 92),Z5504,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2354,(R (R Z6448 u64 64) u128 128),Z2354,Z2354⟩,⟨Z3373,(R Z7428 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4680,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1700 65),(R (R Z5761 u48 48) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,(R Z6716 u80 80),Z2666,Z2666⟩,⟨Z3633,Z7593,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4148 u103 103),Z7801,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1070 u93 93),Z5220,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1968,Z5974,Z1968,Z1968⟩,⟨(R u53 Z2807 53),(R Z6988 u92 92),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4332 u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1203 u32 32),(R Z5399 u48 48),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2221,Z6274,Z2221,Z2221⟩,⟨(R u121 Z3039 121),(R (R Z7226 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4572 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u29 Z1450 29),(R Z5673 u48 48),(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨Z2415,(R Z6514 u92 92),Z2415,Z2415⟩,⟨Z3427,(R Z7466 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z865,Z4706,Z865,Z865⟩,⟨Z1765,(R Z5777 u106 106),Z1765,Z1765⟩,⟨Z2693,(R (R Z6778 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3691,(R (R Z7632 u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4188,(R (R Z7829 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1114,(R Z5276 u106 106),Z1114,Z1114⟩,⟨Z1998,Z6052,Z1998,Z1998⟩,⟨(R Z2857 u103 103),(R (R Z7035 u64 64) u128 128),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u68 Z361 68),Z4478,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),Z5417,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,(R Z6338 u80 80),Z2245,Z2245⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7286 u64 64) u128 128),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z640 79),Z4599,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5699,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6574,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3493,Z7506,Z3493,Z3493⟩⟩,⟨⟨Z916,Z5073,Z916,Z916⟩,⟨Z1818,(R Z5800 u48 48),Z1818,Z1818⟩,⟨Z2714,(R Z6831 u92 92),Z2714,Z2714⟩,⟨Z3743,(R (R Z7684 u64 64) u128 128),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R (R (R Z7729 u64 64) u92 92) u128 128),(R u1 Z12 1)⟩,⟨Z969,(R (R Z5150 u48 48) u106 106),Z969,Z969⟩,⟨(R u68 Z1864 68),(R Z5841 u48 48),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2747 117),Z6889,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4246,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1150,Z5322,Z1150,Z1150⟩,⟨(R Z2080 u103 103),Z6158,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2911 u128 128),(R (R Z7117 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z440,(R (R Z4528 u48 48) u103 103),Z440,Z440⟩,⟨Z1341,Z5479,Z1341,Z1341⟩,⟨Z2304,(R Z6406 u92 92),Z2304,Z2304⟩,⟨Z3327,Z7392,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z746 79),(R Z4650 u48 48),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),(R (R Z5734 u48 48) u103 103),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩,⟨(R (R Z2635 u49 49) u59 59),(R (R Z6670 u64 64) u128 128),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,⟨Z3581,(R (R Z7565 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3914,(R (R Z7768 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),Z5186,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1940,Z5865,Z1940,Z1940⟩,⟨(R u53 Z2763 53),Z6955,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4296,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1174,(R Z5378 u106 106),Z1174,Z1174⟩,⟨Z2194,Z6214,Z2194,Z2194⟩,⟨(R u58 (R u57 Z2952 57) 58),(R (R Z7172 u64 64) u128 128),(R u58 (R u57 Z2952 57) 58),(R u58 (R u57 Z2952 57) 58)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4556 u106 106),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1393,(R (R Z5653 u103 103) u106 106),Z1393,Z1393⟩,⟨Z2376,Z6468,Z2376,Z2376⟩,⟨Z3385,(R (R Z7440 u80 80) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z4685,(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1717,(R Z5765 u106 106),Z1717,Z1717⟩,⟨Z2671,(R (R Z6730 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3641,Z7601,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4158,(R (R Z7807 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,Z5255,Z1088,Z1088⟩,⟨Z1973,Z5994,Z1973,Z1973⟩,⟨(R u53 Z2817 53),Z6997,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4344 u48 48),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1212,Z5403,Z1212,Z1212⟩,⟨Z2225,(R (R Z6292 u64 64) u128 128),Z2225,Z2225⟩,⟨Z3072,(R Z7245 u92 92),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z581 68),(R Z4579 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u29 (R Z1472 u25 25) 29) u61 61),Z5682,(R (R u29 (R Z1472 u25 25) 29) u61 61),(R (R u29 (R Z1472 u25 25) 29) u61 61)⟩,⟨Z2433,(R Z6526 u92 92),Z2433,Z2433⟩,⟨Z3445,(R Z7475 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z887,Z4718,Z887,Z887⟩,⟨Z1782,(R Z5781 u106 106),Z1782,Z1782⟩,⟨Z2698,(R Z6789 u80 80),Z2698,Z2698⟩,⟨Z3710,(R (R Z7651 u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4208,Z7837,(R u4 Z157 4)⟩,⟨Z1119,Z5290,Z1119,Z1119⟩,⟨Z2034,Z6078,Z2034,Z2034⟩,⟨(R Z2880 u64 64),(R (R Z7052 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4490,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1282 u93 93),Z5452,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2268 u48 48),(R (R (R Z6348 u64 64) u80 80) u128 128),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R Z3208 u128 128),(R (R Z7292 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u78 Z686 78),Z4613,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1546 78),Z5705,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6594,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3501,(R Z7512 u92 92),Z3501,Z3501⟩⟩,⟨⟨Z926,Z5080,Z926,Z926⟩,⟨(R u4 Z1828 4),Z5814,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2718,(R (R (R Z6838 u64 64) u92 92) u128 128),Z2718,Z2718⟩,⟨Z3787,(R Z7694 u92 92),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R (R Z7740 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R Z5155 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1885 53),(R Z5848 u48 48),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2751 117),(R Z6902 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4272 u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1156,(R Z5356 u48 48),Z1156,Z1156⟩,⟨(R u121 Z2123 121),(R (R Z6168 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),(R (R Z7136 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4536 u103 103),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1358,Z5486,Z1358,Z1358⟩,⟨Z2325,Z6424,Z2325,Z2325⟩,⟨Z3341,(R Z7407 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z750 79),(R Z4665 u48 48),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R Z5746 u103 103),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128)⟩,⟨Z2649,Z6682,Z2649,Z2649⟩,⟨Z3586,Z7574,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4122,Z7788,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 (R u29 Z1032 29) 53),Z5192,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨Z1951,Z5869,Z1951,Z1951⟩,⟨(R u117 Z2783 117),Z6961,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4305,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1178,(R Z5383 u48 48),Z1178,Z1178⟩,⟨(R (R Z2210 u41 41) u59 59),Z6226,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨(R u58 (R u57 Z2956 57) 58),(R (R Z7191 u80 80) u92 92),(R u58 (R u57 Z2956 57) 58),(R u58 (R u57 Z2956 57) 58)⟩⟩,⟨⟨Z546,(R (R Z4563 u48 48) u106 106),Z546,Z546⟩,⟨Z1403,(R Z5663 u106 106),Z1403,Z1403⟩,⟨Z2388,(R (R Z6490 u64 64) u128 128),Z2388,Z2388⟩,⟨Z3413,(R Z7449 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R (R Z833 u25 25) u49 49),Z4692,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,⟨Z1738,(R (R Z5769 u48 48) u106 106),Z1738,Z1738⟩,⟨Z2678,Z6736,Z2678,Z2678⟩,⟨Z3651,Z7614,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4168,(R (R Z7816 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z1096,(R Z5265 u103 103),Z1096,Z1096⟩,⟨Z1978,Z6018,Z1978,Z1978⟩,⟨(R u53 Z2821 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4362,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1219 96),Z5407,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2236,(R (R Z6306 u80 80) u92 92),Z2236,Z2236⟩,⟨(R (R (R Z3101 u92 92) u122 122) u128 128),Z7259,(R (R (R Z3101 u92 92) u122 122) u128 128),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u29 Z619 29),(R Z4584 u106 106),(R u29 Z619 29),(R u29 Z619 29)⟩,⟨(R u29 Z1507 29),(R Z5687 u48 48),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u79 Z2443 79),Z6538,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3471,(R Z7483 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z899,Z4726,Z899,Z899⟩,⟨Z1790,(R Z5785 u106 106),Z1790,Z1790⟩,⟨Z2703,Z6803,Z2703,Z2703⟩,⟨Z3727,(R (R Z7666 u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4216 u106 106),Z7843,(R u68 Z162 68)⟩,⟨Z1124,Z5298,Z1124,Z1124⟩,⟨Z2053,Z6094,Z2053,Z2053⟩,⟨Z2891,(R (R Z7071 u80 80) u92 92),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z389 1),Z4504,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1302,(R Z5461 u103 103),Z1302,Z1302⟩,⟨Z2276,Z6362,Z2276,Z2276⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z7328,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4620,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u29 Z1568 29),(R (R Z5713 u103 103) u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2560,Z6622,Z2560,Z2560⟩,⟨Z3528,Z7528,Z3528,Z3528⟩⟩,⟨⟨Z941,Z5085,Z941,Z941⟩,⟨(R u4 Z1836 4),(R Z5821 u48 48),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3799,(R (R (R Z7704 u64 64) u92 92) u128 128),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R (R Z7753 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z5164,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),Z5855,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2755 53),Z6928,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4280,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1161,(R (R Z5363 u103 103) u106 106),Z1161,Z1161⟩,⟨(R Z2131 u106 106),Z6182,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2943 121),Z7156,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4544 u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1384,Z5494,Z1384,Z1384⟩,⟨Z2346,Z6438,Z2346,Z2346⟩,⟨Z3355,(R Z7416 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4673,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u65 Z1689 65),(R Z5752 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,(R (R Z6700 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3595,(R Z7584 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4132,(R (R Z7795 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),Z5207,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1962,Z5958,Z1962,Z1962⟩,⟨(R u117 Z2787 117),Z6972,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4324,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1182,(R Z5390 u48 48),Z1182,Z1182⟩,⟨Z2216,Z6242,Z2216,Z2216⟩,⟨(R u121 Z3029 121),Z7205,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4567 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1417 u32 32),(R Z5668 u106 106),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2395 u106 106),(R Z6502 u92 92),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3420,(R Z7461 u80 80),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z849 65),Z4700,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,(R (R Z5773 u48 48) u106 106),Z1761,Z1761⟩,⟨Z2684,(R (R Z6747 u64 64) u128 128),Z2684,Z2684⟩,⟨Z3683,(R (R Z7626 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4181,(R (R Z7822 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1103,(R (R Z5270 u48 48) u106 106),Z1103,Z1103⟩,⟨Z1984,(R (R Z6028 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u117 Z2836 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4470 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1226 96),Z5412,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2240,(R Z6322 u80 80),Z2240,Z2240⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7274,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4590,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5694,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2482,Z6558,Z2482,Z2482⟩,⟨Z3485,Z7491,Z3485,Z3485⟩⟩,⟨⟨Z911,Z4732,Z911,Z911⟩,⟨(R Z1814 u103 103),(R Z5789 u48 48),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2707,(R (R Z6817 u64 64) u128 128),Z2707,Z2707⟩,⟨Z3737,Z7674,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4230,(R (R Z7851 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1128,Z5306,Z1128,Z1128⟩,⟨Z2068,Z6114,Z2068,Z2068⟩,⟨Z2898,Z7085,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4513 u103 103) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1320,(R Z5465 u106 106),Z1320,Z1320⟩,⟨(R Z2289 u106 106),Z6378,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3258 u128 128),(R Z7349 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4626,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u96 Z1586 96),(R (R Z5718 u48 48) u103 103),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2607 u122 122),Z6634,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3538,(R (R Z7545 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z954,Z5100,Z954,Z954⟩,⟨(R u68 Z1851 68),Z5830,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2738 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3808,(R (R (R Z7717 u64 64) u92 92) u128 128),Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R (R (R Z7726 u64 64) u92 92) u128 128),(R u1 Z7 1)⟩,⟨Z966,(R (R Z5138 u103 103) u106 106),Z966,Z966⟩,⟨(R u68 Z1860 68),(R Z5838 u48 48),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2743 117),(R (R Z6880 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z171 68),Z4242,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1139,Z5312,Z1139,Z1139⟩,⟨(R Z2077 u103 103),Z6146,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2908,Z7111,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z428 65),(R Z4522 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5472 u106 106),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R Z2294 u106 106),(R (R Z6398 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3317,(R (R Z7382 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),Z4644,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1597,(R Z5729 u103 103),Z1597,Z1597⟩,⟨Z2613,(R (R Z6652 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3550,(R (R Z7560 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,Z7763,(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R Z5176 u48 48),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1935,Z5861,Z1935,Z1935⟩,⟨(R u53 Z2760 53),(R Z6943 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4292,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1167,(R Z5374 u106 106),Z1167,Z1167⟩,⟨(R u58 Z2155 58),Z6206,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u58 (R u57 Z2949 57) 58),Z7167,(R u58 (R u57 Z2949 57) 58),(R u58 (R u57 Z2949 57) 58)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4552 u103 103),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1390 u92 92),Z5506,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2356,(R Z6450 u92 92),Z2356,Z2356⟩,⟨Z3375,(R Z7430 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4682,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u65 Z1703 65),(R Z5762 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,Z6719,Z2667,Z2667⟩,⟨Z3635,Z7594,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4150 u106 106),(R (R Z7802 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,(R Z5248 u106 106),Z1076,Z1076⟩,⟨Z1969,Z5978,Z1969,Z1969⟩,⟨(R u53 Z2808 53),(R Z6989 u92 92),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4336,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1207 u32 32),(R Z5400 u48 48),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2222,Z6278,Z2222,Z2222⟩,⟨(R u121 Z3040 121),(R (R Z7237 u64 64) u128 128),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4576 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u29 Z1455 29),Z5678,(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨Z2418,(R Z6518 u92 92),Z2418,Z2418⟩,⟨Z3428,(R (R (R Z7467 u64 64) u80 80) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z877,Z4708,Z877,Z877⟩,⟨Z1770,(R Z5778 u106 106),Z1770,Z1770⟩,⟨Z2694,(R Z6781 u80 80),Z2694,Z2694⟩,⟨Z3692,(R Z7639 u92 92),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4190,(R (R Z7831 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1115,Z5283,Z1115,Z1115⟩,⟨Z2030,Z6062,Z2030,Z2030⟩,⟨Z2859,(R (R Z7036 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z366 68),Z4480,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),(R Z5444 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2250,(R Z6340 u80 80),Z2250,Z2250⟩,⟨(R (R Z3205 u122 122) u128 128),Z7287,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4600,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1543 78),Z5700,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6578,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3495,Z7508,Z3495,Z3495⟩⟩,⟨⟨Z917,(R Z5077 u103 103),Z917,Z917⟩,⟨(R u4 Z1822 4),(R Z5801 u48 48),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2715,(R Z6833 u92 92),Z2715,Z2715⟩,⟨Z3750,(R (R Z7686 u64 64) u128 128),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R (R (R Z7731 u64 64) u92 92) u128 128),(R u1 Z13 1)⟩,⟨Z970,(R Z5151 u106 106),Z970,Z970⟩,⟨Z1871,(R Z5842 u48 48),Z1871,Z1871⟩,⟨(R u117 Z2748 117),Z6898,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z175,Z4248,Z175,Z175⟩,⟨Z1151,Z5325,Z1151,Z1151⟩,⟨(R Z2081 u103 103),Z6160,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2935 121),(R Z7124 u92 92),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4530 u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1346,(R Z5481 u48 48),Z1346,Z1346⟩,⟨(R (R Z2316 u41 41) u61 61),Z6410,(R (R Z2316 u41 41) u61 61),(R (R Z2316 u41 41) u61 61)⟩,⟨Z3331,(R (R Z7394 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z747 79),(R Z4652 u48 48),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R Z5736 u48 48) u103 103),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨(R (R Z2639 u49 49) u59 59),(R (R Z6672 u64 64) u128 128),(R (R Z2639 u49 49) u59 59),(R (R Z2639 u49 49) u59 59)⟩,⟨Z3582,(R (R Z7566 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3934 u106 106),(R (R Z7775 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),Z5188,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1942,Z5866,Z1942,Z1942⟩,⟨(R u117 Z2780 117),Z6956,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4298,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1175,(R Z5379 u106 106),Z1175,Z1175⟩,⟨Z2196,Z6218,Z2196,Z2196⟩,⟨(R u58 (R u57 Z2953 57) 58),Z7182,(R u58 (R u57 Z2953 57) 58),(R u58 (R u57 Z2953 57) 58)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4558 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1396,(R Z5655 u103 103),Z1396,Z1396⟩,⟨(R u78 Z2378 78),Z6482,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3386,(R (R Z7441 u80 80) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4686,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1729,(R Z5766 u106 106),Z1729,Z1729⟩,⟨Z2672,Z6732,Z2672,Z2672⟩,⟨Z3642,(R (R Z7604 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4161 u48 48),Z7808,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1090,Z5256,Z1090,Z1090⟩,⟨Z1974,Z6002,Z1974,Z1974⟩,⟨(R u53 Z2818 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z334,Z4346,Z334,Z334⟩,⟨(R u96 Z1213 96),Z5404,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2230,(R Z6294 u80 80),Z2230,Z2230⟩,⟨Z3086,(R (R (R Z7247 u64 64) u92 92) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z587 68),(R Z4580 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u29 (R Z1473 u25 25) 29) u61 61),Z5684,(R (R u29 (R Z1473 u25 25) 29) u61 61),(R (R u29 (R Z1473 u25 25) 29) u61 61)⟩,⟨(R u79 Z2434 79),(R (R (R Z6530 u64 64) u92 92) u128 128),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3446,(R Z7477 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z888,Z4721,Z888,Z888⟩,⟨Z1787,(R Z5782 u106 106),Z1787,Z1787⟩,⟨Z2699,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2699,Z2699⟩,⟨Z3719,Z7656,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4212 u103 103),(R (R Z7839 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1121,(R Z5294 u48 48),Z1121,Z1121⟩,⟨Z2036,Z6082,Z2036,Z2036⟩,⟨(R Z2881 u64 64),Z7062,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4491,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,(R (R Z5454 u103 103) u106 106),Z1288,Z1288⟩,⟨Z2273,Z6350,Z2273,Z2273⟩,⟨(R Z3209 u122 122),(R Z7295 u80 80),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u78 Z687 78),Z4614,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1553,Z5707,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6598 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3503,(R Z7518 u92 92),Z3503,Z3503⟩⟩,⟨⟨Z935,(R Z5081 u48 48),Z935,Z935⟩,⟨(R u4 Z1831 4),Z5815,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),Z6844,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3789,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,Z7745,(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R Z5156 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),(R Z5849 u48 48),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),Z6904,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4274 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1157,Z5360,Z1157,Z1157⟩,⟨(R u121 Z2125 121),Z6170,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),Z7142,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4538 u103 103),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1363 u25 25) u59 59),(R Z5490 u48 48),(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩,⟨Z2342,Z6426,Z2342,Z2342⟩,⟨Z3351,(R Z7408 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z751 79),(R Z4668 u48 48),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R Z5748 u103 103),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128)⟩,⟨Z2658,(R (R Z6686 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3589,Z7576,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4124,(R (R Z7790 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R Z5198 u106 106),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z1954,Z5871,Z1954,Z1954⟩,⟨(R u117 Z2784 117),Z6964,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4306,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1179,Z5387,Z1179,Z1179⟩,⟨(R (R Z2212 u41 41) u59 59),(R (R Z6230 u64 64) u128 128),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨(R u121 Z3026 121),(R Z7198 u80 80),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4564 u48 48) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1409,(R (R Z5665 u48 48) u106 106),Z1409,Z1409⟩,⟨(R u78 Z2389 78),(R (R Z6492 u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3415,(R Z7450 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z840 65),Z4694,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,(R (R Z5770 u48 48) u106 106),Z1744,Z1744⟩,⟨Z2679,Z6740,Z2679,Z2679⟩,⟨Z3675,(R (R Z7617 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4170,(R (R Z7817 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1097,(R Z5266 u103 103),Z1097,Z1097⟩,⟨Z1979,Z6020,Z1979,Z1979⟩,⟨(R u53 Z2822 53),Z7018,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4364,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1222 96),Z5408,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2237,(R Z6310 u80 80),Z2237,Z2237⟩,⟨(R (R Z3102 u92 92) u122 122),Z7261,(R (R Z3102 u92 92) u122 122),(R (R Z3102 u92 92) u122 122)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4585 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u29 Z1509 29),(R Z5691 u48 48),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u79 Z2446 79),Z6542,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3472,(R (R (R Z7485 u64 64) u80 80) u128 128),Z3472,Z3472⟩⟩,⟨⟨Z903,Z4728,Z903,Z903⟩,⟨Z1799,(R Z5786 u106 106),Z1799,Z1799⟩,⟨Z2704,(R (R Z6805 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3729,Z7669,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4220,(R (R Z7847 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1125,Z5301,Z1125,Z1125⟩,⟨(R Z2055 u48 48),(R (R Z6098 u64 64) u128 128),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2892,(R Z7078 u80 80),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z392 1),Z4506,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1305,(R Z5462 u103 103),Z1305,Z1305⟩,⟨Z2278,Z6366,Z2278,Z2278⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z7331 u64 64) u128 128),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4621 u48 48),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1571,(R (R Z5714 u103 103) u106 106),Z1571,Z1571⟩,⟨Z2576,(R (R Z6626 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3531,(R (R Z7530 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z942,Z5086,Z942,Z942⟩,⟨(R u4 Z1837 4),(R Z5822 u48 48),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),Z6856,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3801,(R Z7706 u92 92),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,Z7756,(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z5165 u48 48),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1917 117),Z5856,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2756 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4285 u48 48),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1162,(R (R Z5366 u48 48) u103 103),Z1162,Z1162⟩,⟨Z2147,Z6184,Z2147,Z2147⟩,⟨(R u121 Z2944 121),(R (R Z7157 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z493,(R Z4545 u103 103),Z493,Z493⟩,⟨Z1385,Z5498,Z1385,Z1385⟩,⟨Z2347,Z6440,Z2347,Z2347⟩,⟨Z3357,(R Z7419 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4674,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u65 Z1692 65),(R Z5758 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2662,(R (R Z6706 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3596,(R Z7586 u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4142,(R (R Z7796 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5212 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,Z5962,Z1963,Z1963⟩,⟨(R u117 Z2788 117),Z6976,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z277,(R Z4328 u103 103),Z277,Z277⟩,⟨Z1186,Z5394,Z1186,Z1186⟩,⟨Z2217,Z6254,Z2217,Z2217⟩,⟨(R u121 Z3036 121),(R (R Z7214 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4568 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1418,(R Z5669 u106 106),Z1418,Z1418⟩,⟨Z2401,(R Z6506 u92 92),Z2401,Z2401⟩,⟨Z3422,(R Z7462 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),Z4701,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u106 106),(R Z5774 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2689,Z6758,Z2689,Z2689⟩,⟨Z3684,Z7627,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4182,(R (R Z7826 u64 64) u128 128),(R u4 Z149 4)⟩,⟨Z1105,(R Z5273 u106 106),Z1105,Z1105⟩,⟨Z1986,Z6036,Z1986,Z1986⟩,⟨(R u117 Z2843 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4472 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1228 96),Z5413,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2241,(R Z6326 u80 80),Z2241,Z2241⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7277 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4592,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1539 96),Z5695,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2485,Z6562,Z2485,Z2485⟩,⟨Z3488,Z7493,Z3488,Z3488⟩⟩,⟨⟨Z913,Z5057,Z913,Z913⟩,⟨Z1815,Z5790,Z1815,Z1815⟩,⟨Z2709,Z6823,Z2709,Z2709⟩,⟨Z3738,(R (R Z7677 u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4232,(R (R Z7852 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1129,Z5308,Z1129,Z1129⟩,⟨Z2070,Z6118,Z2070,Z2070⟩,⟨Z2901,Z7087,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4514 u103 103) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,(R (R Z5466 u48 48) u106 106),Z1322,Z1322⟩,⟨(R Z2290 u106 106),Z6382,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3259 u128 128),(R (R (R Z7352 u64 64) u92 92) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4628,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5719 u103 103),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R Z2608 u122 122),Z6638,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3540,(R (R Z7551 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z956,Z5101,Z956,Z956⟩,⟨(R u68 Z1853 68),Z5833,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2739 117),Z6871,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3809,(R Z7719 u92 92),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R Z7727 u92 92),(R u1 Z8 1)⟩,⟨Z967,(R (R Z5141 u48 48) u103 103),Z967,Z967⟩,⟨(R u68 Z1862 68),(R Z5839 u48 48),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2744 117),(R (R Z6882 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4244,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1143,(R Z5317 u106 106),Z1143,Z1143⟩,⟨(R Z2078 u103 103),Z6150,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2909 u128 128),Z7112,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4524 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1339 u122 122),(R Z5474 u48 48),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2295,(R (R Z6400 u64 64) u128 128),Z2295,Z2295⟩,⟨Z3319,(R (R Z7387 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z744 79),Z4646,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u79 Z1598 79),(R Z5730 u103 103),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2623,Z6654,Z2623,Z2623⟩,⟨Z3575,Z7561,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3906,(R (R Z7765 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R Z5177 u48 48),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,Z5862,Z1937,Z1937⟩,⟨(R u53 Z2761 53),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z225,Z4293,Z225,Z225⟩,⟨Z1169,(R (R Z5375 u48 48) u106 106),Z1169,Z1169⟩,⟨(R Z2158 u41 41),Z6208,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨(R u58 (R u57 Z2950 57) 58),(R (R Z7169 u64 64) u128 128),(R u58 (R u57 Z2950 57) 58),(R u58 (R u57 Z2950 57) 58)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4553 u106 106),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1391 u92 92),Z5507,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2365,Z6454,Z2365,Z2365⟩,⟨Z3382,(R Z7431 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),Z4683,(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1706,(R Z5763 u106 106),Z1706,Z1706⟩,⟨Z2668,Z6725,Z2668,Z2668⟩,⟨Z3637,(R (R Z7596 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4152 u106 106),Z7805,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1084,Z5250,Z1084,Z1084⟩,⟨Z1971,(R Z5986 u92 92),Z1971,Z1971⟩,⟨(R u53 Z2809 53),(R Z6990 u92 92),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z306 u15 15),Z4340,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1208 u32 32),(R Z5401 u48 48),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2223,Z6286,Z2223,Z2223⟩,⟨(R u121 Z3041 121),(R Z7242 u92 92),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4577 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u29 (R Z1469 u25 25) 29) u61 61),(R Z5680 u48 48),(R (R u29 (R Z1469 u25 25) 29) u61 61),(R (R u29 (R Z1469 u25 25) 29) u61 61)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z6522 u92 92),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3430,(R Z7472 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z882,Z4714,Z882,Z882⟩,⟨Z1771,(R Z5779 u106 106),Z1771,Z1771⟩,⟨Z2696,(R Z6785 u80 80),Z2696,Z2696⟩,⟨Z3696,(R Z7641 u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4196,(R (R Z7832 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1116,Z5284,Z1116,Z1116⟩,⟨Z2031,Z6074,Z2031,Z2031⟩,⟨Z2869,(R Z7038 u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u68 Z367 68),Z4484,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1276 121),Z5446,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2264 u48 48),(R Z6342 u80 80),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R Z3206 u122 122) u128 128),(R (R Z7289 u64 64) u128 128),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u78 Z684 78),Z4604,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1544,Z5702,Z1544,Z1544⟩,⟨(R (R Z2505 u80 80) u128 128),Z6588,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3498,Z7510,Z3498,Z3498⟩⟩,⟨⟨Z919,(R Z5078 u106 106),Z919,Z919⟩,⟨(R u4 Z1825 4),Z5805,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2716,(R Z6835 u92 92),Z2716,Z2716⟩,⟨Z3756,(R (R Z7687 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R (R (R Z7732 u64 64) u92 92) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R Z5153 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),(R Z5843 u48 48),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),Z6899,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4252,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1153,Z5326,Z1153,Z1153⟩,⟨Z2082,Z6162,Z2082,Z2082⟩,⟨(R u121 Z2936 121),(R (R (R Z7127 u64 64) u92 92) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4532 u103 103),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1347,Z5483,Z1347,Z1347⟩,⟨(R (R Z2320 u41 41) u61 61),Z6414,(R (R Z2320 u41 41) u61 61),(R (R Z2320 u41 41) u61 61)⟩,⟨Z3337,(R (R Z7397 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z748 79),(R Z4656 u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R (R Z5737 u48 48) u103 103),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128)⟩,⟨Z2645,Z6674,Z2645,Z2645⟩,⟨Z3583,(R Z7567 u92 92),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3962,(R (R Z7781 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1023,Z5190,Z1023,Z1023⟩,⟨Z1945,Z5867,Z1945,Z1945⟩,⟨(R u117 Z2781 117),Z6957,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z251,Z4300,Z251,Z251⟩,⟨Z1176,(R Z5380 u106 106),Z1176,Z1176⟩,⟨Z2198,Z6222,Z2198,Z2198⟩,⟨(R u58 (R u57 Z2954 57) 58),Z7184,(R u58 (R u57 Z2954 57) 58),(R u58 (R u57 Z2954 57) 58)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4560 u106 106),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1397,(R (R Z5656 u48 48) u103 103),Z1397,Z1397⟩,⟨(R u78 Z2383 78),Z6484,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3390,(R (R Z7442 u80 80) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z811,Z4688,Z811,Z811⟩,⟨Z1734,(R Z5767 u106 106),Z1734,Z1734⟩,⟨Z2673,(R Z6733 u80 80),Z2673,Z2673⟩,⟨Z3645,Z7605,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4162 u48 48),Z7812,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,(R (R Z5258 u103 103) u106 106),Z1093,Z1093⟩,⟨Z1975,Z6006,Z1975,Z1975⟩,⟨(R u53 Z2819 53),Z7005,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4352,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1216 96),Z5405,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2233,(R Z6298 u80 80),Z2233,Z2233⟩,⟨(R (R Z3099 u122 122) u128 128),Z7253,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z4581 u106 106),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1500,Z5685,Z1500,Z1500⟩,⟨(R u79 Z2437 79),(R (R (R Z6532 u64 64) u92 92) u128 128),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3469,(R (R (R Z7478 u64 64) u80 80) u128 128),Z3469,Z3469⟩⟩,⟨⟨Z892,Z4722,Z892,Z892⟩,⟨Z1788,(R Z5783 u106 106),Z1788,Z1788⟩,⟨Z2700,Z6798,Z2700,Z2700⟩,⟨Z3721,(R (R Z7659 u64 64) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4213 u106 106),(R (R Z7841 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1122,(R Z5296 u48 48),Z1122,Z1122⟩,⟨Z2042,Z6090,Z2042,Z2042⟩,⟨Z2882,(R (R Z7067 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R Z384 u80 80),Z4494,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1299,(R (R Z5457 u48 48) u103 103),Z1299,Z1299⟩,⟨Z2274,Z6354,Z2274,Z2274⟩,⟨Z3211,(R (R (R Z7306 u64 64) u80 80) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z688 78),Z4616,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u29 Z1564 29),(R (R Z5708 u103 103) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6600 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3505,(R Z7520 u92 92),Z3505,Z3505⟩⟩,⟨⟨Z938,Z5082,Z938,Z938⟩,⟨(R u4 Z1833 4),Z5816,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z6845,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3793,(R Z7699 u92 92),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R (R Z7747 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R Z5158 u48 48),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1905 117),(R Z5850 u48 48),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2753,Z6913,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z206 65),(R Z4275 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1158,Z5361,Z1158,Z1158⟩,⟨(R u121 Z2126 121),(R Z6174 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2941 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4540 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1378,(R Z5492 u48 48),Z1378,Z1378⟩,⟨Z2344,Z6430,Z2344,Z2344⟩,⟨Z3352,(R Z7409 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z4670 u48 48),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1659,(R Z5750 u103 103),Z1659,Z1659⟩,⟨Z2659,Z6694,Z2659,Z2659⟩,⟨Z3591,(R (R Z7577 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4126,Z7791,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 (R u29 Z1043 29) 53),(R Z5201 u48 48),(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨Z1957,Z5872,Z1957,Z1957⟩,⟨(R u117 Z2785 117),Z6967,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4309,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1180,Z5388,Z1180,Z1180⟩,⟨(R Z2214 u59 59),(R (R Z6232 u64 64) u128 128),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u121 Z3027 121),(R Z7199 u80 80),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4565 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1415 u32 32),(R Z5666 u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u78 Z2390 78),(R Z6494 u92 92),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3417,(R (R (R Z7452 u64 64) u80 80) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z843 65),Z4696,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,(R (R Z5771 u48 48) u106 106),Z1750,Z1750⟩,⟨Z2680,Z6744,Z2680,Z2680⟩,⟨Z3677,Z7619,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4172,Z7819,(R u4 Z146 4)⟩,⟨Z1100,(R Z5267 u103 103),Z1100,Z1100⟩,⟨Z1981,Z6022,Z1981,Z1981⟩,⟨(R u117 Z2833 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4366,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1223 96),Z5409,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2238,(R Z6314 u80 80),Z2238,Z2238⟩,⟨(R (R (R Z3104 u92 92) u122 122) u128 128),(R (R Z7264 u64 64) u128 128),(R (R (R Z3104 u92 92) u122 122) u128 128),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4586 u106 106),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1518,(R Z5692 u48 48),Z1518,Z1518⟩,⟨(R Z2448 u103 103),Z6546,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3473,(R (R (R Z7487 u64 64) u80 80) u128 128),Z3473,Z3473⟩⟩,⟨⟨Z905,Z4729,Z905,Z905⟩,⟨Z1805,(R Z5787 u106 106),Z1805,Z1805⟩,⟨Z2705,Z6808,Z2705,Z2705⟩,⟨Z3732,Z7671,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4224,Z7849,(R u68 Z164 68)⟩,⟨Z1126,Z5302,Z1126,Z1126⟩,⟨(R Z2056 u48 48),(R (R Z6100 u64 64) u128 128),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2895,(R Z7079 u80 80),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z398 1),Z4508,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u58 Z1308 58),(R Z5463 u103 103),(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨Z2285,Z6370,Z2285,Z2285⟩,⟨(R (R Z3235 u61 61) u64 64),Z7339,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4623 u48 48),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1584 96),(R (R Z5715 u103 103) u106 106),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u58 Z2577 58),(R (R Z6628 u64 64) u128 128),(R u58 Z2577 58),(R u58 Z2577 58)⟩,⟨Z3534,Z7533,Z3534,Z3534⟩⟩,⟨⟨Z950,Z5087,Z950,Z950⟩,⟨(R u4 Z1838 4),Z5823,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R u53 (R Z2736 u49 49) 53) u61 61),Z6860,(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R u53 (R Z2736 u49 49) 53) u61 61)⟩,⟨Z3803,(R Z7708 u92 92),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R (R Z7758 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),Z5170,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1924,Z5858,Z1924,Z1924⟩,⟨(R u53 Z2757 53),(R Z6934 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4286 u48 48),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1163,(R Z5370 u103 103),Z1163,Z1163⟩,⟨Z2149,Z6188,Z2149,Z2149⟩,⟨(R (R u121 Z2945 121) u122 122),Z7159,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4546 u103 103),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1387,Z5501,Z1387,Z1387⟩,⟨Z2348,Z6442,Z2348,Z2348⟩,⟨Z3359,(R Z7420 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4676,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u65 Z1694 65),(R Z5759 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2663,(R (R Z6708 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3613,(R (R (R Z7587 u64 64) u92 92) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4144,Z7797,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5215 u48 48),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,Z5966,Z1965,Z1965⟩,⟨(R u117 Z2789 117),Z6978,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z281,(R Z4329 u106 106),Z281,Z281⟩,⟨Z1189,Z5395,Z1189,Z1189⟩,⟨Z2219,Z6266,Z2219,Z2219⟩,⟨(R u121 Z3037 121),Z7221,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4569 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1419 u32 32),(R Z5670 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2412,(R Z6508 u92 92),Z2412,Z2412⟩,⟨Z3424,(R Z7463 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z859,Z4702,Z859,Z859⟩,⟨(R Z1763 u106 106),(R Z5775 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2690,(R (R Z6763 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3689,(R (R Z7629 u64 64) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4184,Z7827,(R u4 Z150 4)⟩,⟨Z1110,(R Z5274 u106 106),Z1110,Z1110⟩,⟨Z1990,(R Z6042 u80 80),Z1990,Z1990⟩,⟨(R u117 Z2845 117),Z7031,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4473 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1231,Z5415,Z1231,Z1231⟩,⟨Z2242,(R Z6330 u80 80),Z2242,Z2242⟩,⟨Z3158,Z7279,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z634 78),(R Z4596 u48 48),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5696,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2491,(R (R Z6566 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3489,(R (R Z7500 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z914,Z5070,Z914,Z914⟩,⟨(R Z1816 u103 103),Z5793,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2710,Z6825,Z2710,Z2710⟩,⟨Z3739,(R (R Z7681 u64 64) u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4236,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1134,Z5309,Z1134,Z1134⟩,⟨Z2072,(R Z6126 u92 92),Z2072,Z2072⟩,⟨Z2904,Z7091,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4516 u103 103) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1331,(R Z5469 u106 106),Z1331,Z1331⟩,⟨(R Z2291 u106 106),Z6386,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3260 u128 128),Z7358,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4632,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u96 Z1588 96),(R Z5722 u103 103),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2609,Z6642,Z2609,Z2609⟩,⟨Z3543,Z7553,Z3543,Z3543⟩⟩,⟨⟨Z958,(R Z5128 u106 106),Z958,Z958⟩,⟨(R u68 Z1854 68),Z5835,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3823,(R Z7720 u92 92),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32033 ok32033)
