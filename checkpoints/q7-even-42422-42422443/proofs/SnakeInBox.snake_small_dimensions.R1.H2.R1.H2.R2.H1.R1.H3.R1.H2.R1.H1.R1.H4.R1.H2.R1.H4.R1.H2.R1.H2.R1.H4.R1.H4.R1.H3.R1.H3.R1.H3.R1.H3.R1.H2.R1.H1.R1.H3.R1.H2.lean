import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s28370 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3440975) (lf 8191102047635353419796) (lf 286725)) (node (lf 12416524455) (lf 112159112200268) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114897932) (lf 112155286749230) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638241449) (lf 1022420479438716948) (lf 15638241449) (lf 15638241449))) (node (node (lf 1646745) (lf 3252619) (lf 8191210135125922136086) (lf 1646745)) (node (lf 1466419) (lf 1135026961925505114) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 8486430114392524308532) (lf 52232775720983) (lf 52232775720983)) (node (lf 15973843120) (lf 1022438072698765348) (lf 15973843120) (lf 15973843120))) (node (node (lf 14161240211) (lf 15436128358) (lf 8191147092427720228900) (lf 14161240211)) (node (lf 105016045559963) (lf 13825065014) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555767885) (lf 1026922976333430842) (lf 53332555767885) (lf 53332555767885)) (node (lf 135256306679992) (lf 124809334456400) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 4228079639) (lf 139646903238702) (lf 855787288662622268) (lf 4228079639)) (node (lf 918844288368394372) (lf 810742494416715820) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332555735073) (lf 8486484176279750525014) (lf 53332555735073) (lf 53332555735073)) (node (lf 3408159) (lf 693632413309550606) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597579) (lf 3490135) (lf 8191237155624174780436) (lf 1597579)) (node (lf 11611234443) (lf 1144026464598868044) (lf 11611234443) (lf 11611234443)) (node (lf 52232238784527) (lf 963883575726948398) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941731) (lf 1130494776001740822) (lf 1941731) (lf 1941731))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7010609509406131847194) (lf 7453250302387237781643)) (node (lf 93091568007182266614972436) (lf 1135033558861054054) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441649815) (lf 9298167918430513791028) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007267) (lf 846773493613166640) (lf 2007267) (lf 2007267))) (node (node (lf 83573018345606) (lf 837764092583575557) (lf 8117450188125295378468) (lf 83573018345606)) (node (lf 103916399665325) (lf 126456320278586) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690034767) (lf 1008918473160163404) (lf 53332690034767) (lf 53332690034767)) (node (lf 8389369917) (lf 7010438364923710062604) (lf 8389369917) (lf 8389369917))) (node (node (lf 15100813457) (lf 1035926879268028468) (lf 7305793463174249873470) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 8486313016404165951532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 827491) (lf 8486529217773582450784) (lf 827491) (lf 827491)) (node (lf 3522861) (lf 7010501416418004992014) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3375461) (lf 6125039690877872898070) (lf 188423)) (node (lf 97318390292621) (lf 119855693643860) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092016033906830) (lf 1135030259721961518) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315693613) (lf 1022418280818081818) (lf 7315693613) (lf 7315693613))) (node (node (lf 927820697673220230) (lf 12080021509) (lf 8191147090228696973344) (lf 927820697673220230)) (node (lf 9002857885867424645268) (lf 123156845821996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691792317210438467608) (lf 1008918473160097846) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8389566549) (lf 1022424880169648188) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805780631) (lf 1035922479140667399) (lf 7969849215037097885734) (lf 10805780631)) (node (lf 8523341879) (lf 125358150811726) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 1135020364117213262) (lf 6376054863) (lf 6376054863)) (node (lf 8523849825) (lf 792710505600253964) (lf 8523849825) (lf 8523849825))) (node (node (lf 99517413499043) (lf 119855693643830) (lf 8191327255104513048646) (lf 99517413499043)) (node (lf 14564270279) (lf 9297996777246626889772) (lf 14564270279) (lf 14564270279)) (node (lf 134705812644037) (lf 1022405085738827788) (lf 134705812644037) (lf 134705812644037)) (node (lf 3424567) (lf 855761999895183374) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598041) (lf 3309929) (lf 7231871356900223533078) (lf 598041)) (node (lf 91276186993368266130636814) (lf 981902375571374166) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430134419) (lf 7600896326860307644468) (lf 14430134419) (lf 14430134419)) (node (lf 7449927759) (lf 1022435873407041568) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 1089620) (lf 8191210140623480274976) (lf 11879456911)) (node (lf 1405154423445192728) (lf 16912449582) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 122610379350171) (lf 1135030259721961526) (lf 122610379350171) (lf 122610379350171)) (node (lf 7986798647) (lf 124807321092158) (lf 7986798647) (lf 7986798647))) (node (node (lf 119857170497674) (lf 5637521413) (lf 7231979461982978293816) (lf 119857170497674)) (node (lf 104466222547104) (lf 139652339056726) (lf 104466222547104) (lf 104466222547104)) (node (lf 1144037465621479630) (lf 9298194954321929224270) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3260681) (lf 7969660050658608447502) (lf 3260681) (lf 3260681))) (node (node (lf 1035920284480454790) (lf 927843786880041018) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893197963) (lf 9371927868729675431980) (lf 13893197963) (lf 13893197963)) (node (lf 8781695141208057757862) (lf 1130494775464869902) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3547567) (lf 8191029990041315360788) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 7010609506107596963860) (lf 548883)) (node (lf 15637749925) (lf 981896877879017548) (lf 15637749925) (lf 15637749925)) (node (lf 121509793800333) (lf 138546787041326) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007725) (lf 1130511268542185492) (lf 1007725) (lf 1007725))) (node (node (lf 1006739467) (lf 3375485) (lf 999881586957221910) (lf 1006739467)) (node (lf 12550840499) (lf 1035951068523839584) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 1026919677798547508) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958563) (lf 846767996055027750) (lf 958563) (lf 958563))) (node (node (lf 10182981044251920580612) (lf 16912539772) (lf 7010609514903689986084) (lf 10182981044251920580612)) (node (lf 9224227824150620029082) (lf 15033172022) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890977997) (lf 8412697184591615311930) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056315) (lf 1022438076188426328) (lf 2056315) (lf 2056315))) (node (node (lf 6375858203) (lf 837768490630152199) (lf 882808886426894396) (lf 6375858203)) (node (lf 1026932878649892996) (lf 94563637510188) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6510288929) (lf 9298167937122211463254) (lf 6510288929) (lf 6510288929)) (node (lf 3244321) (lf 6125039686479826386958) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 990873288056635412) (lf 7158066364012550996100)) (node (lf 1417261) (lf 981897977524863054) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 1135020364117164078) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958115) (lf 1130506870629826582) (lf 1958115) (lf 1958115))) (node (node (lf 81000834017446539126980612) (lf 3309953) (lf 8191210137324945391642) (lf 81000834017446539126980612)) (node (lf 101716973740181) (lf 1144052852273938437) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 9298194940028278063156) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023651) (lf 1022420481854636088) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 918828887084204039) (lf 7010555472807673069606) (lf 1253401)) (node (lf 16980091053) (lf 13690896460) (lf 16980091053) (lf 16980091053)) (node (lf 69825498701911) (lf 8412697194487219961932) (lf 69825498701911) (lf 69825498701911)) (node (lf 1139548161054572732) (lf 7010483400919983849484) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11208532131) (lf 1135006071204577332) (lf 972881979022901310) (lf 11208532131)) (node (lf 1646665) (lf 94563637575724) (lf 1646665) (lf 1646665)) (node (lf 1876195) (lf 9371981940512506298464) (lf 1876195) (lf 1876195)) (node (lf 3522863) (lf 6789149494732342476814) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1237127) (lf 3506533) (lf 7305631311597431685142) (lf 1237127)) (node (lf 130304007577765) (lf 125351037140997) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412361) (lf 1144039658134208558) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941733) (lf 1130493677161185312) (lf 1941733) (lf 1941733))) (node (node (lf 1140973581) (lf 1089590) (lf 8117396142730743578656) (lf 1140973581)) (node (lf 31339772698647) (lf 139649520484396) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384921) (lf 1035941170838618166) (lf 14564384921) (lf 14564384921)) (node (lf 7852433461) (lf 124807186874428) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393365) (lf 1135001673158066220) (lf 999890383050244134) (lf 12416393365)) (node (lf 12819341497) (lf 14362001492) (lf 12819341497) (lf 12819341497)) (node (lf 123710025195727) (lf 8486466157483194499150) (lf 123710025195727) (lf 123710025195727)) (node (lf 25770819680) (lf 8191210129628363997196) (lf 25770819680) (lf 25770819680))) (node (node (lf 8412490009117514285188) (lf 125353251864630) (lf 999920069864292432) (lf 8412490009117514285188)) (node (lf 15638143177) (lf 8043708252224643252268) (lf 15638143177) (lf 15638143177)) (node (lf 9003056068993060733092) (lf 1022418279878557708) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211577) (lf 7305793436785970806798) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1187975) (lf 3441003) (lf 828744800177422358) (lf 1187975)) (node (lf 91277957943849737030778894) (lf 1035945570965700694) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995625029) (lf 8264979113515059462196) (lf 51132995625029) (lf 51132995625029)) (node (lf 7449731119) (lf 1022408385884373028) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 14362402902) (lf 891800692518862880) (lf 1204243)) (node (lf 12416622745) (lf 112162266251316) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675210) (lf 1144039658134208566) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023639) (lf 1130525565012131902) (lf 2023639) (lf 2023639))) (node (node (lf 981886983751221386) (lf 117656804573230) (lf 8191210153817619808312) (lf 981886983751221386)) (node (lf 13356277955) (lf 138553095848026) (lf 13356277955) (lf 13356277955)) (node (lf 53332690051153) (lf 1026940568519524436) (lf 53332690051153) (lf 53332690051153)) (node (lf 3195149) (lf 6051207674188580175886) (lf 3195149) (lf 3195149))) (node (node (lf 2751782949) (lf 1026922976333217797) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 9298185928430976794668) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282128667113555558440) (lf 1130506870092955662) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260741) (lf 6936696429023057936404) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 8191201126827155750932) (lf 1335429)) (node (lf 3154485291) (lf 1026932874152804428) (lf 3154485291) (lf 3154485291)) (node (lf 990904631520952460) (lf 1135009369000722478) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1007727) (lf 1022438071625023508) (lf 1007727) (lf 1007727))) (node (node (lf 10403029131) (lf 3473789) (lf 7010483408616565243930) (lf 10403029131)) (node (lf 12550824083) (lf 1035953267547095140) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038389123694614) (lf 9298122882434240004148) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974931) (lf 1130507971215212582) (lf 974931) (lf 974931))) (node (node (lf 810731505810817156) (lf 17046757502) (lf 8117414159328276348964) (lf 810731505810817156)) (node (lf 1548349) (lf 17046683702) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520908) (lf 9371954898024021098554) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007675) (lf 6051171644292049518604) (lf 1007675) (lf 1007675))) (node (node (lf 10551960966120767406094) (lf 927840488210939956) (lf 891816085681651772) (lf 10551960966120767406094)) (node (lf 98530627489893313900199942) (lf 810742494550982700) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025179297) (lf 8412724223781565628506) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178789) (lf 7305631307199385174030) (lf 3178789) (lf 3178789)))) (node (node (node (lf 303109) (lf 3359067) (lf 6125012669280108625942) (lf 303109)) (node (lf 33538393350157) (lf 1135020364117164037) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609439694991) (lf 981902372551442478) (lf 122609439694991) (lf 122609439694991)) (node (lf 1859787) (lf 1022424877619511318) (lf 1859787) (lf 1859787))) (node (node (lf 918813498284261508) (lf 138547525812229) (lf 6125057710773940551712) (lf 918813498284261508)) (node (lf 101716973625493) (lf 98967589650476) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 102260219002934) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056403) (lf 1022424879901212728) (lf 2056403) (lf 2056403))) (node (node (lf 5972893719) (lf 963864884028997637) (lf 8117396146029278461990) (lf 5972893719)) (node (lf 34638576148527) (lf 125358016593996) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523620447) (lf 8486511192379956658252) (lf 8523620447) (lf 8523620447)) (node (lf 8523604031) (lf 6936714439023520940044) (lf 8523604031) (lf 8523604031))) (node (node (lf 12013854883) (lf 112159112134710) (lf 8560289153779092930622) (lf 12013854883)) (node (lf 7047028807) (lf 1144008871808253996) (lf 7047028807) (lf 7047028807)) (node (lf 1876069) (lf 9372081021903331885156) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 7969786151448175050766) (lf 3309873) (lf 3309873)))) (node (node (node (lf 139269) (lf 3424615) (lf 8191075027137100775446) (lf 139269)) (node (lf 130303739076749) (lf 126452897726548) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632368042000) (lf 98961684086836) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16980484325) (lf 846764697520144416) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214731789) (lf 12483354682) (lf 7969840204539308245024) (lf 2214731789)) (node (lf 93696104730989123407855638) (lf 13690830894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 139646433132598) (lf 1794139) (lf 1794139)) (node (lf 16980549861) (lf 1130522266342981692) (lf 16980549861) (lf 16980549861))) (node (node (lf 14564139161) (lf 3624255493) (lf 7231979457584931782704) (lf 14564139161)) (node (lf 12819308705) (lf 15435874388) (lf 12819308705) (lf 12819308705)) (node (lf 140202833862863) (lf 8486484171881704013902) (lf 140202833862863) (lf 140202833862863)) (node (lf 3416479) (lf 8191246158425383026700) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 138546787041285) (lf 1368103) (lf 1368103)) (node (lf 6107537483) (lf 9371873825534146887724) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563847118798918) (lf 1022425976460066828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326265) (lf 999877188910710798) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1187973) (lf 3285391) (lf 7305757412386998288406) (lf 1187973)) (node (lf 1369121227842846736) (lf 1144031962157006934) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 51132995510293) (lf 918833285667848244) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114718439) (lf 1022420480512458788) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 15033171973) (lf 999887084515360800) (lf 10134659219)) (node (lf 34638710399027) (lf 119858847760436) (lf 34638710399027) (lf 34638710399027)) (node (lf 9224371956382669815962) (lf 918836584202731578) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577798361) (lf 1022438074846249028) (lf 16577798361) (lf 16577798361))) (node (node (lf 6375612443) (lf 125353251864622) (lf 8191237175415384080440) (lf 6375612443)) (node (lf 14161600707) (lf 138553498501216) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 1135030259721961556) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178773) (lf 7305586271203111387150) (lf 3178773) (lf 3178773))) (node (node (lf 3288670245) (lf 1035930177802911802) (lf 3288670245) (lf 3288670245)) (node (lf 51132727140421) (lf 98959670804526) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638257893) (lf 1022438071222370318) (lf 15638257893) (lf 15638257893)) (node (lf 3211591) (lf 8117288049742616723476) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 7969849205141493235732) (lf 1335431)) (node (lf 3154468875) (lf 1135019265209892940) (lf 3154468875) (lf 3154468875)) (node (lf 1062970472097415308) (lf 981896874993221678) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 811051) (lf 1130491477466808342) (lf 811051) (lf 811051))) (node (node (lf 11476787339) (lf 3383707) (lf 8191075029336124031002) (lf 11476787339)) (node (lf 33538930286613) (lf 1135032459483644004) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881991) (lf 9298140896832749518900) (lf 122610110881991) (lf 122610110881991)) (node (lf 679987) (lf 124805710479398) (lf 679987) (lf 679987))) (node (node (lf 3691192343) (lf 810742499986800684) (lf 8191210142822503530532) (lf 3691192343)) (node (lf 68723570810925) (lf 117660227125306) (lf 68723570810925) (lf 68723570810925)) (node (lf 138553297944780) (lf 927853679062138956) (lf 138553297944780) (lf 138553297944780)) (node (lf 2056379) (lf 7010429357724455305228) (lf 2056379) (lf 2056379))) (node (node (lf 1318945) (lf 1008905281503756340) (lf 1044938474622943292) (lf 1318945)) (node (lf 127008023060679) (lf 810742496564248620) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013431976714764448) (lf 9298185953719744233562) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162407) (lf 8191075022739054264334) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1351813) (lf 3490139) (lf 7305604289999667413014) (lf 1351813)) (node (lf 90673421184014633310388236) (lf 1144027564110495822) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1071978770998051014) (lf 1026940568519524398) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224444023323630321834) (lf 990874388038123542) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5301723147) (lf 11543830572) (lf 7010510433512864399392) (lf 5301723147)) (node (lf 9002857885867424759972) (lf 113261241024556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 1135009369000722486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 1130524465097834552) (lf 1728691) (lf 1728691))) (node (node (lf 3825475609) (lf 1008900880973791239) (lf 846767994779959334) (lf 3825475609)) (node (lf 69823216705583) (lf 13825114190) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451407) (lf 9371972922318135263308) (lf 69825364451407) (lf 69825364451407)) (node (lf 1148555360443678942) (lf 6936723446222775697420) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 55528894308389) (lf 5637586949) (lf 990899676335702084) (lf 55528894308389)) (node (lf 5973352521) (lf 7896044227642150830124) (lf 5973352521) (lf 5973352521)) (node (lf 107598382910851810972958756) (lf 1022395190134030348) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3473717) (lf 846754800640425998) (lf 3473717) (lf 3473717)))) (node (node (node (lf 204817) (lf 3178857) (lf 7010501420816051503126) (lf 204817)) (node (lf 8707709976289488486540) (lf 139646433132549) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933443) (lf 1035926877187260468) (lf 5704933443) (lf 5704933443)) (node (lf 16980484269) (lf 1130507970812559392) (lf 16980484269) (lf 16980484269))) (node (node (lf 5436088337) (lf 13825064965) (lf 7305766425083811184672) (lf 5436088337)) (node (lf 31339772813353) (lf 14630469678) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357895706) (lf 1026940568519524406) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523800679) (lf 999902478013808700) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404369013426299748362) (lf 102263507337262) (lf 8191246178216592326704) (lf 10404369013426299748362)) (node (lf 12685025441) (lf 123159664394326) (lf 12685025441) (lf 12685025441)) (node (lf 140202699579599) (lf 9298167932724164952142) (lf 140202699579599) (lf 140202699579599)) (node (lf 3383707) (lf 5682263785514463297550) (lf 3383707) (lf 3383707))) (node (node (lf 88858040197222780681601030) (lf 139647037456438) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698520779) (lf 1135001672419541036) (lf 14698520779) (lf 14698520779)) (node (lf 131407277777095) (lf 1022439170599796748) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473723) (lf 5903633724897170210836) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253521) (lf 3424627) (lf 8191201127926667378710) (lf 1253521)) (node (lf 1450157) (lf 1026940570868416602) (lf 1450157) (lf 1450157)) (node (lf 102762974726248130400518164) (lf 9298077846437966217268) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 15906709681) (lf 1130511269615927332) (lf 15906709681) (lf 15906709681))) (node (node (lf 10403111059) (lf 15301640197) (lf 6936723459416915230756) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 138550545711156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057755) (lf 927843783457488954) (lf 68725987057755) (lf 68725987057755)) (node (lf 16443580601) (lf 1022435875957178438) (lf 16443580601) (lf 16443580601))) (node (node (lf 4228128783) (lf 138546786975749) (lf 999900278654894136) (lf 4228128783)) (node (lf 97926090784102505085681668) (lf 139653278580836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332555800657) (lf 1135033558256894036) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326229) (lf 5903651735997144842254) (lf 3326229) (lf 3326229))) (node (node (lf 7046832169) (lf 1144016568860000314) (lf 7046832169) (lf 7046832169)) (node (lf 51132458639373) (lf 1008905279020367918) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638257865) (lf 1022407285298987028) (lf 15638257865) (lf 15638257865)) (node (lf 3375437) (lf 8191093040436098662420) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 8191147083631627206676) (lf 155655)) (node (lf 15637749927) (lf 112159246417996) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849541) (lf 113254932594734) (lf 121509793849541) (lf 121509793849541)) (node (lf 1908937) (lf 1130506870495608852) (lf 1908937) (lf 1908937))) (node (node (lf 1646761) (lf 3449251) (lf 8117450180428713984022) (lf 1646761)) (node (lf 3691421747) (lf 1144034161180262490) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 9298086853637220974644) (lf 48934106488855) (lf 48934106488855)) (node (lf 15973810352) (lf 1130525563267301412) (lf 15973810352) (lf 15973810352))) (node (node (lf 7748434236364146507923) (lf 15436144742) (lf 6936804524210208047140) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 688182) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057749) (lf 1135009369000935482) (lf 68725987057749) (lf 68725987057749)) (node (lf 135256306548920) (lf 124809468690512) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 6375563287) (lf 98964972421172) (lf 7969849227131725791292) (lf 6375563287)) (node (lf 8412634141899923931268) (lf 94561624244268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510321697) (lf 9298140915524447191126) (lf 6510321697) (lf 6510321697)) (node (lf 3490079) (lf 8117261024846317568014) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335443) (lf 3539287) (lf 8560172037099036901396) (lf 1335443)) (node (lf 12550758563) (lf 113258758045774) (lf 12550758563) (lf 12550758563)) (node (lf 43435743043599) (lf 981897974504865838) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056429) (lf 1022418280549646358) (lf 2056429) (lf 2056429))) (node (node (lf 1155085) (lf 3539327) (lf 846761397710192666) (lf 1155085)) (node (lf 93091568025196665124454420) (lf 1135033558995271782) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415255) (lf 9371954894725486215220) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007251) (lf 1022424879364341808) (lf 2007251) (lf 2007251))) (node (node (lf 963853893275631750) (lf 837764097616855084) (lf 8191246171619522560036) (lf 963853893275631750)) (node (lf 139100906021037) (lf 138550948364346) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701915) (lf 1135019264605585484) (lf 69825498701915) (lf 69825498701915)) (node (lf 114852565098911132447113276) (lf 8117243009348296425484) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 123156108083344) (lf 1035926879402246196) (lf 7969876249829001691198) (lf 123156108083344)) (node (lf 8486466154191170060422) (lf 9371756731943835041836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843875) (lf 9298185957018279116896) (lf 843875) (lf 843875)) (node (lf 3408175) (lf 7231862345302922264590) (lf 3408175) (lf 3408175)))) (node (node (node (lf 319495) (lf 3391845) (lf 6789122477532624715798) (lf 319495)) (node (lf 95119232770189) (lf 119855827861588) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 1144037459110920238) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389501005) (lf 846761398985261082) (lf 8389501005) (lf 8389501005))) (node (node (lf 113259362508934) (lf 12080685108) (lf 7010591498306157215776) (lf 113259362508934)) (node (lf 31339772796951) (lf 125355869110316) (lf 31339772796951) (lf 31339772796951)) (node (lf 12691792317210304249880) (lf 1135019264605519926) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 8389566517) (lf 891816086956720188) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393367) (lf 1035922481355735084) (lf 8117423167627042734118) (lf 12416393367)) (node (lf 8523341871) (lf 126457662455886) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 8043744299713359953998) (lf 8523604055) (lf 8523604055)) (node (lf 211114689265760) (lf 8117360102938608271372) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 125906229436579) (lf 119855827861558) (lf 8191345269503022563398) (lf 125906229436579)) (node (lf 15638012103) (lf 9371783753541599313964) (lf 15638012103) (lf 15638012103)) (node (lf 128108474179749) (lf 1022407284762116108) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473719) (lf 7969849201842958352398) (lf 3473719) (lf 3473719)))) (node (node (node (lf 598057) (lf 3342697) (lf 747680006884605974) (lf 598057)) (node (lf 91277957943850287122169894) (lf 1026938369496236037) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569923) (lf 837768492375031860) (lf 14698569923) (lf 14698569923)) (node (lf 7449927727) (lf 1022438072430329888) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715085) (lf 1106004) (lf 8560145022098342395936) (lf 10805715085)) (node (lf 1405154423310975000) (lf 17046683694) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610245066955) (lf 1144037459110920246) (lf 122610245066955) (lf 122610245066955)) (node (lf 7986667575) (lf 138001460625470) (lf 7986667575) (lf 7986667575))) (node (node (lf 119859250946194) (lf 8926167086) (lf 855785089639366712) (lf 119859250946194)) (node (lf 104465954111648) (lf 123159932829786) (lf 104465954111648) (lf 104465954111648)) (node (lf 1144037465621446862) (lf 9372081009808703979598) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3293449) (lf 8191020979543525720078) (lf 3293449) (lf 3293449))) (node (node (lf 126455112851590) (lf 102263507550266) (lf 126455112851590) (lf 126455112851590)) (node (lf 14698504387) (lf 8486511174787770613804) (lf 14698504387) (lf 14698504387)) (node (lf 9076843046387410583718) (lf 1022413881966198798) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178821) (lf 5903651739295679725588) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 7231970434992514236436) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 981896878013235276) (lf 12416589993) (lf 12416589993)) (node (lf 130305886822541) (lf 139646432886830) (lf 130305886822541) (lf 130305886822541)) (node (lf 893003) (lf 1130512368053829652) (lf 893003) (lf 893003))) (node (node (lf 1812045835) (lf 3391869) (lf 8191327228716233981974) (lf 1812045835)) (node (lf 12148170915) (lf 1035951068658057312) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 1035926877187506228) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958547) (lf 1022420480646676518) (lf 958547) (lf 958547))) (node (node (lf 10182981059645284720644) (lf 17046683653) (lf 7231970443788607258660) (lf 10182981059645284720644)) (node (lf 9224227824150619963546) (lf 15301640246) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218715) (lf 9298140900131284402234) (lf 139103322218715) (lf 139103322218715)) (node (lf 1024123) (lf 1022439175700070488) (lf 1024123) (lf 1024123))) (node (node (lf 4228046863) (lf 837768495797583924) (lf 7969876248729490063420) (lf 4228046863)) (node (lf 1630279) (lf 963864884029014060) (lf 1630279) (lf 1630279)) (node (lf 6510223393) (lf 9371954913417183887446) (lf 6510223393) (lf 6510223393)) (node (lf 3277089) (lf 6789122473134578204686) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3277145) (lf 999880487445594132) (lf 1089541)) (node (lf 26941055131685) (lf 1008919575289135182) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929432590) (lf 119852807913518) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056431) (lf 855766399216762902) (lf 2056431) (lf 2056431))) (node (node (lf 9887797121270329483268) (lf 3342721) (lf 8117450182627737239578) (lf 9887797121270329483268)) (node (lf 103915996995749) (lf 1144052852743716988) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804653068439) (lf 9371981916323250487348) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023635) (lf 1130506872911527992) (lf 2023635) (lf 2023635))) (node (node (lf 1677910037) (lf 927836086473162759) (lf 6936804525309719674918) (lf 1677910037)) (node (lf 139100905971885) (lf 117661435084876) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338135) (lf 8486484170782192386124) (lf 6510338135) (lf 6510338135)) (node (lf 1139548160517701820) (lf 8117288045344570212364) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11476967587) (lf 1144013270325116980) (lf 999903577189777470) (lf 11476967587)) (node (lf 4899528773) (lf 981879282806997036) (lf 4899528773) (lf 4899528773)) (node (lf 1892579) (lf 9372081019704308629600) (lf 1892579) (lf 1892579)) (node (lf 3211569) (lf 6936723447322287325198) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3539301) (lf 720658409120333846) (lf 1368199)) (node (lf 103915728511117) (lf 125353251864660) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553310987325458780586000) (lf 837768490630168628) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2072813) (lf 1022408385615937568) (lf 2072813) (lf 2072813))) (node (node (lf 2214731791) (lf 1105974) (lf 8191183119025716002848) (lf 2214731791)) (node (lf 30239992635415) (lf 12080021550) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272265) (lf 119852807913526) (lf 15101272265) (lf 15101272265)) (node (lf 2072821) (lf 138001326407740) (lf 2072821) (lf 2072821))) (node (node (lf 14563877013) (lf 1144008871808172037) (lf 8191345251910836518950) (lf 14563877013)) (node (lf 12819341489) (lf 14630469716) (lf 12819341489) (lf 12819341489)) (node (lf 140202833862875) (lf 9298122896727891165262) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162371) (lf 7305793435686459179020) (lf 3162371) (lf 3162371))) (node (node (lf 8412526037914533249156) (lf 125353386082358) (lf 8191345279398627213400) (lf 8412526037914533249156)) (node (lf 1044953874296258756) (lf 8265069181109560524844) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9003074083391570215076) (lf 846753702403866636) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227961) (lf 882783597659455502) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1253511) (lf 3457387) (lf 8117396137233185439766) (lf 1253511)) (node (lf 1450033) (lf 1135024762163740677) (lf 1450033) (lf 1450033)) (node (lf 51133264076869) (lf 9297996781644673400884) (lf 51133264076869) (lf 51133264076869)) (node (lf 1958119) (lf 1022413883442593828) (lf 1958119) (lf 1958119))) (node (node (lf 1543675923) (lf 14630469637) (lf 8117459193125526880288) (lf 1543675923)) (node (lf 1515689) (lf 113261777895476) (lf 1515689) (lf 1515689)) (node (lf 9224371956933029675162) (lf 1144040757645852726) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783975) (lf 1022425980218163268) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214813719) (lf 119855827861550) (lf 8560145035292481929272) (lf 2214813719)) (node (lf 13624713411) (lf 139652607492186) (lf 13624713411) (lf 13624713411)) (node (lf 6510338141) (lf 1035947767908483156) (lf 6510338141) (lf 6510338141)) (node (lf 3244301) (lf 6789077437138304417806) (lf 3244301) (lf 3244301))) (node (node (lf 3288670247) (lf 1026922978548154426) (lf 3288670247) (lf 3288670247)) (node (lf 51132458688581) (lf 9298194935630231552044) (lf 51132458688581) (lf 51132458688581)) (node (lf 13282128667113555558440) (lf 1022424877082640398) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3293509) (lf 7010483405318030360596) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 7231979442191768993812) (lf 1597573)) (node (lf 3959791659) (lf 1035940073407561804) (lf 3959791659) (lf 3959791659)) (node (lf 1062962225558880396) (lf 1144016568389681198) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 909387) (lf 1022439171136667668) (lf 909387) (lf 909387))) (node (node (lf 11476770955) (lf 3506557) (lf 7305631313796454940698) (lf 11476770955)) (node (lf 837768498751226002) (lf 1035953267681312868) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110882003) (lf 9371909858729212428340) (lf 122610110882003) (lf 122610110882003)) (node (lf 974899) (lf 1022424878693253158) (lf 974899) (lf 974899))) (node (node (lf 98966046916740) (lf 94566925844524) (lf 7231979450987862016036) (lf 98966046916740)) (node (lf 33539064504365) (lf 112162668904506) (lf 33539064504365) (lf 33539064504365)) (node (lf 123160135155916) (lf 9298185936127558189114) (lf 123160135155916) (lf 123160135155916)) (node (lf 2072827) (lf 6124958620587021942796) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613844508686) (lf 98964972666932) (lf 8117459208518689669180) (lf 10551960982613844508686)) (node (lf 98531217785703672605851654) (lf 6862999537914772619308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890961569) (lf 9298167939321234718810) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195173) (lf 720654011073822734) (lf 3195173) (lf 3195173)))) (node (node (node (lf 565253) (lf 3391835) (lf 6789095455934860443670) (lf 565253)) (node (lf 33538124849165) (lf 1135020364721520718) (lf 33538124849165) (lf 33538124849165)) (node (lf 131406606491847) (lf 1026938369496236078) (lf 131406606491847) (lf 131406606491847)) (node (lf 1859755) (lf 1022425977131155478) (lf 1859755) (lf 1859755))) (node (node (lf 918828891447050372) (lf 139647037456389) (lf 6936714450018637217824) (lf 918828891447050372)) (node (lf 134702591025301) (lf 11543167020) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 981886979388424246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056371) (lf 1130512370469748792) (lf 2056371) (lf 2056371))) (node (node (lf 2214797333) (lf 963864887183458348) (lf 8191183122324250886182) (lf 2214797333)) (node (lf 4228341815) (lf 126457528238156) (lf 4228341815) (lf 4228341815)) (node (lf 52232909938767) (lf 9298167931624653324364) (lf 52232909938767) (lf 52232909938767)) (node (lf 115457101795695841518534718) (lf 7010501415318493364236) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12013887651) (lf 112159246352438) (lf 891820483728162884) (lf 12013887651)) (node (lf 5436416069) (lf 7527109346167288709164) (lf 5436416069) (lf 5436416069)) (node (lf 57731139018789) (lf 9372081023002843512934) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326257) (lf 7969822180245194080270) (lf 3326257) (lf 3326257)))) (node (node (node (lf 204805) (lf 3457383) (lf 6125057705276382412822) (lf 204805)) (node (lf 6936768500368374268044) (lf 138546787287045) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 963869282075590708) (lf 1728595) (lf 1728595)) (node (lf 15906676941) (lf 1022420480244023328) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 13690830853) (lf 8117414157129253093408) (lf 3288473613)) (node (lf 93696104730989123407757334) (lf 13825065006) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52233044189211) (lf 981902372551442486) (lf 52233044189211) (lf 52233044189211)) (node (lf 16980549813) (lf 990895278759051324) (lf 16980549813) (lf 16980549813))) (node (node (lf 7969822190145161576596) (lf 8925921326) (lf 8191210149419573297200) (lf 7969822190145161576596)) (node (lf 12819243169) (lf 16912449620) (lf 12819243169) (lf 12819243169)) (node (lf 122610245099727) (lf 9298140911126400680014) (lf 122610245099727) (lf 122610245099727)) (node (lf 3482023) (lf 999876089399083020) (lf 3482023) (lf 3482023))) (node (node (lf 56628003282983) (lf 138547391594550) (lf 56628003282983) (lf 56628003282983)) (node (lf 6107553867) (lf 981879282807242796) (lf 6107553867) (lf 6107553867)) (node (lf 108203214782563847118798886) (lf 124803965648908) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359035) (lf 8191327224318187470862) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253509) (lf 3482023) (lf 846759198686937110) (lf 1253509)) (node (lf 1369121227708629008) (lf 1008926172358901850) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 102762974726248130400632900) (lf 7896125296833490157620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911055) (lf 1130506871569350692) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 15033475168) (lf 8117540257918819696672) (lf 10403094675)) (node (lf 33539064487979) (lf 123157382692916) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 8043699252721969889338) (lf 1810525) (lf 1810525)) (node (lf 16577798329) (lf 1022439174357893188) (lf 16577798329) (lf 16577798329))) (node (node (lf 2214780943) (lf 125353386082350) (lf 8191246182614638837816) (lf 2214780943)) (node (lf 8338874188302428700867) (lf 139653010145376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338129) (lf 1035953265466703956) (lf 6510338129) (lf 6510338129)) (node (lf 3195157) (lf 675618014800035854) (lf 3195157) (lf 3195157))) (node (node (lf 3825541157) (lf 1035930177937129530) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 837768490630152238) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257893) (lf 1130525561790906382) (lf 15638257893) (lf 15638257893)) (node (lf 3260743) (lf 8191075026037589147668) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 8191210134026410508308) (lf 1597575)) (node (lf 3959775267) (lf 1135019265344110668) (lf 3959775267) (lf 3959775267)) (node (lf 1695823) (lf 1008918473160097838) (lf 1695823) (lf 1695823)) (node (lf 614443) (lf 1022407285433204758) (lf 614443) (lf 614443))) (node (node (lf 13624270987) (lf 3408255) (lf 8191093043734633545754) (lf 13624270987)) (node (lf 31339638464533) (lf 1144039658134208517) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653084887) (lf 9371927873127721943092) (lf 135804653084887) (lf 135804653084887)) (node (lf 111830139851395718072385586) (lf 137999850012710) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838921751) (lf 94561624227845) (lf 8560145024297365651492) (lf 5838921751)) (node (lf 12685107381) (lf 119859250413626) (lf 12685107381) (lf 12685107381)) (node (lf 138553499295948) (lf 8265069198701746569292) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072701) (lf 666609716033650700) (lf 2072701) (lf 2072701))) (node (node (lf 6509830169) (lf 1008905281637974068) (lf 8117540273311982485564) (lf 6509830169)) (node (lf 127007486173379) (lf 7896017206044386557996) (lf 127007486173379) (lf 127007486173379)) (node (lf 123709958095008) (lf 9298194960918998990938) (lf 123709958095008) (lf 123709958095008)) (node (lf 3375405) (lf 6125057700878335901710) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1613957) (lf 3539291) (lf 693636811356061718) (lf 1613957)) (node (lf 90673421238057828838834188) (lf 117653516222469) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071970524325265550) (lf 1135026961187029038) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1941613) (lf 1022439171270885398) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 376837) (lf 8191102054232423186464) (lf 5301985295)) (node (lf 9002857885867424759956) (lf 11543412780) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 1144016568389681206) (lf 1777753) (lf 1777753)) (node (lf 9224480056518695862450) (lf 855787289937690684) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972959257) (lf 1008900883591462956) (lf 8560136018197622521894) (lf 5972959257)) (node (lf 8523341883) (lf 117661569302606) (lf 8523341883) (lf 8523341883)) (node (lf 6376087631) (lf 9298194953222417596492) (lf 6376087631) (lf 6376087631)) (node (lf 1148555360443678910) (lf 7010510422517748121612) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 55528894341157) (lf 117653515976709) (lf 999906875724660804) (lf 55528894341157)) (node (lf 7047094345) (lf 8043618180232095678508) (lf 7047094345) (lf 7047094345)) (node (lf 107598678058756990325784612) (lf 1022398488668962828) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3506485) (lf 7969840194643703595022) (lf 3506485) (lf 3506485)))) (node (node (node (lf 335889) (lf 3211625) (lf 6494001593950499291158) (lf 335889)) (node (lf 8707709974640019669132) (lf 139646903238740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 1135006070465806388) (lf 6107619411) (lf 6107619411)) (node (lf 15906480301) (lf 1022424878290599968) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436219409) (lf 13825515598) (lf 855771895499833376) (lf 5436219409)) (node (lf 31339772813337) (lf 15033172014) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584816600607743361050) (lf 1135026961187029046) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523800663) (lf 1130525564877914172) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073868947) (lf 102263641554990) (lf 990888681219424304) (lf 120409073868947)) (node (lf 12416589985) (lf 125358687682646) (lf 12416589985) (lf 12416589985)) (node (lf 9371954918371161194702) (lf 9371954909019137376334) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3178761) (lf 5903624714399380570126) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120682653817520134) (lf 918836583665713157) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980235) (lf 8265105209906579554348) (lf 13758980235) (lf 13758980235)) (node (lf 128108608413863) (lf 1022405085873045518) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506491) (lf 6124994653782087483412) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384593) (lf 3473779) (lf 855766397941694486) (lf 1384593)) (node (lf 11879686289) (lf 1035947770123173978) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 9371864822732938641460) (lf 1761367) (lf 1761367)) (node (lf 15973843176) (lf 124805576261668) (lf 15973843176) (lf 15973843176))) (node (node (lf 12013723795) (lf 15301910628) (lf 7010510435711887654948) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 139650057355316) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294605) (lf 8412643141396086767674) (lf 51133398294605) (lf 51133398294605)) (node (lf 16443449529) (lf 1022439174492110918) (lf 16443449529) (lf 16443449529))) (node (node (lf 6375612431) (lf 138547391594542) (lf 8191345261806441168952) (lf 6375612431)) (node (lf 97926681079912863791333380) (lf 138553901154406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321753) (lf 1144040757645852756) (lf 6510321753) (lf 6510321753)) (node (lf 3162391) (lf 6789095451536813932558) (lf 3162391) (lf 3162391))) (node (node (lf 7046897705) (lf 1144016568994218042) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114947140) (lf 1035926877187244078) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257833) (lf 1022408384810631188) (lf 15638257833) (lf 15638257833)) (node (lf 3457357) (lf 6789149498030877360148) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155659) (lf 3490127) (lf 7010591491709087449108) (lf 155659)) (node (lf 11879653541) (lf 963882479369502796) (lf 11879653541) (lf 11879653541)) (node (lf 112713566560397) (lf 119852807667758) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908905) (lf 1022421578950361108) (lf 1908905) (lf 1908905))) (node (node (lf 7379454317793767374980) (lf 3187075) (lf 8191246163922941165590) (lf 7379454317793767374980)) (node (lf 3959857203) (lf 1026943869269082208) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470535) (lf 9371873829932193398836) (lf 52232641470535) (lf 52232641470535)) (node (lf 15839592624) (lf 1022413883576811558) (lf 15839592624) (lf 15839592624))) (node (node (lf 1220629) (lf 16912449541) (lf 7010591500505180471332) (lf 1220629)) (node (lf 105015911211163) (lf 14362001462) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057741) (lf 8412679170193105797178) (lf 68725987057741) (lf 68725987057741)) (node (lf 135255501242552) (lf 138003608223824) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 4228079631) (lf 98965106638900) (lf 8191210156016643063868) (lf 4228079631)) (node (lf 1026930679425286276) (lf 837764092583591980) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6510288977) (lf 9371927891819419615318) (lf 6510288977) (lf 6510288977)) (node (lf 3522847) (lf 8191048001141289992206) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3178841) (lf 8191246162823429537812) (lf 1597587)) (node (lf 12550758539) (lf 963883579015348302) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 1008919572671741998) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941707) (lf 1130504671606538262) (lf 1941707) (lf 1941707))) (node (node (lf 9887652990688889487364) (lf 3244417) (lf 8191201130125690634266) (lf 9887652990688889487364)) (node (lf 93091568025198314593222676) (lf 1144040758115811430) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609976631447) (lf 9298185932829023305780) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007219) (lf 124806381568048) (lf 2007219) (lf 2007219))) (node (node (lf 117657945956486) (lf 837764097751072812) (lf 990882084149657636) (lf 117657945956486)) (node (lf 12685058221) (lf 139650460008506) (lf 12685058221) (lf 12685058221)) (node (lf 6510338139) (lf 1144026463994544204) (lf 6510338139) (lf 6510338139)) (node (lf 1139548161054703836) (lf 8117261023746805940236) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2617548835) (lf 1135006070465789957) (lf 8191237178713918963774) (lf 2617548835)) (node (lf 8486466157489772093574) (lf 837764092583657516) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811075) (lf 9371972933313251541088) (lf 811075) (lf 811075)) (node (lf 3440943) (lf 7305649321597894688782) (lf 3440943) (lf 3440943)))) (node (node (node (lf 581639) (lf 3424613) (lf 6936696430122569564182) (lf 581639)) (node (lf 103915728511141) (lf 123151745449989) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412365) (lf 1035953265466703918) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389500973) (lf 1022421579353014298) (lf 8389500973) (lf 8389500973))) (node (node (lf 113259295359110) (lf 12080021511) (lf 828750297735561248) (lf 113259295359110)) (node (lf 34638441930791) (lf 126455380754476) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272279) (lf 963883575726948406) (lf 15101272279) (lf 15101272279)) (node (lf 7852564565) (lf 1130512370738184252) (lf 7852564565) (lf 7852564565))) (node (node (lf 14563877015) (lf 1135001672419213317) (lf 8191210143922015158310) (lf 14563877015)) (node (lf 17114325179) (lf 138552290541646) (lf 17114325179) (lf 17114325179)) (node (lf 8523604047) (lf 8265105228598277226574) (lf 8523604047) (lf 8523604047)) (node (lf 25770836092) (lf 8191147079233580695564) (lf 25770836092) (lf 25770836092))) (node (node (lf 125906229502117) (lf 123154362794038) (lf 990910671452045392) (lf 125906229502117)) (node (lf 14564270277) (lf 927836086876094508) (lf 14564270277) (lf 14564270277)) (node (lf 9003074085041039229124) (lf 1022408384273760268) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522871) (lf 8117423154432903200782) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605869320014184452) (lf 3359083) (lf 8117315072439892623382) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169870) (lf 1026938371710943318) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569875) (lf 7896044232040197341236) (lf 14698569875) (lf 14698569875)) (node (lf 8523735119) (lf 1022439171941974048) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456909) (lf 14362001413) (lf 8117450185926272122912) (lf 11879456909)) (node (lf 12416622761) (lf 12080037940) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 1035953265466703926) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089207) (lf 1022435875420307518) (lf 2089207) (lf 2089207))) (node (node (lf 119859250946186) (lf 9060384814) (lf 7969849224932702535736) (lf 119859250946186)) (node (lf 103366442483872) (lf 125358956118106) (lf 103366442483872) (lf 103366442483872)) (node (lf 1144036915530088654) (lf 1135024762163740756) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3326217) (lf 5682272792713718054926) (lf 3326217) (lf 3326217))) (node (node (lf 126455045701766) (lf 963872583899070522) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698504331) (lf 9298167914032467279916) (lf 14698504331) (lf 14698504331)) (node (lf 9076870067985174806694) (lf 1130504671069667342) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195205) (lf 8191048004439824875540) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 7969840197942238478356) (lf 1138821)) (node (lf 15637815465) (lf 1008918475643289676) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629901) (lf 102260219002926) (lf 130306960629901) (lf 130306960629901)) (node (lf 892971) (lf 137998642053140) (lf 892971) (lf 892971))) (node (node (lf 1812062219) (lf 3416479) (lf 8191345243114743496726) (lf 1812062219)) (node (lf 12148170899) (lf 1135030260460388448) (lf 12148170899) (lf 12148170899)) (node (lf 103367511405016791359471638) (lf 1135006070466052148) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958515) (lf 1130506871703568422) (lf 958515) (lf 958515))) (node (node (lf 810731505810817156) (lf 17046741118) (lf 7305757420083579682852) (lf 810731505810817156)) (node (lf 9224218816401005428890) (lf 15435874358) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139103053766861) (lf 8412724206189379584058) (lf 139103053766861) (lf 139103053766861)) (node (lf 1040507) (lf 1022439175968505948) (lf 1040507) (lf 1040507))) (node (node (lf 6375530511) (lf 918833285130780677) (lf 8117450201319434911804) (lf 6375530511)) (node (lf 56630151028807) (lf 981879282806931500) (lf 56630151028807) (lf 56630151028807)) (node (lf 123710025212121) (lf 9371972927815693402198) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293473) (lf 6936696425724523053070) (lf 3293473) (lf 3293473)))) (node (node (node (lf 106501) (lf 3293529) (lf 8191345242015231868948) (lf 106501)) (node (lf 33538393350181) (lf 1026933971449659397) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644899552838074382) (lf 123151745450030) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958091) (lf 1022421579084578838) (lf 1958091) (lf 1958091))) (node (node (lf 112711552868493) (lf 1105925) (lf 990876586591518746) (lf 112711552868493)) (node (lf 99517816152213) (lf 1144052852877934716) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 9372080995515052818484) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023603) (lf 1022421581366280248) (lf 2023603) (lf 2023603))) (node (node (lf 2214797335) (lf 94566926155820) (lf 7010591501604692099110) (lf 2214797335)) (node (lf 1135011022429913260) (lf 119860458373196) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825498701903) (lf 9298140910026889052236) (lf 69825498701903) (lf 69825498701903)) (node (lf 9335178535360133824700) (lf 8191075021639542636556) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12013838499) (lf 102263507337270) (lf 8191327250706466537534) (lf 12013838499)) (node (lf 5436416071) (lf 1008900880973873196) (lf 5436416071) (lf 5436416071)) (node (lf 1859779) (lf 9298194966416557129828) (lf 1859779) (lf 1859779)) (node (lf 3244337) (lf 7010510423617259749390) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3359079) (lf 7969714098252183502870) (lf 1630343)) (node (lf 130304007577741) (lf 125353386082388) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396576851988690042896) (lf 918833285130797108) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1941709) (lf 1022418281220735008) (lf 1941709) (lf 1941709))) (node (node (lf 3288473615) (lf 12482723845) (lf 7010609512704666730528) (lf 3288473615)) (node (lf 34638307581975) (lf 442414) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272217) (lf 125351037141046) (lf 15101272217) (lf 15101272217)) (node (lf 2007269) (lf 972880880249536572) (lf 2007269) (lf 2007269))) (node (node (lf 12416458905) (lf 1144008872278605868) (lf 8191183127821809025072) (lf 12416458905)) (node (lf 12819341473) (lf 15033172052) (lf 12819341473) (lf 12819341473)) (node (lf 123710025162959) (lf 9371909873022863589454) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195139) (lf 8191237151226128269324) (lf 3195139) (lf 3195139))) (node (node (lf 8412526040113556504708) (lf 126452763508790) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 8486430109994477797420) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1022424876948422668) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 8117450176030667472910) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384583) (lf 3506539) (lf 8191183113528157863958) (lf 1384583)) (node (lf 26941189365777) (lf 1135024762902249558) (lf 26941189365777) (lf 26941189365777)) (node (lf 51133264076821) (lf 9371783757939645825076) (lf 51133264076821) (lf 51133264076821)) (node (lf 2089199) (lf 1022418281489170468) (lf 2089199) (lf 2089199))) (node (node (lf 1812111379) (lf 14630821978) (lf 972865486348484640) (lf 1812111379)) (node (lf 1515673) (lf 12080283700) (lf 1515673) (lf 1515673)) (node (lf 9224371956933029609626) (lf 1144052852273938486) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114783959) (lf 124807723745348) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214813711) (lf 123154228576302) (lf 7305793459875714990136) (lf 2214813711)) (node (lf 14161584323) (lf 125359358771296) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 1135026961187029076) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260685) (lf 6936651389728249266190) (lf 3260685) (lf 3260685))) (node (node (lf 3825541159) (lf 1026922976333217799) (lf 3825541159) (lf 3825541159)) (node (lf 42336231399437) (lf 9371981911925203976236) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621353597059530792) (lf 1022425976594284558) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3342661) (lf 720657309608706068) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 7305766418486741418004) (lf 1138823)) (node (lf 3154468899) (lf 1035940073541779532) (lf 3154468899) (lf 3154468899)) (node (lf 1062970472097464460) (lf 927853678659469358) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 909355) (lf 1022401787874983958) (lf 909355) (lf 909355))) (node (node (lf 13624254603) (lf 3539325) (lf 720660608143589402) (lf 13624254603)) (node (lf 1482805) (lf 1135032458745249797) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 8265123228703135580212) (lf 119311441748167) (lf 119311441748167)) (node (lf 811091) (lf 1022425978204897318) (lf 811091) (lf 811091))) (node (node (lf 98966248267908) (lf 94567060062252) (lf 7305766427282834440228) (lf 98966248267908)) (node (lf 68723570860085) (lf 113262180548666) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553499295962) (lf 9371972912422530613306) (lf 138553499295962) (lf 138553499295962)) (node (lf 2089211) (lf 5903624713299868942348) (lf 2089211) (lf 2089211))) (node (node (lf 10551960982613844475918) (lf 963869285229969460) (lf 972880879511273532) (lf 10551960982613844475918)) (node (lf 98531217821732469624815622) (lf 7527082324569524437036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709958095064) (lf 9371954915616207143002) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260709) (lf 7969714093854136991758) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1155205) (lf 3440987) (lf 6936669408524805292054) (lf 1155205)) (node (lf 90671650296583557193433100) (lf 1135020364855738446) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122609439662223) (lf 1135024762163740718) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056395) (lf 137998776270870) (lf 2056395) (lf 2056395))) (node (node (lf 918828891648401540) (lf 11543085061) (lf 7010501426313609642016) (lf 918828891648401540)) (node (lf 103915996881045) (lf 102266124582956) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076770979996205891734) (lf 1008908577555300406) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859795) (lf 138001057972280) (lf 1859795) (lf 1859795))) (node (node (lf 3825410069) (lf 981879285692973100) (lf 7010609516003201613862) (lf 3825410069)) (node (lf 69823216705591) (lf 138552156323916) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 8486529206778466173004) (lf 69825364451415) (lf 69825364451415)) (node (lf 140204310257855) (lf 7231862344203410636812) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8338730055520019054755) (lf 113258623778870) (lf 8117459212916736180292) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 7600896322462261133356) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076773038304280644) (lf 138001326563388) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375413) (lf 8191183109130111352846) (lf 3375413) (lf 3375413)))) (node (node (node (lf 335877) (lf 3506535) (lf 6493992586751244533782) (lf 335877)) (node (lf 8707709976289488486564) (lf 138546787287047) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 981883680853508148) (lf 5839167571) (lf 5839167571)) (node (lf 15906676909) (lf 1130506871300915232) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 13691297868) (lf 8191201133424225517600) (lf 5435957261)) (node (lf 93696104730988573316399126) (lf 688174) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961290) (lf 1035945568885194806) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16443547829) (lf 1022438074309378108) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 9060139054) (lf 882802289357127728) (lf 1269787)) (node (lf 12685090993) (lf 17046683732) (lf 12685090993) (lf 12685090993)) (node (lf 140202699612375) (lf 9371927887421373104206) (lf 140202699612375) (lf 140202699612375)) (node (lf 3514795) (lf 8191345237617185357836) (lf 3514795) (lf 3514795))) (node (node (lf 56628540153895) (lf 138547525812278) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893214411) (lf 1008900880974118956) (lf 13893214411) (lf 13893214411)) (node (lf 108202919607636519910162470) (lf 1022435872064864268) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3391803) (lf 8191345238716696985614) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384581) (lf 3359091) (lf 7969840199041750106134) (lf 1384581)) (node (lf 11879686313) (lf 1026940568519524357) (lf 11879686313) (lf 11879686313)) (node (lf 102762974708232082422267924) (lf 8265060178308352278580) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114718415) (lf 1022421580024102948) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 15033171975) (lf 8191327234213792120864) (lf 12013707411)) (node (lf 33539064487963) (lf 125356405981236) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555817045) (lf 8265060181606887161914) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577667257) (lf 1044959921273897028) (lf 16577667257) (lf 16577667257))) (node (node (lf 4228128791) (lf 126452763508782) (lf 972878680488017976) (lf 4228128791)) (node (lf 1613893) (lf 126459138850916) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 1135032458745249876) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277077) (lf 8117243010447808053262) (lf 3277077) (lf 3277077))) (node (node (lf 7046766629) (lf 1135009369605242938) (lf 7046766629) (lf 7046766629)) (node (lf 59929625501773) (lf 927840484519739438) (lf 59929625501773) (lf 59929625501773)) (node (lf 1908967) (lf 1022405086275698708) (lf 1908967) (lf 1908967)) (node (lf 3293511) (lf 6936714443421567451156) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 8560145015501272629268) (lf 1204363)) (node (lf 11611234467) (lf 1144026463994478597) (lf 11611234467) (lf 11611234467)) (node (lf 52232238784583) (lf 1026932871938015278) (lf 52232238784583) (lf 52232238784583)) (node (lf 109412288176133264657432618) (lf 1130493676490096662) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476885643) (lf 3441023) (lf 8191147086930162090010) (lf 11476885643)) (node (lf 33538661720085) (lf 1144039658604183652) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881943) (lf 8412724202890844700724) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023669) (lf 1022435873809694758) (lf 2023669) (lf 2023669))) (node (node (lf 84023517546404981246148614) (lf 94566925910060) (lf 882795692287361060) (lf 84023517546404981246148614)) (node (lf 12685107373) (lf 123157785346106) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 8486430127586663841868) (lf 1826911) (lf 1826911)) (node (lf 8389566557) (lf 8191020978444014092300) (lf 8389566557) (lf 8389566557))) (node (node (lf 1297089471455625232) (lf 1026919680013271092) (lf 8191327249606954909756) (lf 1297089471455625232)) (node (lf 127008023109831) (lf 8043591158634331406380) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709958062240) (lf 9371981937213971415130) (lf 123709958062240) (lf 123709958062240)) (node (lf 3440941) (lf 6789140487533087719438) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1105927) (lf 3318163) (lf 8117261029244364079126) (lf 1105927)) (node (lf 90673421238059478307602444) (lf 117656804573268) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1071978770998050958) (lf 1144034160575987758) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389501029) (lf 1022407285701640218) (lf 8389501029) (lf 8389501029))) (node (node (lf 79174434898054) (lf 1089582) (lf 7010555469509138186272) (lf 79174434898054)) (node (lf 9002839869819446395028) (lf 117659287601196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348821) (lf 927853678659469366) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 1130507972691607612) (lf 2007157) (lf 2007157))) (node (node (lf 5973155865) (lf 1026915281966759980) (lf 7231979452087373643814) (lf 5973155865)) (node (lf 4228309039) (lf 119860592590926) (lf 4228309039) (lf 4228309039)) (node (lf 8523604059) (lf 9372081008709192351820) (lf 8523604059) (lf 8523604059)) (node (lf 1148555360443547838) (lf 7231871351402665394188) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88253503491431971867082756) (lf 117656670355510) (lf 8191345268403510935620) (lf 88253503491431971867082756)) (node (lf 7047159881) (lf 8264979109117012951084) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076771388835266596) (lf 1022399588180606988) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522869) (lf 8117414147233648443406) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598033) (lf 3228009) (lf 6936723451720333836310) (lf 598033)) (node (lf 8707709976289488437388) (lf 139647037456468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698602707) (lf 1144013269854765108) (lf 14698602707) (lf 14698602707)) (node (lf 1957999) (lf 124805307826208) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 13825531982) (lf 7969849211738563002400) (lf 9731956877)) (node (lf 11511025036863824265240) (lf 15301640238) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825607806998102042) (lf 1144034160575987766) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523800631) (lf 1044938474623098940) (lf 8523800631) (lf 8523800631))) (node (node (lf 120409073868939) (lf 112159112134702) (lf 999895880608383024) (lf 120409073868939)) (node (lf 104466222612656) (lf 126458199326806) (lf 104466222612656) (lf 104466222612656)) (node (lf 1008928926708973774) (lf 8486529207877977800782) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211529) (lf 6051198666989325418510) (lf 3211529) (lf 3211529))) (node (node (lf 92370185240710) (lf 918836587491065914) (lf 92370185240710) (lf 92370185240710)) (node (lf 13893198019) (lf 8265123224305089069100) (lf 13893198019) (lf 13893198019)) (node (lf 9076870068535266394310) (lf 1022407284896333838) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522875) (lf 6789077440436839301140) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646737) (lf 3506547) (lf 7969849206241004863510) (lf 1646737)) (node (lf 1450153) (lf 1135026961187028997) (lf 1450153) (lf 1450153)) (node (lf 48934106587159) (lf 8043708256622689763380) (lf 48934106587159) (lf 48934106587159)) (node (lf 130857723297968) (lf 137999715794980) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 14161207443) (lf 15301927012) (lf 8191102056431446442020) (lf 14161207443)) (node (lf 94905178124557991190806554) (lf 12482723894) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605909) (lf 9298086856935755857978) (lf 68725718605909) (lf 68725718605909)) (node (lf 15638143161) (lf 1130525565549002822) (lf 15638143161) (lf 15638143161))) (node (node (lf 6375858209) (lf 138547525812270) (lf 7231979464182001549372) (lf 6375858209)) (node (lf 97926681115941660810297348) (lf 139653412798566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332555800609) (lf 1144052852273938516) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293463) (lf 7010456380421731205134) (lf 3293463) (lf 3293463))) (node (node (lf 11342766245) (lf 927853682484691020) (lf 11342766245) (lf 11342766245)) (node (lf 100344237589254090412032012) (lf 1135006070465789998) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908965) (lf 1022418280415428628) (lf 1908965) (lf 1908965)) (node (lf 3490125) (lf 7010510426915794632724) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286739) (lf 3178833) (lf 8191183112428646236180) (lf 286739)) (node (lf 12416524453) (lf 981896874993221637) (lf 12416524453) (lf 12416524453)) (node (lf 121509793849485) (lf 123151745204270) (lf 121509793849485) (lf 121509793849485)) (node (lf 893027) (lf 1022424877485293588) (lf 893027) (lf 893027))) (node (node (lf 1138699) (lf 3219847) (lf 990874387568263190) (lf 1138699)) (node (lf 3959873587) (lf 1026943869403299936) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 1008905279020630068) (lf 52232641372183) (lf 52232641372183)) (node (lf 974965) (lf 1022418281623388198) (lf 974965) (lf 974965))) (node (node (lf 10182836929063844724740) (lf 16912523388) (lf 8191183121224739258404) (lf 10182836929063844724740)) (node (lf 9224227824150620029098) (lf 14630469686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718556749) (lf 9298122885732774887482) (lf 68725718556749) (lf 68725718556749)) (node (lf 134155989614776) (lf 127558583386192) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 6375563279) (lf 837768495663366196) (lf 8560145037491505184828) (lf 6375563279)) (node (lf 1026932878448541828) (lf 927836086473179180) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332287299617) (lf 8412724221582542372950) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211553) (lf 6051252710184853962766) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3211609) (lf 972858889278717972) (lf 1597603)) (node (lf 837764100167843978) (lf 981897974504865797) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100949364644900102929465414) (lf 1026933971449659438) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941675) (lf 846759199962005526) (lf 1941675) (lf 1941675))) (node (node (lf 9887797105876965343236) (lf 3277185) (lf 8117423161029972967450) (lf 9887797105876965343236)) (node (lf 101716973740197) (lf 1144040758250029158) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 9371972909123995729972) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 846777891659677752) (lf 2056439) (lf 2056439))) (node (node (lf 117657878806662) (lf 918828890909671468) (lf 999889283538616356) (lf 117657878806662)) (node (lf 16980091061) (lf 113263388508236) (lf 16980091061) (lf 16980091061)) (node (lf 53332690001999) (lf 8265123241897275113548) (lf 53332690001999) (lf 53332690001999)) (node (lf 1139548161054703804) (lf 6051252709085342334988) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2885984291) (lf 1135006071070359604) (lf 8191246185913173721150) (lf 2885984291)) (node (lf 8486466157489704943750) (lf 927836086473244716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811043) (lf 9298194964217533874272) (lf 811043) (lf 811043)) (node (lf 3457327) (lf 8191093037137563779086) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1171591) (lf 3457381) (lf 7010483406417541988374) (lf 1171591)) (node (lf 97318390243469) (lf 123154362794068) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523155985) (lf 1135032458745249838) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315497005) (lf 1022424877887946778) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 12080701492) (lf 7969822190140798730272) (lf 1187857)) (node (lf 34638441930775) (lf 138550008840236) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384969) (lf 1008919572671742006) (lf 14564384969) (lf 14564384969)) (node (lf 7852564533) (lf 103360737443900) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780629) (lf 1135001673023848492) (lf 8560145025396877279270) (lf 10805780629)) (node (lf 17047216314) (lf 139651802185806) (lf 17047216314) (lf 17047216314)) (node (lf 123710025195735) (lf 8412679181188222074958) (lf 123710025195735) (lf 123710025195735)) (node (lf 25770836064) (lf 8191183108030599725068) (lf 25770836064) (lf 25770836064))) (node (node (lf 6641602578041397330052) (lf 125351036895237) (lf 999917870841004112) (lf 6641602578041397330052)) (node (lf 15638012101) (lf 7896134299634698403884) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041039229092) (lf 1022413881831981068) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178809) (lf 8191210130727875624974) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1106053) (lf 3391851) (lf 6936804516513626652694) (lf 1106053)) (node (lf 91277957943850287122137102) (lf 1026938371845161046) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 981902380672499858) (lf 8043618184630142189620) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523735087) (lf 1130525562998865952) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879587985) (lf 14362001415) (lf 8191237162221244547104) (lf 11879587985)) (node (lf 1515701) (lf 102266661453876) (lf 1515701) (lf 1515701)) (node (lf 122610245001371) (lf 1135032458745249846) (lf 122610245001371) (lf 122610245001371)) (node (lf 2023655) (lf 1130524465500487742) (lf 2023655) (lf 2023655))) (node (node (lf 981886983751221386) (lf 117653515911173) (lf 8117423177522647384120) (lf 981886983751221386)) (node (lf 4765294659) (lf 126458467762266) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1008926169741606996) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 5903633721598635327502) (lf 3178765) (lf 3178765))) (node (node (lf 1384489) (lf 981886982274367546) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 9371954890327439704108) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 846754801915494414) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 6789122476433113088020) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 8117414150532183326740) (lf 1204357)) (node (lf 15637881001) (lf 1026932871938015237) (lf 15637881001) (lf 15637881001)) (node (lf 1062970472097464516) (lf 1026922976333217838) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 909411) (lf 1022435872601735188) (lf 909411) (lf 909411))) (node (node (lf 9597722763) (lf 3441021) (lf 6789122479731647971354) (lf 9597722763)) (node (lf 12550824099) (lf 1144037459715145824) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215052822) (lf 8265105214304626065460) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974947) (lf 1022421580158320678) (lf 974947) (lf 974947))) (node (node (lf 83572884127876) (lf 17046683655) (lf 846766895268331556) (lf 83572884127876)) (node (lf 9224227823600260169882) (lf 16912449590) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218701) (lf 9298167921729048674362) (lf 139103322218701) (lf 139103322218701)) (node (lf 1007707) (lf 1130525567025397852) (lf 1007707) (lf 1007707))) (node (node (lf 6375858191) (lf 918833288956182580) (lf 8191237177614407335996) (lf 6375858191)) (node (lf 56630687948871) (lf 1135001672419229740) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025212065) (lf 9372081014206750490710) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326241) (lf 7010483402019495477262) (lf 3326241) (lf 3326241)))) (node (node (node (lf 172037) (lf 3342681) (lf 5903651740395191353366) (lf 172037)) (node (lf 26941055082509) (lf 1035941173053407310) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609439695047) (lf 138546787287086) (lf 122609439695047) (lf 122609439695047)) (node (lf 1958059) (lf 1130507970141470742) (lf 1958059) (lf 1958059))) (node (node (lf 774698310208405636) (lf 8925921287) (lf 8191345245313766752282) (lf 774698310208405636)) (node (lf 103916265447573) (lf 11543101484) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571270) (lf 918836583665713206) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056419) (lf 1130507972423172152) (lf 2056419) (lf 2056419))) (node (node (lf 3825410071) (lf 94563637493767) (lf 828753596270444582) (lf 3825410071)) (node (lf 1564735) (lf 123158993305676) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 9371927886321861476428) (lf 6510338127) (lf 6510338127)) (node (lf 2089087) (lf 6125057699778824273932) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 102263641554998) (lf 8191345265104976052286) (lf 11476983971)) (node (lf 5973286983) (lf 1135001672419295276) (lf 5973286983) (lf 5973286983)) (node (lf 1859747) (lf 9371981942711529554020) (lf 1859747) (lf 1859747)) (node (lf 3260721) (lf 8191102044336818536462) (lf 3260721) (lf 3260721)))) (node (node (node (lf 204807) (lf 3408231) (lf 8117288050842128351254) (lf 204807)) (node (lf 103915460010125) (lf 126452763508820) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396644407632502259728) (lf 927840484519755828) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941677) (lf 1130504672277626912) (lf 1941677) (lf 1941677))) (node (node (lf 5435957263) (lf 12483338298) (lf 846764696245076000) (lf 5435957263)) (node (lf 93696104730989123407855654) (lf 12482723886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627905540248) (lf 138546787287094) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2007221) (lf 1022435875286089788) (lf 2007221) (lf 2007221))) (node (node (lf 14563942553) (lf 98964972404782) (lf 7010609521500759752752) (lf 14563942553)) (node (lf 12819308721) (lf 15301640276) (lf 12819308721) (lf 12819308721)) (node (lf 140202833862871) (lf 8265123242996786741326) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260675) (lf 8117459182130410602508) (lf 3260675) (lf 3260675))) (node (node (lf 8412526040113757855876) (lf 126452897726518) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5302231115) (lf 9298086849239174463532) (lf 5302231115) (lf 5302231115)) (node (lf 57731273252903) (lf 1130511268005314572) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309881) (lf 8191237152325639897102) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646727) (lf 3539307) (lf 7010609507207108591638) (lf 1646727)) (node (lf 11215841098488869093392) (lf 1144031961552699397) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972254741) (lf 7600977391653600460852) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958095) (lf 846766896543399972) (lf 1958095) (lf 1958095))) (node (node (lf 1812127763) (lf 14630838362) (lf 990879885126402080) (lf 1812127763)) (node (lf 1531963) (lf 117659824472116) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 7600977394952135344186) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16577781975) (lf 1022435875822960708) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228128795) (lf 123154362794030) (lf 8117450199120411656248) (lf 4228128795)) (node (lf 13624729795) (lf 126458870415456) (lf 13624729795) (lf 13624729795)) (node (lf 6510338137) (lf 1026943867054456916) (lf 6510338137) (lf 6510338137)) (node (lf 3326221) (lf 7010438366023221690382) (lf 3326221) (lf 3326221))) (node (node (lf 7046766631) (lf 1026922978682372154) (lf 7046766631) (lf 7046766631)) (node (lf 51132458688525) (lf 9372080991117006307372) (lf 51132458688525) (lf 51132458688525)) (node (lf 1621353596925313064) (lf 124804099866638) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3162439) (lf 7969714097152671875092) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 855765298430066708) (lf 1204359)) (node (lf 3959808043) (lf 1135019264605519877) (lf 3959808043) (lf 3959808043)) (node (lf 8707854107422429315212) (lf 112155823800366) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811083) (lf 1022405086409916438) (lf 811083) (lf 811083))) (node (node (lf 10403045515) (lf 3359103) (lf 8117288053041151606810) (lf 10403045515)) (node (lf 33538930286629) (lf 1135032459349426276) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748119) (lf 8486484157588052852788) (lf 119311441748119) (lf 119311441748119)) (node (lf 811059) (lf 1130512369261789222) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 810742499852582956) (lf 855774094523088932) (lf 1237015)) (node (lf 68723570860077) (lf 12482936890) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232520908) (lf 9372080998813587701818) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056411) (lf 6051198665889813790732) (lf 2056411) (lf 2056411))) (node (node (lf 10551960982613441822734) (lf 981883683739484212) (lf 999902477678149692) (lf 10551960982613441822734)) (node (lf 127007486189767) (lf 7600869300864496861228) (lf 127007486189767) (lf 127007486189767)) (node (lf 1013431976714764448) (lf 8486529214475047567450) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309861) (lf 8117288046444081840142) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1220741) (lf 3473755) (lf 7010456384819777716246) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 1144027563506122757) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131406606491791) (lf 1008926169741606958) (lf 131406606491791) (lf 131406606491791)) (node (lf 1663147) (lf 1022435872735952918) (lf 1663147) (lf 1663147))) (node (node (lf 1171471) (lf 11543814188) (lf 8191093047033168429088) (lf 1171471)) (node (lf 6936804533563976614036) (lf 112161729380396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 1026922976333217846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859763) (lf 1022438074040942648) (lf 1859763) (lf 1859763))) (node (node (lf 5972893717) (lf 1008900883457245228) (lf 7231970444888118886438) (lf 5972893717)) (node (lf 4228341807) (lf 139651667968076) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 9298185946023162839116) (lf 6376087639) (lf 6376087639)) (node (lf 140203773386943) (lf 8191093036038052151308) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1351717) (lf 113258757996598) (lf 8191246189211708604484) (lf 1351717)) (node (lf 7047028805) (lf 837764094328520748) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076773038304280612) (lf 124807858315334) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424565) (lf 7010609502809062080526) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598021) (lf 3539303) (lf 6936714444521079078934) (lf 598021)) (node (lf 8707655931444491223180) (lf 138547525812308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 1008905279020384308) (lf 6107603027) (lf 6107603027)) (node (lf 16980484301) (lf 1022421579755667488) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288604689) (lf 13691314252) (lf 7231979448788838760480) (lf 3288604689)) (node (lf 1515577) (lf 14362001454) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 1008926169741606966) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023543) (lf 1130524465366270012) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 102258474074117) (lf 8117450194722365145136) (lf 6107389979)) (node (lf 12685090977) (lf 119861129461846) (lf 12685090977) (lf 12685090977)) (node (lf 140202699612367) (lf 8486511193479468286030) (lf 140202699612367) (lf 140202699612367)) (node (lf 3547567) (lf 5534689832924518449166) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 139646903238710) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 1035922479140995116) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563297027211302) (lf 1022438071088152588) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440955) (lf 5682272796012252938260) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646725) (lf 3391859) (lf 8117414151631694954518) (lf 1646725)) (node (lf 11879686289) (lf 1026940570734198874) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726246480931749908) (lf 8486421107193269551156) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16040927409) (lf 1022424878559035428) (lf 16040927409) (lf 16040927409))) (node (node (lf 14161191059) (lf 15033491552) (lf 8191345248612301635616) (lf 14161191059)) (node (lf 94905178124558541550665770) (lf 126455917625396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555817037) (lf 9298077849736501100602) (lf 53332555817037) (lf 53332555817037)) (node (lf 16443580633) (lf 124807857963078) (lf 16443580633) (lf 16443580633))) (node (node (lf 6375612439) (lf 126452897726510) (lf 990893079265935416) (lf 6375612439)) (node (lf 55531042086981) (lf 138553766936676) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338081) (lf 1144039658134208596) (lf 6510338081) (lf 6510338081)) (node (lf 3293461) (lf 8191029986742780477454) (lf 3293461) (lf 3293461))) (node (node (lf 3825606697) (lf 1135009369739460666) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140365) (lf 981883680853491758) (lf 51132727140365) (lf 51132727140365)) (node (lf 15638257865) (lf 1130491477332590612) (lf 15638257865) (lf 15638257865)) (node (lf 3342663) (lf 7010501419716539875348) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335435) (lf 3473751) (lf 7305793440084505690132) (lf 1335435)) (node (lf 12550774955) (lf 1144026464464650316) (lf 12550774955) (lf 12550774955)) (node (lf 44535523106831) (lf 1135019264605519918) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958125) (lf 1022408384944848918) (lf 1958125) (lf 1958125))) (node (node (lf 13624369291) (lf 3473791) (lf 8191183115727181119514) (lf 13624369291)) (node (lf 93091568025198314593337380) (lf 1144039658738401380) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 8486511179185817124916) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056437) (lf 1022418282294476848) (lf 2056437) (lf 2056437))) (node (node (lf 118207768879251) (lf 94567060127788) (lf 7969876235535350530084) (lf 118207768879251)) (node (lf 16980091067) (lf 125356808634426) (lf 16980091067) (lf 16980091067)) (node (lf 53332690034775) (lf 981896874993287244) (lf 53332690034775) (lf 53332690034775)) (node (lf 8389501021) (lf 6124994649384040972300) (lf 8389501021) (lf 8389501021))) (node (node (lf 15100813465) (lf 1026919680147488820) (lf 8191345264005464424508) (lf 15100813465)) (node (lf 7896134315035445444742) (lf 8264952087519248678956) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709823844512) (lf 9372081016405773746266) (lf 123709823844512) (lf 123709823844512)) (node (lf 3457325) (lf 6936714440123032567822) (lf 3457325) (lf 3457325)))) (node (node (node (lf 122887) (lf 3514795) (lf 8191048005539336503318) (lf 122887)) (node (lf 97318390292645) (lf 119852807913477) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978770998018190) (lf 1026943867054456878) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7315693645) (lf 1022408385213284378) (lf 7315693645) (lf 7315693645))) (node (node (lf 927820697673220230) (lf 1105966) (lf 8117360113933724549152) (lf 927820697673220230)) (node (lf 9002857884217955877012) (lf 119858310889516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103971162662587912732344344) (lf 981896874993221686) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389566565) (lf 882808887701962812) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893333) (lf 1035922481221517356) (lf 855775194034716710) (lf 10268893333)) (node (lf 69823216672815) (lf 123159127523406) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364418639) (lf 963883575726997582) (lf 69825364418639) (lf 69825364418639)) (node (lf 1148555359906676926) (lf 7231916387398939181068) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88255274414891845003001860) (lf 117656804573238) (lf 990900775847329862) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 8412553061706957799468) (lf 13490512069) (lf 13490512069)) (node (lf 130307766132933) (lf 1022401787203895308) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408183) (lf 8191201123528620867598) (lf 3408183) (lf 3408183)))) (node (node (node (lf 335897) (lf 3260777) (lf 7010510428015306260502) (lf 335897)) (node (lf 26941189316623) (lf 981902372551442437) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134467) (lf 7527109350565335220276) (lf 14430134467) (lf 14430134467)) (node (lf 8523735143) (lf 137999447359520) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 688133) (lf 8117423164328507850784) (lf 10805715087)) (node (lf 11511025036863824265240) (lf 15435874350) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610379350219) (lf 1026943867054456886) (lf 122610379350219) (lf 122610379350219)) (node (lf 7986798679) (lf 1022424880303865918) (lf 7986798679) (lf 7986798679))) (node (node (lf 102264984453258) (lf 113258757996590) (lf 7010609525898806263864) (lf 102264984453258)) (node (lf 104466222612640) (lf 138552827412566) (lf 104466222612640) (lf 104466222612640)) (node (lf 1144037465621479638) (lf 9298185947122674466894) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227913) (lf 6124985643284297842702) (lf 3227913) (lf 3227913))) (node (node (lf 1035920284480454790) (lf 927843783054671877) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698537163) (lf 9298140892434703007788) (lf 14698537163) (lf 14698537163)) (node (lf 9076870068535266394278) (lf 1022408384407977998) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3350935) (lf 7010438369321756573716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384601) (lf 3539315) (lf 8117423158830949711894) (lf 1384601)) (node (lf 1450129) (lf 1135026961791287386) (lf 1450129) (lf 1450129)) (node (lf 52232775721031) (lf 8265069185507607035956) (lf 52232775721031) (lf 52232775721031)) (node (lf 130857723297968) (lf 1022435873675477028) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 12013756563) (lf 15435874309) (lf 7010555471708161441828) (lf 12013756563)) (node (lf 105016045559987) (lf 13690830902) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725718605901) (lf 963872580610719802) (lf 68725718605901) (lf 68725718605901)) (node (lf 135256306680024) (lf 124809065988176) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1812127759) (lf 139646432821253) (lf 7305766440476973973564) (lf 1812127759)) (node (lf 125907840344261) (lf 139654889193596) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510321745) (lf 8265123247394833252438) (lf 6510321745) (lf 6510321745)) (node (lf 3277083) (lf 7305604285601620901902) (lf 3277083) (lf 3277083))) (node (node (lf 11879653543) (lf 112155823800325) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939107644646129676) (lf 1144013269854748718) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638241481) (lf 846758100450377748) (lf 15638241481) (lf 15638241481)) (node (lf 3408207) (lf 7231871355800711905300) (lf 3408207) (lf 3408207)))))))
set_option maxRecDepth 524288 in
private def p28370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2efc34f86a70e02180c68a8be9062a2dda68ac62b0e323ba43404be98d6618ac34f8af5057600dc5f48a9925bd2fa618b8ac30c5609e43404bbf97d217f45df4be98d4e1a7c37f81510e012efe624862b0d022fa417686a70d3e1c0c266814f029609e438a86b30d3e0aec6b7807300fe1c640e78d15062a0c645df4d6f994e1d0464e4d158d661a7c15d8eab1caa380c7658e730b160a6c64e4be98c563124340807300fe1acc35387190d3e344c176870302960aec652827917d2073c1898e731d560a6c7014c49a5962ddc96c8c491aee1a9c34f8703029e051470c8e4f099a1c042fa86030c0a1c5431586811cbe35bc6d78da50afe34541638ce89aef1a7c35392d90e0217d430186050e064b2c5bb87150c561a0413f92cd1adf1d046b74c498d3e1a9c96c87010c061c0c9658b770e2a487c9708da50b16312268ac7190e2a34541888709099236346bb84550dbe1b04908828719d1312638c87151a2a18ac340834b1dc631241988ce8a5c31c5454f8a9d0c56133496fd2bf0d01487e34f86a70e0217d430186050e0618ac3a08d6f0d0129de53c8a7701093b9e27f8157243d35be18887170e121c641a58ee7099a13246868da11b2230fc6c38d6f0db20ce422a8cdf0d8213f414392109dcf09fc7738a87950a2a1c0424ee78e2e4b7438c8ee925b60ce42628a4d09fa3b9c29a8a6714ca4afa96eca7914ee4afa526ca4d14964afa96dc97312e24afa774c9ef13d64afa773cee90b1a3b9a96cc62b25af0d5434052d5a3d61efa969c75f1102202a968c27b01094b3e1aa867ca59b2a7454f8084a5971a9c315869f0bfa19f41aa8700a593115c27a84d4a58f13ec6ba52c5913e4ac495052c382a202120b2c7170e32058e0b18164a58313142594163803a058a95fc27f04fa021295ec213062e0bea3eec2fb0fba1372232d2a509de18e423284630442087401452bb8e1e0a1c0ab91f509ae1f763ee87e110754ae638a86eb0ce21cea951c6e32545086e109821b03794a5694a873a903b220c40e52b7907e201295ac7e10fb94ace3e192b190e6214a932c61d24ca1f62930c711066a4982957c711050e0ccc17b47f98b4221043fc85bd046610021cec39d0bb94ab69028888a557116c28f84d4a5531c440ab852509b14a9e92a8638a4d7168c93552a58c621ad427752a382360b52950c38f0ba147563258726a3a71c648e9830d23aa0a3c14892788ec31d8403251d38e3218dc111822523a54a7e44087caa53b219c44687fea53720b43e7c83d0f9d4a6622d848aa52f193433d44b78e3219b425b52958d5a0c1a949c86b0c394a463368738a507193c93bc3df2505222e38c86b9051e0a4493b84f08ea31d4444543e187c22072418c89910614a3e03e808103454a36325928b8cde19ea39fc66d0e7d4a263379236a497019492582e2a50f03e40935285897a122a25bc3450e7d12c625b86ab09614a0e337863887c3220c44e43dd87c20f7401452818b46175a93fc6ed0e7149f610181fd0b8d077e2d585af03bd1d663ac88650c3920e6391861d1112226443247558eaa20e293dc88d106549e61f2927787c600a2901d203106549d6937889ca4ab16b42d780288ff721cc3fd47d588ae13ec26a47a98b521b4432885c68ea7495444b44238b461f543ec87510ea61e8c427886b04d2175c211861c8eaf1d5c3d452738ba649c63d2926f91062142936c21704c547868f0861ca4d70e3c2eb526990a621cc40f52678e664944131526590e621aa931c27904a9498614382f6a4bf085c14382fca4bb0514090525b88aa122292cc83111321fe292bc83124ab2264444525390e61e9a928c7a710e6227a927c04b03b94936170806524971f343b0c8710ec149261b483a0858300e40fe81a903950ade15b86a50581491e02581ff03b902be01a824b015d491622e84ea81eb03dc07a86baa48700dc36781148937124c24d86baa483161422744e582021394233523f806e0524042523d809a0dbc1ea839ea47710bc1b7839ea39f473c91c83a306d2103a91cc3bf081d473e21791cea46f1c6410f8638821b03cc086523582be058418284e70c7148ce0798149021948c61ec8638a45f221c3d5522d809a0f0c042522ba45202c432d8254a45300d40574793910e1e4a913c1fd009606a40f05225809607fc0f147ef910a1fba911c2fd032e48863ea888d0f01487e385921b09b20be4418868d243b1d644448722a4371c2c3e987db0eb21d54444883909ae1364345860b0e45486619b80bb0325485e38986510da21c9a90ac2eb05da0212909c70d0dba0d043995211a41e1c8c44487590fa621d417b86190d35483e303860d0d360bdc906c87911061f5a905c0f1022547c638b854923e1482603c84cea40f1ff430e875510d9481644c87d2a4071d4444d52018dd21c0a8e8d1d109e1479e2d086c70c82479a8ffc289057d47f62d485c4a3f71c5c1ec84eea3f30b9c15d51f7878a1bfa8fac15705f947ce38b845d0aa647c61ef84e8a3df1c5c22e855307be13c28f6c89b23d722343ea51e9850a0bda8f3c1bb0b7947961ef845d09e1478e30e889b23c3223443351df8e1e115c27e84d4a3bb0da41df86cd0709476e387815705f5476644c8896a3af1d5445051d589de1ae418651d389de474623184650051473e1b783a6a39b149c1e7838f084d) (ReplayFast.packedGroup 6 0x1a0420986a70c7a1afc13c869f0d6520e64a68741126d1dce4d5874113311ace4f1892d1402296c5278a41062e084c32f83d109fe20e234fc6bf0e2e1c5438487190d3e287c50989dd124e28244ae86d9062e13f422b833924220a1c4d8469f8d7e18f401b8035007200ec2d087090d661a7c1bb85070b6a373c7048e79108a220c4478723062208cc14e82bf122d1a9e13585a114fe2aac4fa8aa114321b6432f82790c7e0f444a3897b04260ce430e886910d6219c4418873111a214444f87a318921ccc132838b0a7202dc21d8a328183345430285e7133e2efc353862b0d3e2ab4340898b13f6030413c827f257e485409487031c9e0514266814b1c3237dc49c802f01d61dcc7244c498cbe17423afc8810ebe0192526c44f0f974b4c03240c18182267c68a8aad131618ac34085f50c0a179c5df86b30d4e1a7c13c827f257e48540948703097613240a284cd029624e415e87cb0e2e1c6419685151d561c8475c49398d7e18f42d885a10e2e1c2435986350d3e06dc0e481cf0b6e009c15d8845070a0c444418515111e103c69787228f971acc34f82bd0f9638d47068e7d01d600bc3b9c29b03e60b8c3e488870ee6041a3e5c7170e2a162c06c87cb1c3a05dc2af8e828f9716c42d087170e2a1f2c1d683b312720a6c6478ca3192a327c22d865f0a6a35da49cce091c160da41c247cb83e600c4227880b11021f2c3af82e300ca06ec49c49e1908a220c44740c18836267c68a8aad131618ac34085f50b622efc38b87150d4e18d434f827f257e485438184c9099a0e942ad8e7313c23c1420f8df30182008404783850826144477149fb9c06268c381477b910a1dea4f2c4cd0109278638b87151df9268e0a68d8c931718ac34085f50bce16844c58355134526fe33086e12542213c1658877911a21dc34d49a38c6a011c315804d0876012c02487170e2a1a9c34f8703134626fc7128e21058a0d2c71749bf8c6a011c315804d08761c5438c89bf1472278419a89e505920d2c75749e580960d2c74849bf937e012c02389e505923a6c20f8de093cb3ad420f8de4937f01340258eb305923a5a4d1c4bb13b2270c4e789b70cbe14e46b384c5137e116c1c78d76931718d4023862b009a10ec02580490c0a16c44c589a31d963aac6f48e8d1d8a38a4164841f136d268e00c86b30e321a7c13c81c905724b624c5c5f50dfa1ac4024804d0d4e12d400c87150e320b9c13c834f149a268c4f2898b18923b4476284831c51262e38a871913f624944d7898b12b60cfc18c8ebca5b3312449283191315312618a83171231279602587150e3229c44f289bf189225a290fd21f02124b2e413922f910e1dca77ec55b1df91da63b4922f04e53bf67398efca5930c545de52c597460c545e1521f876a130a787ced70eb93ba63c4819c9dc73c3c697cd2f1a4313e46904d67938a1d044ec4d2f8e2e34bc693cd670a0e349a697c7170e2a14143a08d2e9a4313fc27e8d209ce71c54739851f9dc6147c29085231a993b8e7718d5b0a66362a771c5350a723512739c7170e2a39cc6ca8edb9a9e14fc6bf4e738e2e1c546a185279b0a149c6aa4d438a5214b46a14aad8c562ab43404d339ce6348e6918d3309f635c2691c4f509ee348a739cd931a5a14046b64e678db21b846764e5585a222746c7c8830f8133863638879910621e434d4829910220a2556cd15177e1a9c34f8ce10e060bb45564d6f8db2197c21e843b0a3a0e2c39992750ba12ab62fa86a70d3e1c0c5568719069e4afc91289f7154625f44ea8c49867231226b1d2b10fb12ab638a8aad05da4afa670cd150c0a33845df8715155a380c6b78dab1ac61c5c13f8e67010935de36f848924d217426b1c7150e2e367c31a862b1caa148428f8d631b1e10e421e84c901c248b26b7cbbf0e2a338455684cd257d338668a85f50c0a179c4cf85a1177e1c5c31a862b19c213342628d6f1ce64afc36d87090c6a18ac38c8047009a27dc5518d770876197c39992c5146920264048ed7910e1da2739ca6d257d35be28e8d6f0a6a14e45368d4b010a397e070843c9adf14745408d83010a14fc070843d1aa5338668a8605177e1c5c31a862b19c2364c5408e5f0a3a14b42948d531b0610f426480e10109338668a85f5177e35bc6d38e730992362429a86d90cbe1c64687826b0e1209e45f28c4104260ce493381d719c139ce54692be9adf34542fa8bbf0e1218d431587191ade4afc68a85f50e32148c31586350e1235bc5df86051c06395438b87151ccf13242af4e5f977e34543028e031caa1c5c38a855f09924afa72acf050b16399a701c14f1b1b039c0424d77866a0ce46044d6f8a46011c02689f7154610ec32f86d913aa28d419a83d30e66226c44688332592295a68ac62b0cf527ce18b8315122d268e4f98aa71346273c4a181bb062a0cd48844c4983ae3a424cfc62b133e2fa62fe867a949b082c1738279038d267e5df862b149a267c10586050cf92efe3158a678c0619ea4cfca4d177e312468a8a670e2a1c644cf8ee904fe4b6c1a792cd06723af24cfc27f05ce267c90a89eb062a26724cfc9ef062a267a526cbe918922efc34f86a70e02181430187031a2a2934533ca9715324afa526c7170e2a09fc96e92cd0e822a1c2628a4d09fa3b5c2c68edb0a6a299c53280849a2b18ac3404be99892)) (q (ReplayFast.packedGroup 6 0x241c0608013108e1e7c0e98e0b00ce004403a81bb115e07742eb895913020cd449645d78bae084435981bb0c8a1b0c385803921f6075c55289f124c21f4c432921c915f03044838013108e1e7c0e981bb1c1622bc4ac8981067624b6114892c915f03047058963115e0ce44eb43cd8e46187427983cd07d6105c4ee49638376241c1148847125b00e419691088baf0cc419f89f883a700d401c81d30bae244a0e9c01303a60cdc70588af868627e23cfc0c1120e004c423879e912f075c2e94847806a00e418887a713e6261c18c89228f4f09e412e479f80261e9c461832f0e1600ec2e2879f12e227ac3e0cde10fa6226444487c08f3f0cbc38581bb0f3e2564142821305ee1f4c44c880112c51e7e0dd85a1065e1b0c322870b04222194391889110e6211c3cf85b7046e179c135868490cb08440dd85a10d86191438584f31bd221941428de10fa62264420879b100216f411d83f9140121964ee850713c51e9e461832f03a7004c3d3870b007617144898923127a37843e988991112074a3d3c0350072175e13c8a1904ad11a635184970e05004e009822d8d9e0a2431a401380ce01d400881dd0d6600e401a8e1d007617140098e0b045a11a42eb8319129e26ac4d0833f03ae43ec1198f3a8baf00dc01c8913129a245c49f833f03ae43ec14e8ffc88d3019c03a801103ba00d401c803b116e175c36e8469129e26744d0866704220cfc2d081d7227a43ec79d85b3045e174c938826288d3019c03a801103ba00dc01a803908d225c4548833f03ae43ec89a8f3b1ffa08bc14d912906aa44b2234c6dd0c8a019c03a801103ba01cc038800f001a06ec05e812106820a0c3618039221243ec7d0905905920a7c882846906aa097c87f44698b421c2c3dc87bd10e61f84423889510fe16f4391869b08d2258a2ebc039130226ac54e8aa50376075c19e90fa845b00e401a8e1d00ce01d400881dd00e200344e4898313ae254c48e863d0376199c1088319045a08dc05e834321f6097c7d0422d863206ec35f863d0b421c2c3ce87a111061f84422889510de16f4391861d09e60fac6f489b08027019c03a801100e607743598039006a3874385803b0b8a01c4007800d065e0d1405e81211c4a004c36e85d7116e0c644a789a10cce08440eb822d20a63e6c797818d0462499a116c2110cce08b411992671e3e063478945d78076171403a801100ce00e401a8e1d03ba1acc1a28e25065e1c2c2eb8971133a24f454882110506075c3d387c190ca292a3d3c6670dba2244447888910e6220c44c87a70f82225c13489bd05a9219632286c30e161c8c27985071bd228422ebc03b0b8a01d4008806700e600e401a8e1d03ba1acc1a28e250dba003c090800d00e202f4197863d0d7e175c432894f1342199c0eb8e21125a21cc44888af132524b610885a1006a00ec3d3885304c6174c11785b31e7922be385872309e6141c6f4898e90cb1b74006807100ce02f41978039050606ec710886512ea199c45786e914d2046c82b8f690696097c82a48af8d7e18f42d0870b125a214444c8875112e1a6c39984530a3a150c457492d8d7e168438586a3149e200444c8875112e1a6c39984550a3a22be2988a6925822a22432c1d7117921462d088410f6a16dc14f85e705ae1c02400c6bf0c7a168438588410f6a22242de82a308e21c8a2ebc6dd001a01c403380bd065e1acc01c8913122e24fc33381d71c42175c0e9c1d31259175e14185a11122223c439888310a61f042eb85d3059e0e2c2f385b3053621420e9c6bf0c7a1c2c39184f30a0e37a44934013807200d470e83451c4a003c03980670242003403880bd00ea00440ee870b006e00ac009803b00ee2724457898312a624744e6863d0d7e199c18c821103761b6471081d310ca19bc4da83a101763e7c7d18f691f4a3d741a6834902560eac400924d1f39219619780391c12219444c8e1b1bba225c4dec18d0e6521962d0832f1c12226443288970c3a1ccc1e6851d0a8614f42a28639137a27044da830523c93896007807300ce04840068071017a01d400881dd007226044d58a9d13ae253455283190376075c71046b38b561aca710d0f920a63e6c1a681732161387613c821f04ad38662fa8e0d8cd619ea705c6e510d138262d088410f3616dc11b85e704d619f26fbd10320ae0b2487c4df390e61e7a6f4c035007610624cac3d323bd26464d08987001e0034033801300ee152c2a78551132e05a41d189951322055c05d838f1efd10fe337843e9bcb198c37081d70845378610b91e88d6717d437386b29b9f09ac1314d8d8cde1a026b3c5f50cd619f2697c45b0a6a135a68acd15230d200e43988029a2b16cc8be4c9f88de487a31ac037007218d25dfc2930d752ab6388821706620bda53fc29f108e21cc3dc4a5b846e290642288830f3928ce2e98d6305ed286631786809427494c3ec499fa0260a6c8b0498ba41a1a6a49cc54d0b3924de33186e103ae49cc133486b9e1e0192400c801006a00e478880d11f0d200601a8039100121a6336873a90a300dc01d8fff203e173c8114801819603247934709837643e2359c66b0bbd1a9e37484c50dfd17162d485c48d3f214444188008b8b1b342fe85c48c6b0b9c15e462b90e6211a060c0c1006a00ec68a85f50bce267c2d087170e2a1c2431a862b0e32) (ReplayFast.packedGroup 6 0xe8a3eac3d10fa9214636388508baf1f4c2eb49bf8b4626fa6b7c70d1add108e3348422949b011452644658e2e11923eec7110fb91fe632087f89c3b1c349334e1b8e22488a6f0c70b2421367e1098e1a953b011c54e4d778b4635da697c3332575312638b91d093f300d491546098c12483a4f2c33d13c924de2d18936936b1b7c95049a38e2a4a524bac04d239d22be1dc924091571c448fa48a98cc2473244cc70d1b3d22362d189f8910f1c344da4885823e25d2234c6ab08d1220e3888de09103168c62447a78c9e1e9a43fc64f1c3921f610589a290f71c3469748738dd222ba10dc031043521c638892bc90bf1c3c955485d8662497a3eac70f0fa9139624984e48bab168c2ea42fb8e220bea2dac5a10b69041e01781068ba3168c2e841bf806206fa0dec03103790dee019837a86f300cc1bc437d80660df2054c02d0151029601680a4814f00b405340ab805a02aa08ec0410239076e02181da83b3010c0ec410b805e042a084c02f02110e4e0228392872b01141ca4391808a0e422e9c5a30ba5210e44688428ecb22643b2484d91322132005c87100151fa643887e88f2b21c43ca476d90e21db241fc87110bd1ebe43887ae901b21c440647f390e21fca3f3c88110b91f8644087e68f8b1f843e247bd8fc21ef23d0c7e10f411e163f08784904320fc4104817907e205a3fec83f0ff91e0e41f8782908b21cc94947b791061eda409c88310251fb644188448fbf1f7c3f648638fbe218a417c7df105d203e3ef880e90c31f7c45547f78fbe1fda41ec83d10c11ec641e87b08f2f20f43cb4875907a22a23a6c8870e991f9644387e48e9722143a54799910a1e6234dc87f0d3521be43e869a90db21ec34d476590ea1a6a30ec86f0c391d8e436861c80cb1d94032475d8ec601923adc75d00c91d3e3ad806480171d3c005474d8e9a002a419c53d0676055c17c86990e1a0bec30d86930c2a1ccc44d888d1066137217bc71105ed0bf638882fc85f31c4417c47238e161c8a399c70d0e65136638784d889bb1c3c26e44d58e1e135226bc70f09ad136e38784da8b6f16842db45bb8b4216ea2dcc5a10b7116f62d085bc86df01341b7427b8c9e09ea1b9c5ad06e53a6e024925c9c171c5470548698e2a21a231ac6cf0c693a5e3268d8c9bd319346f440c18e26030239fc7150e7d3a4638991d49d1b1c549484e838e2a49fa73ec1fd249d02be07280ae9cf316a493e4e73809a4922727c049250d392638b92449c6b013491d4e2f806e48ca086c0370219078602581e083cb012c0f243a3809a0e8a1d3c04d074d0e8602683a0873f01341cf43a5809a0e9239ec7150e791cee38a873a8e731c5439c41e38096078a0e4c039039113b638b84ec89d71c5c275430f8e320c3a278c71709e113a638b84e889df1c5c27747298e261ca2059c035016502c601a80b0836b16bc0da4113806e044a087c037021d031602380c48bcb16ac2f24e29806e482a091c0490245049e0248126824b012409240c3808e030a05ec047017902fe02380be816b00d405a4111806e0442090c0490241045601b81148b8f16a42e345c98b5217222f1c5ab0bc517862d585e08bbf16ac2ef45dd8b5617720e3c039038d073e01c81ce839700e40e541cd807207321c1c03b07050e0601d8380870f00ec1c3438580760e121c4c03b07110c1e38c830686131c64184430b8e320c2a186c7190619172e2d485ca8e5b1c4c396472b8e261caa393c7130e4d1c96389872493831c2c4e04865807221922e2c6490b89389638b92a483bf012c0ef4e218076477270dc3171bb9382694e861c9bbb055c90d91da9b3f0d0c2a189b48e971d2c0054c9f942609a2526c3ad14992a7605e8099013618e2544c4e102c50dc61d185ad06e21aea534c6bb02060282527c633044a088c35d8a4b88be11840144a339466433c2c290d09467162c2c49194814318cc0504a01826e00cc64f40a18c62028492a49f98cbe174a402c70d0cca10a439991d710090dbe1b783a093e31a8435486fe93cb199c2a280bb2426494413449e38d9a17f437f42378c8206ec11b49dd8a6214f46c949c18e1e1c346cf439d8dd219bc2d585f5073926f602684b0936b198c36c873293430f3c222842884f709ec6c6470793421c1a4d6c6e909661a8c38149a18a5a148c6a947079ab214e46c947058e0a1a74383499392c6167a4bac461115d0dce1e083c506e5258e26589e483bb077459a492d828a050c38148af899212d244bc66f07aa10f2433d0b71fe60a6c865486580da00640e548538996167c270859c908f40ac7b1841f20491f0684b904f02fe3e5a1e6c015002e05820eecb5309f62da20e9c66f14cd019e17382b68027241c01d85c5006e019c008803900ea030400981d30d9e0b9c31a82b705021ab40ee8311064a1c0435985e70f820cbc70587d3079a211c4a983351301211e19c833113ad1f4e48e89130662248a3e0c70b0bae0f3410982f70fb221cc42988bd0f822724548879f8b461e7a3e0c5a1119224043cfc6630dc2225a1e6c6450e1600d401d89eb12b226b44f885a10d7e08440eb86630dc2174c426884f11322234420888910ce0f342da45d7927e247448989230b46198c37081d7042e28ca0e9c8c301821e7c70589070026211c385803b0b8a074c2eb897113d62a7419c87c08baf))) (q (q (ReplayFast.packedGroup 6 0x75c42b87c505a906c62fd81b10bc92f4e5ea935317a613e45ec535389ea140c5ef53518c0a004c0424bd597aa2f7427e8be481fb03ec07e8a4b8dee1bc435d411f8046007408f8a4aa69f048c9a6c0fd01f61aea9a5c08f2687037405e50e38c3e18b4209441988321894208440d881a101c31c50d9851e088c18650bd820e0b743e787769cb3051c0874791805a03543a7426f8eba1ec413745d986f21f7c3b745bf87860e9224ac61f0c5a10521cdc6d30e59018e1d490db075a0ecc86c90d706d20e0472c90bd0f22436c0708f8f075a43641cd90dd00c616fc2c684948b7f0ea41cd90dd1cb242f43c890db0766435c1dd90e3075a43641b480630b7e039420a923d0932166a031d0db075a43641cd90dd00c60ea42ec8499099d176672c90bd0f22436c0708f8f075a43641cd90dd092b43842ec9343092917668708e59217a1e4486d83b321ae03847c783bb21c60eb486c839b21ba0f5421e85d926863aaa3c8c7911cb242f4031803b21b60eb41dd90d921c608349165341a56221b272cce5904d60e6c9a090dca69303fc35d534781d604229a2c107000a029272cd0e30776436a3c8d34521ad1df6079810e8edb1db408445cd8b860e1224fc0ed0211018e03190dd07370ee486d41db88da2d320a8c0910161026604e816080c7018c1d4814502a2052c82390c31fd6026424f90db075a0ecc1dd90d921ae438c755839b0bb6173485c82c9070a16c42e190b5053606940df81db0f321e422e0c7970eed127e04c90db092b0ea41d683b321b2484486b40998752026486d83ad0766436486b83690701026686d877d07aa4d1486b8145208e01ac03983a91cae39641d683bb21b2438c24a849f09320da487085c10c9a1aec33788970c7202640d9802901fe060c848477da68a435c23d8145208e052c7f580eb02a2430c03080630752436c1d683bb21b2438c1b48e73070a176c2d885c3217242d416481a5053604740df87970ef94d161d990daa68712840c69046a6831bf41b145bf8b7e0e122e0c5c107094cfe04780dd017d4cf610281caa6771174259533988b611546b653379316220a99ac75d107a17ba525ca4b09653aae1df8eaaa66706940de5331848e0722997c385081d488619b82172432488417d532d83ae2792995c14b02294ca60a784cf00fa068a8f4c5a123d14c9e22a8764a64b038c05a532382820492990c1bb1f3d4c7e06f80c2a63b025c0b0531b86864c663338732a62f05fc7c752e38d824b8a87fc6c121fd0afe31f82be8edb1db43ba531587a20ffa191c65906461c9a989c0f902454c4610b91da9cf312ec73c530f8cb24c3619487269c3b199c70e530b83761b1c2db53098d261cca983c3151105491618e9244a4e3179c2db49a3868a0c7c93889a30e4d4c1636983270e4d4c0e19b821711554c063068722a5ff115c26b42bf86ee16f20e2c1c5057d4bf61e9866908594bee18186baa5f3075c95152f781760f3c13487570c39465636a9194a5eb0c5494a52f3898a4ba22f1c6cd0bc54bc630b84d4a5831b0c32292c0a5df179c3cf52ed811e00a2975c65f257a227490952e98dd24b7a973c66524254b9637292dea5c7190c39152e18c8644a296fc6cf05ce1c0a96ec11b071e124296dc1c50b8d4b6636e88350eaa21e4450860f24254b4e44392750f3d4ace37081d70f3e4acc16752c186321c8a95ec5a30dc221e2757c6691d5d4aee112830aa557084c18b92aea54f02ec3348264a54b02ec33489a09043208424552a182361b8c942c455250947e636791f8a533046c371929888530f4c05d866908514a7614382f8a52b486c17c5293828a0492948c0e308254a1e22d82171a5d49fe1ea855ca4fb08040f1527380f601fc0d149a38c3e189c4d152718d3a1a9439d862f060d499e0eb9134a4bf05740ad8305254d497614482baa4af0c040b1525182820482926c1c50caa172a924c6530709491610f83068f970a2435d444d8f961132920c099018948ee04992289ebb0f647ae45e38dce178a919c6bb24570db41c052238dd619c439c521d8d9221e21f0c3e1091539e62f386fe8bc717cc2ee85e30c3e39e490e521f835a071a90ed24f0352171a908c369073d42c631f84bd0d8a1154280837708e60fec3fd881490432084437450f8a1e42c2907c203249d06c60d8924ea41b19443688724a41747544da437f8ca60dfc8fe51f58e1a0cec142873323d321dc44d51e58eaa21ba8efc3771e21477604b80bca3af03e40a18120a3ab0f4c22d884f10aa49ec95b882109ba10b40bf8490a3a349ec8ef51cfa25213628e6c09701893b4631f8ed09e2313ec78887d4a32b071415c5161913649ec3ea5129a4ae1c8a87fc6450e4522360fd81ed111942c632b8724a0ab025c05f50238b261c1280fc6e50e71122636f889f113a4ac440e88810912179c7d2c4bb0e09217e27b83d110bd3e8e14282fc9f4316d4239881710913e7632b850d0e4922a622288a89f3719d47414f8788b613fc7b4c3d109a93d7628484e89e7b19d42a887389e5f08140e74f278d961c02789c45704ef0f4c26a427584ee09d40424f1188e6204c41a4f0f81f20482782c75d0f6209ca77ec5e70b693b8e22e84e89da30ddc2da4ecb8c7a1c8a762c0e703453af610b82fc9d731b9475ac6750e713ace07080c29d5f08444224eab86d2) (ReplayFast.packedGroup 6 0x4c3632c86a126194f7612a825b01ca02c2754c0d1015539c604b92549bfb39c47368ea9053a37f29edc0cb1bdd4f666fa81371cc14f1e14c8135020d3c1e9e38ef507663c1a9ebc29d2665383e09d81331c1d4f5604780bca7a7022c052533d8b5216bc99e40cd81b603346f753d1878a0e129e7c13f01e2043a9e6c2c918a139c67388e01052e37e2738c299053639c29e5ce8b053237ea9e4c033006239da9e3c3bb076e3bb29e2c0d101b2374a9a2d22f26894f0e01780331c0d4f0600a806901614efe1589394a74b0f049d24f039e063984732856d1cb93c0e9df8eff0ae23c0a9dfc5870aea3c2a9dec0ed1401384e2378e12a77738142378edea773051c08a53b781e6044a086c10d00d64e429cac5a90b5e4e529dac3b927514ece00e80b0a753035c782539d808a01047194f098afa398c9ce8e608afb15f42c385811e1115f6780857d1dfd4e8e9d193a8a763186c26d53af8b5216bc10481ca9f4318fc1bb8fa0a75b396c2c58eeca75716a42d68384a75339742c28e60a74f20f43ae53a58b5616b424c83a284df097c13753a38b12162c77f53a19186231c042539f917a22fc042539d8af239729c8c03727214e6e0a48114a733075c58453978a8a35129cac20703953bee36385b3053d3b6e397851f1db538ee77d8f0b090638ea9c9c1ff03c14e46079809124a94e3e350872485f320ec95a82f8a71b1b4439646558daa19529c5c1450942048a3f4c369070912b63f4882a894f129c25686baa71308040f053878352071a9c2c0e524514e0e1478223060d4e062f2920f0bb94dae372936aa6fb039420953718c9a038c20a52e18c9a10ec9a584149117037c8ee44b78d72222a112c63704460894624449b893612dc571937115b60a94570870b25c22b5c24d8687117a22fc9be84cb099a4afc56a84550d0617d430286fd0de22b7c0428e8d03422b8c1b2831b159a2b2c2a1828325d54dfe08d908ca6fb22f445f9372a5c3126c45e88bf25c22b8c9b88adb26ef13149b9c59d033e068452786031cab1a0c1ad8704949f485404286050e09126e38c8e5515ae126c14486cf117e22f43748a4f0d9e0a2418d92e905ce0c34264877d0575126e9b98ae30e1a395456b851d0d0e2b2c9b88adb0a8e153456c8ad309362b742d08acd0dba0a0c973889d10f2115c56a449b8dd21c642d486490d9a17f44f185c70e02126c103828f26eb071c13c8682a4e31a0c0db9270a6e7395456b92e18dda4b66336936aa4173e1c27f92e09cab11ec45e88bf26e6395432e937524162b8c2b2865f15be17d49bd86e70bba1a0c1768397257d482e72a93730aa22b4c3308adf068a4ae272ace55068a4ddc36b88689cab482c72a8ad908b64dcc1528ae10e1611ec28e8687117a22fc571856525161a0c313864d26f60d3c1aa8ad1060e3e1c566828125b14dde9058e5515b24dcc1528ae10a3a19b42a8834515a64ae45668adf02360e3c22d8491103649ec7c3929715a1482e2f38e5515b2116c9b982a515c21c2c28e86870bea17f49bb8adf15ba1b7c9058ae3159a484c975889f05020a0c3158acb0b6e1b3c18d81b705ce0ae272ad3730a3a22f445f854b0a922b8c5698e5526f6179c2fa8adf136a49bc44e921315994dee38284cb26f31334342d2bf0d071a1430f86829cab1b6c16b82e7159a2b2c08d92e706820a0c72a5377854a2b8431d863d0c8a2b7455785fd04f21a129bac54b0a922b8c3328ad2936b168c4da537395b64db457193718e822b8418f936f8d963a429b6c3451c15482e2d1851d0aa22b4c1c7920aa6d70d1439d53698d963e729b3c1430249222e27883e511154d9622e84ae9dd31d7c7745363864a0ae2788c3df08713bf62a38f5c9c1b0a94570487d9dae1eaa39ec64b0e550a9636582a48c0f17c4706432b8cda3a0a191c84510d90a962878ad115aa0a941ba83770b8a2b72152c64b0e4e143c56882a50a162b641e88ad508ae1c3c279868710fa181c323863f155e2b7419583230e7a2b2c56784d51e220a143aa84bb10de1b5c4f1487d8c961c9c152850b15b213cc56a850f15a222f445f8efd0a3a4d8c56b86e9098a3a3438186ff15c6180c29c8ad31b1a21f42ce4efd87a2115c387868709aa3c4441b8835097618ac77e86e715be2b3495e8283064e2b2a77ec68713c61bfc77e8adca6c3154475c473d8a3a4d8c56b84c526c21ba438183490e794d8e28e85350a662b8c75c8ad2a6c314f4571535f8c5620da9aec5b507f647de3fe8848a23f0e241e391f6854b143c39287290c3e18ec32c865106220c9c56a8ad115ba0ddc2d08aaf0d0e2b2c0dd85bd10822124425862b102e1ef488f82a50976131456b845508e613ec56c935b15c61b6c386886d05062b329adc54b0e7147fe10481ce854b1bfc1529121878e0e2288fc6870dae1b943748ae315ae2b34386845505061d92152c6ff0e060b5c10782a5039e4484236911e8d0f1a1c8ff5357864e1ca2343d35715c2194434353598c9217f42e382b10e094d5e3608ad4a3ff2b743628ad48d0f47fc9828aca85a31a34343868b0d7a363c40e82d109160b5c25d8702a6ab0e3c6bb535384260bda96dc657260947fe3648ad4a0e3084c5574bd98d5a0ae23e2c2890f892f5608d838f20e11f168ff82b90292043a110c25d04b2070411080288cab195496d45fb8f3e)) (q (ReplayFast.packedGroup 6 0x183609a860c847b034c11e40a9819e02a2970c3e325c14f5e0f493d6821304cc08452a58a5e4a92457c0db115d128e0a284a2a81b0824a2842a7840e0a9a09fc13f28194e1e1e393868bb7080c2ed533383d24cca4dac6611369181e3248606a6630814998488d8db22232973c54525cd2216374888491031b64440485d8e222172272c36d09c92b3e24d8acea7ef023c9fb5465828e1df23f4c3bf0fd149361e293aaa4231b549264623877e4842060c623018139f60d48e7c9ce70efc739546384260cd417b54618dd64e02a2fc17302ee3ed2910c28d244110a629d84288bff1b94746437f8bfe0dfaa2ed2030e65516e134861b08594b0e10592c2a8b308140e344a38946048aa2bc8770f7e0b3a256c579095950e61c094390709515602081310ebd514e36685c6a8a3170c0e5544981ca5122a23c0e123b951160a781a2a71b1bf41b2532980360e122e6c1c9004e17327b6c61f0c5e09521b5c17b1ed909761b583808217097408552d5a8862d8c5a5850316d1492637484b8a4731c9c28d409fa08a05b47b6409d813e027431c5221851600a28e6c027039142f633783d50c9a18e2845cc4902b600a283ac28705aa4b5417b44ad876611ac1f88379895a0de23e5c7190f953f0e32688971f77038454e450f879e0fea258c6cb0a1d12be35186ab0e0511a625886e908d212ba6a6cfbb1a9a14ec6c24fbb8a8214dc6aa4fb18ca24e327b0c4ed09de11742b1441185120c6c8fc41938bea1c120c8d447081d01f60c88f610326510c5b18b7100fa13cc8e0841109de055427991c11f62066439092390a3a1b942ab8adb167e488496c8b1c882323dc2084fb191ee13a4208c6a30d56118c208814d0e051046947927327ea104203ec19116e247042798f6128862d8c0c9807c91e70c5c58e407d8dd21174274855309de1c5c47992e11f6212d40a081a300fa038c208c4111f67492420a4fb19f6601f40718fb09f67068c04083a10b563ec4048922902be196c0808e21081d3ec620884150ca61fa2479c6e908ba13bc38b88f711e6056c0ae9453096a3ec420784190cb6507a7d8d2551c420da435d828f00513d86a218b630f0b2dc41ec91c08327053c0d184f316e24dc48e04191a88613cc83a85030a022da459a83d90322053c99441918af641d4281908b28862da42798501166a51140c88b7f07b214c422e84e90aa62d14277937103460534094815501ee0664a288ae1239a0d0c7e18f611f66064c1a6835301d61e147dd8fb111460a640fb92e721795136a268192a8a30f6422e84e90aa651445a2545382824ca20c8d0750a06422ca218b6909e6140459a83d908ba13a42a98b4509de0554a22819116fd4ca69b881a2832314c40cc932911421e0c0c8945181762b82994c53125ce2c3a845d0750a0651145bf853128862da42808b3507b213cc9948b5f097a51449b881a3028248e48455451a0ea140c5af811b161d511627990750a06510c5b48501166a0f640cc944f26525114a28505581be4152a28c50316be12f4587811b264641f419e8ae0a88b513c5af852b065e0d145878b2315c21b8c08d8711250a206c41191eb0f0a21740ca8155017613b42ab8b44a0eb510c2798b530a0a2d2c59483d9288a2c0ca2793291692046c705834d0af61c849919074a89f11742aa84e8a89b1e0c4505239a472158a07bc147021e1df407b84eea5c30084012846302be13ba91cc64d0cde4b84207836924720e8c30387e89f8702ec1a18fc2a897038ca24c0912451510ea2184f509f22d4a8e0cb4d0a0e2cba7e9cfd3238e107c8e054478cb648a420c54458e822d52a21cb7109fa2d329a3c12b268d51063b0882b098148f621f8eab283a48f4339843ca87f020c03f84cea6933b5ca0b410182024d22a1ec3f72877022406480a6a873194c2e34243848618e21c8c41d072150de01983b30ec150d61e0808481eb1bd437d80f48fef1fdc0324a898b1e138454483450abd50ce04580d510d65062a18c29b05c509763bb87cf05c5094e129862704b950be0a793f4a85b138428a44ad895a12fa2edc5db03c150ae1e38384a8530f0c1d1542781c61024058542182865082a12c0e30161508e3f78395284311ec092541f81c648a2a0ec369077e0e02a0dc3c5099d506606a83f3014d505e04580a687230eb41c854158bfa192433e54138836112aa08c3c1073d503e04780dd016150360788122a8170824916540981e64fa2a03c00f002e0212a02c00d002a0212a01c0f5021d50061d6841d08954d1676b9344a7ff4d349f753fd90ee213c94052438222490c07a42a7854e072a159c11105520acc35d4a4d83e600c409c80d91499127e099849e8127024c04a8638a7f712749fc529b89864a6c17153878b860e0a2e6c3c70b9907f60fe9386815302241f980a8a7f3051498953f781ba48a29fac03501c602127cdc7e50fe134ce2ac8f9a9a3f4fd468f4d278c924a2a68fcd331a4e140c2828d1ea7eb348469941dd83ba4fcc9fa850716594fd65a593f389fa13fc594460d81da0a6c083423d845e02a211ac2350c1a08f29f8c58f03454fbe0a2849d02454fb603e807b070a009c0e552cb81da04dc2368109259612fa9f5c0f91d354fa60a5810ea41301f490453e7841e081c2e353e5886a41529f1c64d082d4f861df843524214f7e01983b50ec1) (ReplayFast.packedGroup 6 0x1b1415f54d78db253e299dc54726754c2e32694d69da31b1476842a78c824c2a0d6c1ad054d29fe320930b037629faaacc64d0cf9555e31f850eaa4f0a1ca938aaca4cb085c9328aac90471d5c41154d5a54a4adc3ed5071842e41c224ac6eb29a90f5e20a8419092a0f5ca159296aaab115c27e84daaaa7085ca508aaca5571914955555196be141c595554f86262fba2e3ce7d0b8d5536336947ca6af08141b246d38da64d5a17ec287066605ac17e45cb8ca2172a287c3770a1d0e6e193839aa40f0f3c903450f888a143a69ec5011a79136e19984da955b0a1c556432b8a9e0caaaa5c21705ed0da61b48382aa9319bc21d545f8cca517aaa3c6430c7a2cc2aa2c04300820b52a5fc643297d54fe2d0863f2a7d550e3278d8caa830f7c2a484f0aa7f1c443338217108945868b08732a40754e429c92029edb3db4a3e553d8a16321aa9dc66f252d54e633285390e6554de332853f0e65491e2a4859a84931894316867c847f08fc12486388ddf0d1c1ae45f7a48e0d922f0c66b0bc117762d193410f3d0e662fb86ef0cd60e642ee5535868e0d7a437c5a106ee21baa99c0bb25f953aea758e82aa57085c956549f8cde3f0a9d8c0172a55136e143870f02ae527c26d93b0a8af155c1ef94571d6954c6327867ca55b4ab417b52ab862e4aac956d2ad0e4517c633585f08c2f14dc30b552f9036168443b552d8f6e0a7aa95c06b02214bde19e85a325ed54a60a681a2aa4f075c3eb8d8f059d549622b84551afd548e13f923aaa43008c0af4cb5868232d2a8fc331188554669a681269c93117427895191c914c068f5875126020bdaa8ec85d2a37358c3cf551987b2146a996c211265917c632485f0aa2f075c05d8facaa2b085ca8052f783ae4bda9d8d3b105f9544e388821328bf0f3ca2f498b8406078a30bc333050e1c4422b8157293e137430d8617131622aaa4fc333050e055ca4f551184f23a5a748c6d3064e3a42a87c0912849543614282a2aa170c9c90b550986864422a83c53d22c24c6a32cc6590e55541643c883509a9540e9028840a94b055c3889303293e1f5ca5284dcaa0319a41e7875890e30c5c43890fea9770f4ca5d54ff84f20d82a7ec62f04b153ee3278258a953168ca5454f98cbe4a02a7bc31717b953d6a51888ea6230cdc98854eb8c5a53aaa79d48d0d0153c62aa832aa9df2cbc1bb8b6ca9db192c3924871a55a21c2a75c45d0aaa13c2a74d1c116e1513ea27862d1d0532761bb8c9ca9cf150c6bf54e5a24219eaa71c5391e254bc693d92f0a997532ca6c53978a864e5aa70c26b1d2d480e9018276a9bf537c2a2853d1a9d537e6ca853b1ab5537629c8c7e9f873f0c74b54db82ba056c92a4eb58aae3ad2741c5551d0517c62f8867ea9b31934a4b477f9f8a41fc0b990de8017002c3bf54d787aa104a080c09d0201534e27a94d2a9ab19c42ee4389878a0e22903d2070a1d172e01d80390b95534e2908f12a3bf115c8ef54d1879e52b2a67c3d9082953362838b36a9974fdc21d54c98c621aeaa5cc2870d8252e2a20c3bd288149e61459278a98f488435d54a38d821c2c22a94a2a98b0f7c27654b988aa52e299dc4c50dd24ceaa61c4fd25fd4eee9dd8ee4a9831b9c2ee54bf879e2112a5ec17f1fa952ee3348844a9731b8c6f054b7809601342f254b589fa52ce29d8f1284cb05c40b684d50c360992404c809089552c60768106a95f00bc0198476a947168ca514bbf804a009c5df47bb902e1eea98ad1f7262921be239881710dd52b62d18661108952ae22e86baa6cb151c9b254a98cc21d6298ac4fb2629529e00e810e89b71f5c26d94a58c2e21e2a51c6df10f1528650992a6a93f1c4441a883b10f24ad430c82fca93b0f141c047dd82ae1f728eac38f23aa26d2a4dc039006a094aa4cc15716d14846010802502bd19569088655078e0e02a4bc3d508291b560128168820304040b441c58daa0712918c64d24614f762d193dca92b0f3c1ff545f8c8e2112822cf8d208a063486a50799f2e413c0c690f686d7517c1b59078a8bf05dc0b98fbea0db41b48659043031a3e2a836d45f20da05ec7b554939fb23fcc0c68f5aa92305243be548f843e0a24190830ca8af1aac2784405880a102c31c53dd83ae515a12dd3dd0122096aa46c0e50169522e30f862d081d522637385de9f7b3ef4869817320ed521e0128112a90b0194407844a8b931b342f985e30b8f171c2e483bf06d2194c1c0548382960442a36d46d09d15206330838f23aa4a0225bc225096e0c3aa3fc64d0cde0f5444b843927ee1fa420940b3812202caa3ec27928f7193c3405479842e0a1c0eb82cf04c651de92987c297b31a745ec5475850e055c22d898b253951ce0db946ea4bf0f64326925ea8e309ac341546f8c7a1afc2db52798d720a3493c84f088c7118c1f184e8a8db1ad431c546b8cde152421e54698c9e519e10f8254a7fb4ff486c54638dca1cea944c64f07be4a22a26c6670a8a02eca2687329dfb117477e53fd803e008c0b051cf87a213fc8e75353850a0c4c9a952f78cd24bda94dc5a327f904f609e929aa6a3180c9a8525f8e32497a6b7c5a31add0de61da83788567052415941b18d5a06c28eac53b23a94bae38692ea86e301341b853598d9e4d6208fc073023d17ee37085faa3bf1b148ef5461850e518aa28c67128c1)))) (q (q (q (ReplayFast.packedGroup 6 0x4ac43cf8bed1b661bbc6d54bed8c424c349828bec8ddf16ac2d48daf03aa1aa43508703042e0a1c17786310d6a1afc31e92ad09e61bbc2748e2527f60d1c71682c91d591bbe2d58d9d09fa310a131c1d505de1bbc35086210e4e07546d4821705de16ac2d781e50d6e16a413582792b960ae45f6866303ae098c5f78e6897db16a42d58daf17da540c6554dab868e3a3a6d4c1d50d521a846d2c5e70e01304e59081d7182535ee3708663066251e20eac1d52b6d33462d585af271126fe5aa8b7f0a062dca23ecdcd1baa11bc6dd42af855e4e6a12ac6c52b11078606c8ee883ab09542b386fd0b5616bc10781e10bce188435095c103aa0bb413f92d71b49075635486290c621ad42d485ab0092011c02688b313b22a7c553843b096a28e4538838f1b6e3bdc74a8ded1df238cc1dc81d5019e11f4a2a89bf114a1afc3a14c439af6075c66842558b5616bc10781e104aa0b9c9d78e7b18853696393935098871adc2d485ab1b5236946218ce31946075c7478e69066206ec688924517cd09562f382d70c6616a431086a105ce0d3c1a493af0e4e0954aea8da519c6328c6d58be705061b1c18c8a7eabab0d4437e93a293f7083c35486a113f6570273dc2e7275e1bf431986b70b52188435093a306ae0d6c393830704aa57545f78e7b0b0a39faaeacecf0b0a3b22ae9ce9115f557463d0823aaa070a9ca819352ab9f0394ae6d405245136c66d88afaab9716a42d791c4ab9337341fb8eeca5af18a431092d6ab8f18a431092ce97df4b145f78caca58b571c96252638c66188493155c786320c5c63655898c7a5622735c1f303ee39aaae2c5ab0b5e4e4aae1c20303c1570631486210d0156fe35486a10e0556f61928364ab7707dc06b8272a5a316a42d78039040a4b440e455b98b5616b425083a29a4b140c2828d24ab6f18a4310867a9b632b240dd8b7897df36c40dd8beeab6b0a1418a829e83bf080c0ef43c38b5616b41e142458b5216bc12291c5840a0722738c0f91ce143ce879858b0b124712879d0f30b0a43ba454c8a90d3e26d29adc6e526b556ce30186050109470e8e48fd5083e470a22cc6ed08ba1162220c3df08814106337804d008e4102a5bc6710dd652daad8c3c1087156be2fa94c0a3c319148f0540b8072502aad6c201249d1166024804d0971002e22c800aab571e7c59044958d9a17cc24a559d86764c6c8f68ebca89b0d0ca265599816202d43278092a86b0134a1a55578a02555aa3bd2a328ee09a270dc2871c3549ae33481d724d546360a19312a01f4634807846f233541061ea843a84cf05b4820426184ce185413055958cc6098aac8c33529714aee05e91dd2575549e0b68fc6888319d422054c9ab3a227aa63c2850d864ab2a55c11b20e93d7e36f8f5e87cb1b3c38b863107ca531aa2dc717299213c290ec6d90e65476e37095269bc34d4c8f694f89427115c90e4697842e4a9c50991da8c171a54344868f0d2e3782200c2172b310ff6200860b07f94ea631582a6a52f18fc35f84ff0e45098e1988aad03ae284c131428f84120722111c28f04460c3a8cac093015d1f1636787c49ebf1984935432185323d7a0e2c321291e0a240e294912329486604880288cb31c5ca5545df865219622e3c33b2b29149e28f8526892b1bac33884950b8e177a8c5d00d08e2462a8efc5a123bd1e061ea843889bb19a405d852f28b510a63888428889319b494b44298a76055c1e995910fb220dc2149302833714bc19b815707a61e040cd87d9106e56aa214c69909b9066e0cd80bb0cd20f4c19b82170e22494c401959b254e09a421481eb08924ea23c0c15707a648643c0927b23d656ae26e86991d7908961828224ab5319ac9c04f6d8c563db2ac1c0bb296614ecac143c387860e82acdc5a12b35548e1ec864d28fa1a04a918412a3ef18fc768850123ed08ae3889514834f07c411581a7037906ae0d58226ab4f1934ad2c3d90a12103aad1c637081d56863378438ab3f140459a559d8c563b42acdc6411d5d51ae1ef946aa3ef47dc2875599866e0beaacbc53b2b1d56562a28732a4e3058c0a8821f04b1478610891e09edb09e49388f6cab2711bc8045591842e52eaac7c99509fa44a28efc3770c7e14048ef46178dc6185aa3fc43b1f763a5a68acd1522114c26a88947ea40f1c3433283cf108a1f6444f930905ed477e22292068bdb0f4427d84570c7e0ddc38685a12af21f548ef8837106a18ac3fd884510263b441ff83fb0cbe11dc0fa83bb01aa04dc2f6531586ee4c5415f558d88aa12f4410c711050e046c37188209c37046c70d51d58dbe4752ac5c5371f0d56262838ed113c21c8aab0c51d2ac1561e1ec84f0ab0b19e431c5583906e200c97e4479805e00cc23c545d8cda4d6a43dc53528ba21eaac0cd1323be33daabfc58f0b264dcaa9ac2e72a6955f613c957b8bfa1a0a858c445079e42c29d3c66d17d117b69d385ecaaf31f549af82beaaef10e4abac3c1074553ee13c94fa97d319245f45573867e480aab8c2830d9221daab7c64b0c9a33daab6c1ff035e493aab5c8030859469e8d387e9234955a609281210dd24d32ab3c64b2acb1b2c392556384965122ab0c4bb0b39557e1ea840eaabb0364226552da5820c640dd952d111d556e3268680aa6f0f4442252318e2e48c208fc06b023d53e636d9536857f) (ReplayFast.packedGroup 6 0x373405281070eea000c3ca8270814b069475885a90b5e0a5414d82991cee3b0412781cc800f000471880eb00823bb40d28eb1026a041401785a90b5e03540018107052a0a6c73b8245275e07347518f0704523c12001c0eb00823bb40d28eb1026a00bc2d585ad0ee21dd43bd876107523c1c1d68eeb074611ec08e82c903be3a4a000ceed034a3ac409a8105005e01246058da50f9a1dd46d880031bd600fc3ad8793014a39dc14d860d020e391c0748007037a09bc6e6822f1d46000416f426f8b5e16b401a9218814b3bb46d8802f181606947588135000637ac01f875b1dae36943ba8049020a18a42d486210b5e16b401c824504de0a5408380e9000a03b40148e47012237340528229051e19fa137c1a5020a0914751803f1d6204d401785a90b5e0b040e68e93045209ba001ceed1b6236943ba8c0b009206947588135005e16a42d78ddf1d46000c73b80391ce2391c0768107052a0a6416093af039a3b047498ef50452093c3cc8dcd1dae2ec2001cda50eea377c7518eed1b62302c02481a51d6204d4017829b0c1a041c7238003000e39c43ad80350f26373411781bc9bbf06947588105048a39dc30694471c8d36c606380cf01aa37ac9ea8dcc9b4b3bb43ca8da504e3036c1388ea31b5757147494da5805e3bb460581a51d6204d43b080431d26069475885a91b4a0b0473b829b1189369608286b70b561a8491382bc98170ea41dc83ad1b623bba5d8c08b01a602924ebc5a90b5e0a3c19293ae83b30fdc05541a5ab8207640d28deb02f2369216ec0ed13ad06960d2879319a23a4c138922f008e302c73b835b1cb604cc16e8035011e49540748bb11d820a7408342dd99a23a4c0d2879304e2302c73b8dcd05ba0d547604c0b808e082c0d28ed70b5216bc01c939503924cc414a82291b9a4d149e9812b1c8e39c471842dd84664f5a138ceed0b5216bc06d80cf01aa3a8c6f58dcd17624cc46058ec11cee08a49eb41a599a200bc7498043034a38c409582dd04e21d6c77680db01b2076475142719bbe3bb20d2c1a51dbe09c41a78ea284e3069476f827101ae37b2138ce9303d636ac3d582709bdb0d4472d4dab82863a4c021802f1b563a8c0f5825f1bd6048400e80bd018e037c72d8eed02661d6c6efc3b91e0e1bf47774dab834a36961a78ede834b0cbc0d28da5068604326d2c6a90c521cea0d2ce930f56069475181eb1dda036c13841a58f0e0d6c72d81331dda03640d242dd80b607ac16e8ea28f8f11ec2d585ad0902121c77795751dd51e6602181ef0eb50b763c381a503b30d6c72d41a583324eb40ce40019c0e571474986b70b561a8416b8001048a075c73b82bd05362bda065c0e70c421a849a883590e4d00060658dab1bbe000472d80e7028e3692000c0cb1b56377c16e81ed008616a42d782e10f8e1f343cc81d9000206943b08e7701a24cc46e64ddf827204bc72d8e311b6f03c472c4dab81960b246d4d3cf1c61369677682d70d6e16a42d786a11b520a546d280d5019e37346f5933117620ae216ec2d70d521a8438082d701960b7471882c900c2017435486290c621a84381814b1dda36a41d682951dd636941e193a51cbd0b761d486a90d4236aa065c2d70d521a8412282dd059238c406583a91b571c0cadc8eed075a3baa065c2d7048a36ac72d80cb1c0e39dc14d8135278607b4021924a8197032c0688deb1b9a36ce04780c7017936c6adc8eea9b570b5c12282dd058a0d4c76f42458d6e1a8412282bb26790b76703813503da39dc0d2829b03b21e643e382dc9b5307b499e8e77034a07643cc87c71b56396c6d48db11c0e04d416e4db1a67a39dc6d58e5b1b5207b40d281d90f321f1c7148e31025e0b7a6d5c1391cee06940f681d90f321f1c1704da9852a4cf473b829706b23b026d2ceed03da010c16f87c70f9a1e640ec8001034a1d8473b8f07075a00e4102922d1dd5302e04793849763023c05749d78266041a0eac2332665043657181d5067a04320eac5a919d207549868bb10c8236a4ae0826b0c421a84393930506220c7c4eb8c5d19760a9c1098a5a83ab57046d581d518ba0c6c6058cba99db1aa435087010e06052cad94c0b821a0cdc60541d5981657046768279176208446d5831104d616a467481d50d521a840dd82370f3a1fb46d2946e93b3104c28d410d821a57024ebc5a919d24c341938bb103763172086c10d1b560d641a58e5713ae27640ea86a90d421c04381820d04fe3b844b1858b19c536ae4eb89d903aa1aa435b85a90b5e1a843808703041a180c13c827f010a07240a582b91bfa317268bc6310c424df42099405015d32b601b85af0b5a025c07980289887055c29284f92529304e1438bef84264ab25f6c14b280e4fa2377cafb16fe0c545924263a58a345caa78cac821b043457141e59c7e38541648e40821b16ac2d781e503aa098c5f68bef18260d9435b8633061a3a2c74281d51d0e18846218259021a1bba621d44b159208c46e24c138b5216bc18d831d039a36c47344bef83ae16ac5be4bed84c616ac5f681d716f92fb62d585af03ca18cc35b8e8f06960d4c18694471bbe392c0ea86a90d421c0c9f581731c3d098e13185ab0b5e07946098daa8ddf1adc319830d03aa1a8457d925d12224e42086c295021a4f2a131cda9050e0bbc2d585af03ca098c188954b0fb2)) (q (ReplayFast.packedGroup 6 0x1b3c57386cb16462c5c3668b1f02062c6411481bb06320cb40a885f50c0647fc59083a5071e44320a8c68311a2233c13e827f039e258c5678705069e5422082c6bd0d9e2b9c3658b23162e1b3458f81031632234446786a30cde51f455a8105163615248f8954126e655fc42986f726f1041618c920b09fa2c4c960953b1122179c9d4410391a2233c2628103162a15349b94103898a18f446888cf26e6151c58d9597296a0c4418c88371eda2ad2066c8d1119e14742a193771631032e28d95870a29016602c91bb083e46da02cc425084246ca003c0cb00b2031c0668151020a077c00083750d6a18cc35b8621000e503c081952906a20d5cad2830702c50546063800106ea18c435a8621081e4c94a078151261a13bc0ee8f01019e37c2082c0cb0d521a8408285930e050de635486290e720434000837527761cc47098f0a820b032c06381a30196053cadf40cd8196016406386b70d420414066801d24524ee49b180590196041406680c7003a02c431485a90b5e4cc4aad40cd828e1adc2d485af0d42001c08880cd26620d6415c410581960164082800703bf0d6c066c0cd1bc6033c7524105a77e032c02c80c70c6600741ab835b13f1032e02c805d1cba033c6d98dda800f00d42d785ad000d0166065805901a6035402e8e5d1d4a0d6cadf40cb80b203540698ea5019237bc023805d1cba053c3148621019619ea02ccdbd00b2374408281df0b5616b41bc83c1098a0e8a1bcc6a90d6a16ac2d684b3285227c20efc0c71ba6033c6dc93e506f236fa082c0591ba204146ec805d1b8216ac2d6928f074210d40ef4379818e05fc6dc84350185041602c8dd100ba370406386a90d6a147408294450965041635486b70d5e16ac350928f06e101666de8059020a0de40c68db886f301744458dc0820b060c6df4059820a00041b38dbd00ba370402c83751bb2374c06d8dc72b8a37143b784ad0ace163c2c88dd708fa37541f8848306f11dbe6dd8dbd00020dd435b86a1029a053c1228dc908fa370c15e829b279912b602e8dc1018e068a082cdbd00ba37042568487090637646ea8591020a077e6dc80cf1ba5041623d805d1b82031c31886b5020a374c1e180db09de371c0ef855e895b00041b38dbd06ea18c431084131ba6033c6dc81051b7e12b40c18dd8895b036c6e395c51b8a01746e08dbd00b2031c00083c31bae12b41f88dd50b220d6c6e4857f059233021e1c14727e101769e28db30785016e02e805b107a17aa3a1c0d703391cee1d687608e4b0ec43b0467fa6921d6a2b4ccd108fd145e5a48b51071e2ce2269c3af1dd111fe02280431d290f0e06c93da85bf15e496542c18282068a0efc6a90c520d4c39d40039bfa231a000c0010c521884001867a834b115423b411d98c2320c18b8b9681ef147c053cd431db5029671d80a508fe120471940a59df2121c71b40038b5216b4a15400181ee000c72380012812381a001c0a71bd603dc00180a50b2205b472d40a5814a029e07b8003014e38c408e8ef30b22069208ec1df1de2011c0008e07195a391c26986210c62103c35a84ef281e572459640a79dda011c0008e0701ee077c77880030ace00dc078811d24aa3bcc043808f1b9a572406a80a70ede203ca008eeb078256e20d2c1a51cb503de0ef80f70b3e000a07bc1df0c4218c42078ef10002381c35080f70e4a07720efc0011c0e4f3c1608e470006077c72d858f1de6060c71842c183be396c00094651c0d093e35486b50143012402684b4800f011c97640038002381c0ef8e5b028e0284003824f09c2391c0d180e301be000c6f5817f1c6109c607181a2849f000470381df1cb6001c31880f683bf000470393cf1c6206960008e0702d605cc72381051bd5028e3908b70800f000470386290c421a840038eef0296077ca7687270cf61a041e4820d1a2e144a003ceed077212ec0d2872f0146000470386a90c5218842d585af0d421cec3408585000e4e4c7498703277e0d4473b93c91cb607a409d80d900ca203c43084510e860f9c38d8d210a2e3bc20efc0a30c62188428a8ef1081e348469141bda94e48a20d2c1a50a2606f40008e070d5218a431886b50c421a840ef95b707861814301868126fa2fb425a8703009248fa0efc0011c0e18c43108e972a764104106937d006e18840e9923f19d906f60d280a10c5218c42d585ad0ab6144c74b953b261650a421d827927ed069605186210d423bc43929442823b03c49f740a381463bc428a86210d421c9c98683270239028e05192d4823b2afc2d48b650b5e2bc40e681bb1ced028e31084f3271d028631886b51de6028477884e90146391c269856b16c5029677981871bd5028e31886b5014213a40008e07014637341e69390814700047038105014618c431080a1082e37ac7788ef30c523bb421e95c90ad2108468d40a19de6000470380a1014a502408e40a58d6e1a8435486b528b6028477980011c0e02942bb8e5a823b15bc7774105808e32b2050c0a11de6000470386a90d6a4f3c71884b30f8e2d62050c0011c0e1aa435a86b70d425024a2d80a11cb602969dc851525b6144a050c0011c0e5024723816b1b51000e0a38037009203c405080df034500060018000800f010c6d54003834a3ac408281f703e63a8c1228e7680033bb40d28eb1026a000471880eb000e) (ReplayFast.packedGroup 6 0x34a6d86588073008436a4037801a0214961820d0e0100d632485fd28a50046250938b004a0e8a006c8bd00ea0044006924f0d9e0b9c31a86ad0e021acc01c800d006e0b9c15b8311006a179c48088c900771e7c6b18aac806b233c116800c80271b0c18a952a801f18dc209400d8652004c327864d0c3e00ec2e28935001a0c8c0398071002201d403b924f0d660cb49b58981155625349668a1f00562a92006c329064601c401a800d002200e401d80750f4e1714009861f0c9a003c4d589a7129e245c4ce898f0bfe4dac35f924f1306261c35980bd13224aac2828998801f0ca4009861f006a00e43d38323001e019c555894726d60c4c4fa40678646019c18c892326d62532007c3290026193401d85c5006a00e43d3801100ea493c359800f13a6254c48e89c913622734015c70b0422198c1f5400f80ea004492786b30076171401a80390f4e0ca4007897b128e2a5c55081d70e11003e14180750022493c35983290026187c01d85c5006a00e43d383230e16003c4a6891310a624f49b581d70bae43e42d99136801f01d4008924f0652004c30f803b0b8a0c8c0398071006a00e403b800f259a1f4c4b8936b03ae27ac79c90f9045e172a007c0750022493c3598323007206ec87c800f1302075c552400f807201d4008924f037643e402180351e6200ec88580371fea1b0c141807300e200ac007800d1c1602f40908f9f1bee415c06482d706a204ac53f952d21660edc0f785831dd121fe18c8851837637da194c32926dd20e641c85850b123fb241cd0270b163fba194c3270651172e10b959486530c4419488390dca1b2c4d185cb11f6230c46788b7050a19040dd8851240a4d4c1978e0a90730c8c4864801aaae4964a6947a183ae3d7a02cc0591f963f3c20e8fc8882f192c336867c8647105c19147598cde15247884417882e1e8445b441790021d6410885cb0e1a00d401d88fb11aa23842d08641082e4c2c47688db297620dca7184f31bd11d6640082110cce172c386807300e200d401c803b00ea01dc32388fb11c23a442d083772742479c0dd88411e6a1d641f4911c900301cc038807500ee4e7a3d0c2790f410c8e19189068f430ca4a4d479987ee455230ec6cb0e4d0fbe365930e86470c8c47043eb8632190c2d081bb07de479c1f592c1112237cc3cc884487d70fac1fc95d10c390fbe18c86431082212c3f687590f42223c11d83ef25811e661f6823a8ee719acad7432386462322304c6c10a72563a191c3230e82249c19f8609119e0a1c10b86c10e36004c31d864f00ce4ab4283879880cf00dc01c831100ce27ca304c035007221fc1168741064601d4008924f0e3601cc007803b0b8a004c32681210c1224f43e98a851422267499d850705062994a7a92c08c131c6c009864d0e820c8c36e86c10e1a16843b98609141a263c18c933b050606ec502932710011dce1918741124e199c36e872f0e1a141c1bb89330ee624fc41c493386ee141c03a8011249e1b0401d933b126a0a0c49f893310a611540eb929b10de120c830493580ea01cc03880772741249e360871b007625b42e280132b4e25c431d864f12ba0ddc4898507127e27844a7822d12b11e6638d80130c9a2352304c64d0c9e249a191c6090e3601cc038803b00ea01dc19189970b8a004c53b864d0c9e282460989348647182436e871b06460a0c4a780130c9a541c4c7432388ae182436e86c10e361c3401d8799129e199c2e28013133a18ec326864f0b42263c48b83d104220c8a3ccc4570d821e6427e92c108ae01d4008924f0dba1b0438d870d006e00ec2e280130c7619343278723124e244c429893d06ee0cfc0eb93dd05323ffa3ccc0750022493c36e870d111e4af43cc87d3807617143598a908c131b743608037007218d4173828105120adc188832519c2279c4898923126a1f4c10b84570c124ab24f3c0750022493c360870d0c8a1c8c4f0888f13ce115c35992bd1641338627e88ec99830a0c3cc4cad89fa1b0432191290fa9304e1bb8507127d302e0af8f6097df1b3c5f6c2e70e012cb622b920293c30cd418b8c12927f4b044f091e6918f074435948938dce17d437f48538d6624fa20bc657006a00ec1ec850d082d202629a920a8f8f3bec8f347998b4233823bdc643239d1dc60c3817f20a11dbe7cc81831ecd1ce62c687388e63424498b904689af055c17cc2f909ad1b4630b811b05a11abe3228bee8bbb1b147d045cb8da2172a2e0c53d0a8a28a2256d43b083e20221b4c3bf06d1026e04d80c489131704306447d819e50da210d32b0d9e500a0efc74116490416120923a819b033458e8105164a1b2c0a8c741164504160668b1d0d9e2b9c35e869d0cda3a3457e851d159e0a0c0828b1b0aaa2c64371811b0d961b345918b17163e1c2c22a952f2509041638784d10d9e2b9c14180cd163a1af458b84f508ae1b2c59185150d9a2c7c31e8105065a2ad40dd83192af2563c8888b13162a47fca9d41058c9e09e46b3867d1642179c081c6e10bb9033606686cb1645033634e80cd164a3cf458a86cf15ce2c5c08184fd29661d5444992c12a9a2ad2081d45d163503360a88ab504f21a0c35e86cf15ce1b2c5918b170d9a2c7c0818b19019a041458a8151156a09e43278d6716420e3c22a86db0df2122498d8ace82a303340828b150d7a))) (q (q (ReplayFast.packedGroup 6 0x168c0eb833f0f3e535c44385e705421c1417389a488eb00cc01784bb098a11d422a8a6a890b23fc3dd88bb0b76285a150c38b006200bc363828310da0a8424282d714d6131423445bb818219344bc881314fa22644588aa90db21474019800126360d0c44f85bb14620f5474b953b0cde3eec2f38d6e8b7718ac53e870f006200cc20d83d30aca566c9798945134a09e436386830bce16ea458d3610a9e28c453586df13b6520244cc8990bfe2aa244cc8b1113229ac2628990913325e444c889f25620d0c4e881d70f3e251c2f3953b1461204e4c68aa91dfa29ac44c834310261524518894713b7075c4e84813913a204c44f862b006200cc0178f5d14a61a8c22986ab0d8a11d473c85ba931b152c2ff48bb91fe00cc017863d0d7e26c4420884923b2205c46988df131a22ec25d84c508ea114c22a8a5f1eba152c28e89e6917718f435f89b11092205c4ed884123b223fc2ca851d13c23bf42a589e71176226448549e792ce29bc36c931a93c3263447549db931a1424475498d89fa278240ac031005e0c54a8647bb93ce23ac4f389eb0f760fbc40a88c12a1623e240ac8df07a200b401984fb0d92278440a87fb07fe191c45a47bb896200c40178a07141e483490b950b09e60c4418f898d13fe276c14287ba93d727ac4f3802d006223ac46788de93d712c446949e78a16559a3ddc4570d9252bc3dd82a293c3115ca5749d390261edca578699054527360168033292927261768704846b538411a49b1806200cc4d5c6bf0b7921ae06981eb10d62ec24d3d1bf07e63d3a006c00d19d9268e00689fa93430034ad943e5801a0f924cec00d286912de00684b6844b00341124685801a1a124cdc00d24f12666006925e932f00349104993801a422a4c8c00d26e5263e0068a4e930f00349bd4983801a29a213ac00d04e92606006899292c700344b1497b801a380a232c00d08c925c600692be92db00348e943dd801a0f724aec00d189100a60068028810b003404249598cce21ea3ccc9590f32456c1f991568f330fe43cc49599e863d041f88f3e92a71ab4381428f950229b451a88d515450886367834d06a60d44a3291f9112e0adc356828b051a4b7c380814f0412180c2fe828f0c9e0884a02815e8443003403480e3242208824a7c1d7128d253635f8eca928f3d7c93a94f8927b13142ca49358b421b1c14188768d631ad435586b10d465462499c3331c35249e3179522924714acac646d5808a1b5248ec70f1425245e19e92f8922719144f043eb8e160faa009c2850025243618a94c6920f1c2c8f04697866e1a5a293c5670a4d240609c819c91f71b04acb487b8db621ea476c6c12aa91f4e33787d288fb00fc23e48e18d8656d22e3c6650b8d236e281959e91ab19848ea48cf8c7e4c52464c5372531230e19891da820f04ac08348bd81da4f1a008c3c1002122de07080bc8883155c22048978d9e49723e5c6cf0f950ae636782b885771b3c15d44598aaa11620a4c14902961c12438c279063a51a2132c16f04c921be388947490a71b144374805866e529204ec09d24690f5e32683d68fa70f54a65475d8e1652fa39dc70d28bd1ca638b946c8e1300341e4820d1c05041e07581068dab036439d45e38a622c722efc31915f513de22d849125fa200c40f4383801a536c71241c5808e01340e2843f0706157c1ef9548870707141c191f311dd0e0e47b83830bbe13dc27a8a028bbf006c1c1806f070207148f9806b00d2011c02481a3079a4f0446b85e30f82177c85683f31e49177e023804902d614060b68f74870741040e2c91111ee1d0429881c50bbe013400d806f0daa28d4332877315461b641c1897d01764c6c44f88031342286c1ec932e870723dc3a085df0daa071454c8a35003601bc3268383143611142808a568dab005c00a86cb2aca1ca4312831f18151406280837723711a760bc818b2095195634e86a30969178e023804921ca3f340b99082838b23dc3a081c487370d0419d89ae838b16a447b85df008e1b54367839b146a14b42f18289038a286c22283cf12fa0d0c05d8fd1100a158c36b8658838b177c03480150ca6533c0e292288bc723dc36a839b146a14b433285df009a006c4fb833b13aa4b9c143889f1136178c8f58aa30b461c2422e875d02aa47ec50d86552a2625223aecebd12f91c2651a804d0092158c536865182360e3c842439b8ca20e6a369c04d00921b4a36ac01900da17f49ba80348da7117437484b48d3f0cec438467f809a012422e92488bbf01ac03481a30ac21b542e0806b00d20064036806f0d3e29cc515867f0eba2a342ef86d3241a1c2449d81c913362a1c0dd91268ebb13f4523470980d601a40268019008e01b403785df0da6483449d81c913362a1c0dd9123083e3e9a34fc04700921a7c8e4858b20f11b565478a831472148433f869f8b0615fc878467f809a011c8e146578faa4d7c76844b3aa763a5c32683d50cde16b42d5800128520dd421d930b26fa4f5221bc00d2a763a5c106866f07aa225c21c8fc301c248b435086b50d52132449684b2886310dc2188638857b1b3c15e4635893a4a4a255c14302420494255934c8baf193470c442184622ec2194c08f28490c8e0069214845b00b433f4077805a03543ae40758ba21a7c21340738cae1b2c38283550e4d01c60a5842080cf) (ReplayFast.packedGroup 6 0x17b65a783ef1586178c3f395671d220a8c5ba8af50b461b6414293530fae4ad448e88a316ca08ec285853116d9178e2f685fd26de0c7c58f936f063e3a44573936f063e2bf43f686c50bda179c9b7831f05462c842d183ef0dc20a0c3d4870d0f364dbc18f83ef156a4dbc18f82a316421ea432f86e10bda179c3f39567054e21048ec8b1b0e66142c2f147a98bda179c3f6936f063e0a8c59083ef0f521ed41538841109a1e7c56747b597862eec37285ff0a964da42aa8eb5177a2ecc5dc90b117691ea614186e10d8a168c387879b88ae1d940818841054e2e122f6d36f063e105c59287fd0fda4dbc18f82a31642168c3f383111d221b6432f879b0bda1ea43628ae705062c6c3868457123a1d9444e87b50e660a7c29a82d71e4e1ba458c47a98db2559c2798b1b08ae480c40c8b1e8bdb1fb43fe936f063e0a8c59086d90fce559c279864b036e1ea42f68d0908ae480c9458cfa8bdb1fb43fe879b26de0c7c1518b210db2192c2d187e72ace13cc0288e9107de207c79386e90bda0a0c0dd8bbb1772247429a889d047517b6362898917e62e4c6338c650422113c29a85ed18c254ec62f481f86aa19f4337881f18ce2cb4630481f83762ad23fec64b0d961fb49b7831f05462c843f38e9107de3e7440f91fd00fe21243fe884b110e0d2443681bb174a075c5c24887a6de0c7c1518b210d96192c3f6881f23fa01fc424884b1d221ff47ce87e70e0a4cac341834b010621b688983771625020e04185b3133d212e65b81d7181d020e80e829b22d501fe32586cb103e47f4ab3850b1d220fbc43281cf010601ec03f82eb131e133c3748f269093192c365881f23fa3e743f3936f0546559c2798051063e0fbc341948d06aa0d641a59225225a43ec85c91471e7644f40fd80d1027216cc1db89ed2669207e3658f9d1d224dbc1f7881f0f520e24382883186aa1a0a40fc68306aa51643828027293920661ff8b14882f4dbc20b88178696382a40accaf0506317a409cc67050632ca405ccbb050631b23fecbf303ae312a3f6d36f063e2c5a3f3d36f063e0cbc70587b98f3a1ee459247bd86862e123ddc34317e51ee61a18ace8f3b0cbc705833b09651e6e9b7831f15f912ce1998b10886f10dc259949e8e7744248af829b20111a3614581c8834306840cf868d1342132c342468d8342067c4d08e5487cb075c331833d042e0a1c64f88aa818b0314061801f00f6493a1f1c1f71dd10b961f183e48407072417293568403493c10082030e010fee3fe83fa8bb32e7418b8c6686db0f1c1b6838484a7082c10382528ba30ae4145924e8b7b03ac9e345bb81b61142261c6130c1e5412247d41907e61762242c14b283511de19c9318885755c444d43278dce17cc366870084673d24119911885474dbc32586e70bea359c1aa8f268477197c90e423592e21a020d2c70f2a6d01460288235062208ec18e831b120a22d446092c10d86223c0d288de8477233411a823b064a241447888c105461ee4315842b11f21d04193423b846a0c441968905116a11dc32282e70d9e00b4018823b0f3a1e6c6f987ed240a2244215872321fe1a342428a590e822912242c6e51c161c0419785fd05ee27a223bc2130422255a193d3a712150a8e3618814846b0c44193831f046a237c46683ef005a00c446086c9034a1e7446988b50c8e084c11d423587de1b2c7ce88c111e223ac46f802d006200cc01784570d9211dc0d288190f3a20d43de94d305460a144ef8235124110ae01880330c7a26aa11cc6e50e050696018802f13a5014647f87bb034a08e454a86cd00a22aa49b086e5146225e424292e50dfe1c0c4d285e705ae274419e842a890b12ec2628a5314d61b7c1c7854124b6207c958926b13a111e632f838f0a7e35da1f0c54302360f842dd4239834a014411c442b85064aca11cc8ff0b4608e49b086e50856179c2fe8a2d0656517453188d514e910ae37288ff08562924195945d25b2298c53a89e9138e1b7c476442b8c9219b433d42398e1600b40188a9b116617f4abe83ff08ea252c51b897f143a191410895010f3651c411c405180a210ac46c44758d9a17f4341837f12e213344e4442b834a23e41ffc5fd1a4d01460d2805111f1015e385845723ca265202ac2d70e09014647f83ff034a159cabe853f0db2014498d92e712a1014629f838f0cbe1b642d1805100ae015444f889d10064ac440e85d10bde1f9c41f880b105611d408d891b12a2084405d873b08a210aa23ac05300ae124424784550985113e19f894e87ff0ff4abe89bb12624cb44b343fd898a1ba44f142a18dd24d920d2c48511fe0a840d2863f136221243fe83ff102e1afc2b3802d006611d41fe89cd11be0144029805708f21304415880d089d11d62798507147628fc26285470b29069635f863f1362212440b81a5137223fc23a86bf0c7e26c44248817034a21048ec8a590cbe16ee2a1921287ff00b401983d109fe0ffa0d2c033005e069223ac63f136221243fe8841109a20c49b086e508ea562ca2e8a2688eb27347af850712c2075c4dc41a58a0e0692150c7bb05421b844e842a18f76274415086c514a50a8631f8031006616f44248817054211d452942a194a618fc01980310b7a21048ec802d119e29f44c68aa90cbe0a8428e9212854325e4386884b0f7a210442691d90c56)) (q (ReplayFast.packedGroup 6 0x42d48829113222e3ccc88a83b703f6010c1f9841d2ab9020e0418aeb0a8a2bea0e9c6fd1061059e80e85b32025018e325936f0cde018c37e92ce80c7018c94640f787de2aea039c6c7050a18fc768837710824d74902861b05ed018e03f85b107de3a448ff864b26de004433794f30836559c99585e30fce0a8c27980510d0209ac1ac834b00e6430c03190b51fd6436c794813503e60a6c06a82e30f9a23143b040738b6247fc2f3831100e603dc0b3911722c60a6c5658af70b962b920b3c58b0e361d2406c813310c21e3c0ce40f7a00a3fdc78c90170b160fcc526901306d24052039cae92a062ada008c07f0b621f9c9b782a32ace13cc028831f1d22192c1f7871307ce004420d81d320823a5ca9d930906aa0d641a5897123fe04a403980011d5a39d472b95c52b7e3b8402e93a508fe07cc1d9844c80e719bc85e9195261650ac0108027044d00e601c85890b1646a201cd0dd0b0a436a008c2a31d224dbc03980110e36559c27980510fce01fc2d883ef23fe1bf41ab834906aa12c44c583110bc614342f38e0b01ee15848d690e12232454c8a2813b01ae16240f880430e922294453875f27be0ebc8d3401187de3a443f385e300fe12c4ab3850d00e6179c008851d0bfe00e207bc16701ee086c5ee852d1791086e2918539179503de07b8bd10a422f9a0b3c6412a06059c07b8ca30a4232120b3c1670a4653720b3c2130e222fdc64b8c7d054a379462a4039a9be14c429282d8802300e400840a7a80a501c0b34039aace1434258936f0072205c2b04039aace1434258864b0d0219b42b0401180fe16c41f78e9100e647fc30195670a1a0f9c3f3936f054613cc028831f0c961c4c008942b0fd2102420193ab004200940138039044e044cae186390a3e19dc053821b2246449c79b909b21fa01141d680d503da08b210dc1f3043645647a2909d22ba01141d680d50459086e0f9821b1e3a3d4c7a8829b01b601141d6924a843707cc11780d304e61eb43d5929f1dae0b8c11e829b01163f92053d10722e645e47a3909f2266453402283ad045e21aa008c07f0b620fbc748807323fe0f9c3f3936f0d961c6c05386e90e064cac28f8011220e45c48b4834b069a453486581f101ae086c7a3822f04e621f4754421ba7ee45e47da858b08fa229c3a44011a6de1f9c74886cb014e1ba4381932b0a3e132403f85b107de01cc8ff86030c0a004410d834d06b244648a981f305360b8c3e687af05ba08bc7a493f5002a507a10dc0730d96029c374870326de1f9c748932b0a3e0044264807f0b620fbc8ff86030c0a086c8738867216e43840f9834b05c643043e687af05ba08bc79693f721e211f47cc42dd923209cc0638084843701fc2d883ef1d2201cc8ff85e72ace14342f187e726de0c7c38d821b22320d2c88081f701ae0b74a8182730f6621843a4858b224d0b7617187c9245e0b740b1909a8437178c3f3936f05460c4474881f305360b8c3e487d1245e1e4c430860d04360bec95a88a30e361d1411d8af68023559c748936f265601fc2d883ef23fe179c2f187e7054613cc028871b1ff2406c81081f306960d348018ff301ae149c17082e32a06262c13990010f5a010c164875f1fc20eac00890248a4f1f4443087490b1640aa28fc51f026a04e480d834d1fe5147e8b49007069a04cc86540a78962559c748936f054617fc03f83ef0a1a178c3f3831f014d109681f81731f090b665f095031935029e18882d9014e03da16cc15702c60d1c8544073aace1434258807f0fce4dbc18f8e9107de105c03982d9084a3c9c38286e90ab6147ca1f85b1039e0d1c16d44258b620bac1a481cf0ac20b6c29294de85b746948d885b322310b6620b95670a1a12c403f85e30fce4dbc1888e9105460fbc07b80a70dd220c479340a7814e0b6411d829f1aa10b6644d91eb157e0a96109935324c2315214fc6650e6653e411d86dd19a903de3888be1187a326c6ce8cdd1aaa084c3208de526a5029e05385271b2901ce20b95670a1a12c403f85b10fce4dbc18f868306aa0d641a580731e4e4f4437480250072156c251829f01ee353214fd0e1210205ac854407f8bda17f420b85e30fce4dbc18882a307de41c403f8ab3155e2b2456286dd155a199c0eb88c30b961f6495a907505ae09ac92992b111463c9ca0a826929ae08ec374866f084a121c5e3407f87de4dbc2f190710fce0c44748807f05ee4d4c136c28715c901fe2f685fd082e178c3f3936f0546559c279805106223a443ec87d72562363c16c807f15ca2b2c57b88c5050e1b740eb88c30b961e7ca6b82d5111a09b41d8812f266901fe1518e9126de0c44ab384f300a2178c2f685fd082e1f6495882d9256a228c3eb87b7006a06dc3f38285053e0b6c586823b00fe2c146f08d27160101fe2fe80350d961a9c584807f0a462c1a14fc687054a2b7c14f8adb04760b5c2948f270dd22b5a16dc7e70fae363c1518e9126de0c44ab384f300a2178c2f685fd082e1f6495882d90dba0a14aa292b5114611dc16d89032af609fc13e83551e4e1c14374896316ba14a45b742db83ae230c2e5879f29ae223416d826d0f350b665888b7d121e2b8c57d86e10cc6075c46185cb04da1e7c94082d905b61e6e1d893348bdb178c3f38e9105460fbc56185ed16f22dd457a841726a62c2c56e85e72a35) (ReplayFast.packedGroup 6 0x3a44591411985122bf435682810d4a1c2c08c8b1d05ce4bcc58b870116321b042f385f508aa2c840818ace82330a240ef828904022c5457e8403052a0a0420e85f5274e2b3c2f38b21163e19a405d85fb126e4acc3cf81d70c7a1afc08c81f7109e215c17188430eae1f242db82690f26069a100c28915fa1ab46998b190236100c14582810d4a2b3c20e82010d66179c2fd8b20866b075c2a0838f0669107635686a517d90cc6587833115c1105e58787411621100e3ce828915fa0cf456743ef91a20c5c48443b7926a226a1d2c4c512710da61a1833b159d0cd605d8669254651dc3e1861b2ad50c7e318862908750bee2e191cd270d0b860a784ce85bb05b43b842db88aa208216cc5e70bb90afe0dd823714820afa167c4550dc64b7208bc1170f8205ac0b98f82854b0a141438c5c8547038404242938abe157433a946284672c740ab8b62834b06941198d8b0a6e3652139c273218e161486242738b1616248ba40d181a23c6c06c8f1481a303540688fec84db170c8ff41b38366089c00e8292847b073c8ff82eb0e0908ce29e94e68373406c8c29119046606e2116c5350a722cea041c313010508ae2c58589238d086e1738bd9056e01c496f41e1a31e4044237919c83730a7455841a58a6214ac2928d8481ef03dc688951f19c503de65a8339066a301a03fc07f232e15dc867407f8ae6162c86a40738dba0b3a031c2d110090046151807300220fbc9b783110fce178c03f80630d96192c748821b01ee020c55b40f7834a0c445ca8c77189a31d463d946123da03da0d2c6e51c160d2438140f7847614b42948c6f18e608ac90040738436018c03f85e30fce4dbc1888e9105461b2c03980f7034a0d2438287030bce1b5c37286e92ba6078462b8c5918a6197c29481b90e6507861888e9128c21f6495a862b11463b44579823d1d22322a0d2c5e301ee01cc10d806300fe1f9cab3936f1d220a8c3658e0b03c21c1438186e92ba62bdc2f383111d2206e411d81a518ae14a462941a58cbe179c109863f0b420c4474894610fb218ac0d28ed1045a179c18881b9047b14c411d41e19c1603dc039807f0c7e086c2d085e30fce4dbc1888e910c960a8c16b8355047a09b40f0867d0cde09cc62e88c317fd09ce1098273189e14b4903427384261c44461946117ea53443ec426d8622315c65194610cbe08ac3ec951318fd08f6109871106223164655822b28c2320415287d883c3179c9b783571c1603dc039806300fe178c3f383111d222bec0dc823b0aee15bc86e41b99d22227c44d862b23d63b44a308c5081ef01cc2f1936f06223a4415183ef17422e4407b82d711862e0207bc3ef00e63a440318b9105462e84370821b173e01fc3f386cb0e0a1c0c2f386e50dd22e8c5cd865f0a521ccc44f862b1da22e62039c06300fe16842f187110fce4dbc18883ef0d960a14363808301ee06e403983490e0a1c0c2f386d71da221049028765110611545c54073837201fc07b837726de086c00883110fce178c03180830b62192c1f780730cde53948d18ac1097a2af2039c1b900fe03dc1bb936f06221f9c2f180630106086c00885b12ace13cc15183ef03c21c142f38603224201cc1d291a30b0a46845f18bdb071e2f2a0f0c07f01ee0ddc9b783110fce178c0318083043600442d8956709e60fbc1ab823d0bce44840f0807321ae468c2c3893a847b20c49b741e180fe16c474883ef05d6073c9b7835506ae0bb407b837706221f9c2f1806301060044151956709e601442f39121134201cc0f090d72346454488980c7077204ec0f88f04837301fc07b83770002559c9b7821b0022144c18887e70bc6018c04185b1054613cc028864b07de1b2c37486590dfe1c0c88f81ad0bce0d5c1a483550456435c8d1911300e607848a8813b03724ed207bd36f06221f9c2f1807f00c6020c07b422b86aa363210dc06300fe178c3f3956709e64dbc1888e910c960a8c1f7850b043608ac5588abb050a16843888ac5157e22e455986e108ae068448e8853106a55843ea422b8e22084c041822b0fb209b417b422b854a2bb43158ed10bce4a2c575421b80c6004403f85e30fce4dbc18883ef156e09cc041c2852a064d4c2f387d90fae1c1431587b705ae1f1a031c08300fe3a442f382a300c6178c10d822b047a09ca152c641079e52b4acd8bfa84e73a440088ae8847b2bac57b83cf0c82084c38894a910823b44576422daa7a3252115c0830bce0fbc748807f0022018c2d085e3172a2e5c31f8b991da221041158b808437020c2f3807f0fce178ca81806300220a8c1f7821b0fb22adc31587110c7e3b445e28b8917ae0f3c10b94ac84371f9c2f1828526de0c441f7907105ed0786a818045008624ac4a089290cc2175442788431da224ba0e9c531272d020e1f7936f1d22559c3f3807f0022074c03185b10712105c79386e90d0609fc13e834b039e020c285858d12c60b6c2e08d4c8107559c00880630d0601fc2d88e9107de09f40e782a3244a4dbc1a583590fce074c79386e9082e0e2499584f300a2086c1d481e10106158c16d41e1a23643ec85a91051fee445c0fd80430266162c0f0421baace0044031868300fe16c474883ef04fa073c151922526de52341a583590fce074c79386e9082e0e2499584f300a20e9426781290ac60b6c041911b21f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x131c374871300220cb44588311118609243a091c12a8e2bcc56d888d16390926327867d0cde19741248d670a361c1c57088c116e11c4e06086cd0b8a48ac389949c91832c8c4608b449187004419680ad11620c442f385fd118623363a088c5965e09545b648c380222dc400885fd0bce51f433788ba9183085c19c870d118208ec44d91eb110631e48ef8ca4918334ec8ef8dac8e0f1474771870691772cd45bb91f7168911de0088b5288471d045a64403a3da11da12bc6af11724ab2056c6e9015a1b3c17387010bfa0c9412b864d1ace3a5c45880c109920c4419889a10d0218b4211832f08060d8c525836d2521108e386874115822c745848b6f167e2b6c32282130dba108a056c68300220cb412b88b1099202b4198c74111ed095e00884c906620c94484825686631ba4008832d0d9e0b9c38085fd0c9a359c74b88b10e1a0c445638b4516462ddc5bd82130c821b645708331161e108e0eb842328c122d65aa88a595922bec59b8c1316f112e606086cd0c9222949f384b891632d54188801111620c6c18e8b7f137e22d232cc62d29164a4428a836305fe196245acac915f643fc448862b0d06179c2fe82a716f122c600889bf0dd20c4445588b10d9e0b9c19288b50e0122e631e8ac2916b17d42f38b5515922df487f889125622b8c3cf8b10916322ac008831111620cb2459c01f2a4122c63278011137e13245aa8911164a22c459b82578d0602b632785fd134202b4a3e90e30c5e4fb412b48b19ace2df42d186c10e16190c3918889116219f43378ae32a2a2d1a458c5e70bfa09545bc48ab80222dfa453d5811a15229601a86cd0b8a0aac91948998bfa4ca44d0488d8672004a443c63d002521f60a2841c90db41e4436908d02e63f520c3c1871f1d1b5e1b383ab072910963f7839485bb0b747c8904902fe424a16ec2dd1efe05cc81c42dd82da05ac7b8400985ba002421281770dad0be60ab82f890df2d1c2988b3e901711748fd45258a4a2dcc29e8b628a4b14942988b6a895b0eb4256436b86d641120ecc0d503b102ae06980aa85bb055416e448f826a123a152c2a5101520c629d95328a5b038c418409181fe024218fc31f0a590bee10482fa8f0319bc3c042a1898a0a82330c33d28ed01d63308074895b0354256430186020d8a436c17702f63dd2433c49323f61582300c867185a30bc27c8c2a89731b34300870088bf4f443f4845f097114b631886290879148e38c92fa8a43537c2908b470a462cf2290c5210a5a2daa435c2c7058a4192433c86709ea140c61d4867986e13f46204849909247247aa83f3237908b66a6822d167a14fc5ab48618b5a16ac31886292aed21264248f4d07e23d4a424c3f707f246ea0e7c2050d1a073a085c10b20511ebe42487af02e205dc81e4849a12e413c0c190f690634ecc72c481f85ce0d9240cc02107090be622b82f883bf077c58046cb80023ba436583ab1ded0cd619a835e821745dc0859124866b558c1b14303867a0cd2048c0910606057a40bccc70176301a402c13f08391ff61ec927e8fdb0f24380419d8b1606723b8c2e7057108be3b887ed02da08ba3f6cf8102d63dca3f3c1ed22751f761898bea8fab41cc7dc817f21451f4622d8804806f039401b47c7869610723e1c47107e22ca23e0c24b29191ed6008851a8f67347c08b4771a0963e4c0bf90948a27116c26b4501a19242fc0fb8512822f1dc408b85010f811ebe857816b21190aae155921e8f5b413c0c58f968f5742b40b59086801f189c00747a9a49a1e6a1edc41900420f6c7d9479b8c4218c4207468d85761a3415b43ef87de22e23c7c997057509761e2825c85170a2c15e4771822e40f2289cff11e564324877909721ca43ac09a80450a251dbe10682a28ecb2bcc5b88315163919d682790df0302425a18fd3a5063d0936120824d0c7106460c880b08c3f187ca7e45b78b6e19d23afc1570ef50946833915f059a44aa121c251048516ce88791990b6646220b4c01f02d11d260ba81731f8119d633a8fd9025e3f9a3a2c02f006200b478b47318e62458c83d82c9227d1cc63989069058a418a398c2c7059a44ba226c2c7059a44c220ec44d083905a601181688e4b189cad147138b5a2efa36bc17b1ec91a767b9869d20f51b2e01980d90d951076398841d1ef2062c81745b7826616da365c3b31dd1042e0f9829b0215173e2e78ce48bdb012c0ff808489b7116c26d422b8aee08aa2adc5ed0ab519d609a81330256410a325c3b306f90a8e02382a28bdb17b40b6816b1ead17b67ec85e382fe3d6a226c41d089a05e40ba8f648b8317047c945d586e210ea2e0c69d21b516de09c812d1fb9037602380dd01091626371886e821704d4085455b9eb23f8c0b98fd68a7301341df8084845f05cc81d40ab845e02aa29ac17b02e63f82294c0450e49149e25481268a3f1934aaf4513876650ca286c7150e2e157a285c6210c62104a156c6cf055a1aea14ec299053a4412080c63909ce0402252c4a50d61123e0f9943088ff1b6c1f0447d87a21f72226d037212205cc7be441d883a06140b781811ecd1076398816d02d63dba16ec00905ba05ac0b88f768013002416e876e80133de4817818d21310016500846f000a002424742018402269c8da420187ee0fc47a541df96861e7c56941a78ee62c8208cc2890232) (ReplayFast.packedGroup 6 0x5e47c241c18df21bcc35d415b8b0a15bc87840b38b0a3e4a051c5351ec501e603c86a10c421cb405192d5034a157c78640a380f21a84310872d0c5218c431983830e52158c05180b329d2117c4698ed4816700041ba851e814701e400083750f361a84310872d0e0e15f473140798e7a15ec23280a3016615ec03c896d16e62d6447a88f116122d8c24d86db08b6199c19f8733113e227444d9253103a49ec0ad90af21ee472c26a813b0c36046c0b68265092209a406b81eb09a5056e4b692d480f3028c059857b02aa01e40ad93b707d2056c079815d08c604fc01487c5292242340d4917b22960b24584415ba33e40b41f08af3053245ec5848b59231a4dfa03cc0a3016619fc0ed92d502ba056c23183d900521f140e081c307c21df40408079070a48a49f143e1851247e20edd2d50cfe028c059857b07b213a49db81db137e233422986b10cb648dc32e8b5916122d3436d811b07c211b47f0467f8af653a2324c21f29f510e67e3908102e64382051c0b30af610e405181a5298a0fb2051c439016615ec05190a5233e192411940a38af610e40598765014642bc3d78233027e4d9c4cd82ba8c931e1427644398872058a235c46b201d11965b9854316b110e6a9a857b0166117c3d3843907da076e8cf919d276e076c80844398166118c1ef866f09d21a8c35584390dfe17d4a14445f868e53fa1f6c1d31b1615046ad416588be204a059c73d0af62314059816507da234c58e8b5916e62dc45a6959116110fb64b6855e82cb02cc232855e8167393c2bd867f02ca23142b184350d3e0fb45b98b5916120d0408d80b320fd0fb65ac87ab23350fa65b98b5916c62c243bf8ada82cb393c2bd88c50cfe1a7c7de82490167157c0ad856302ca14745b88b7316b22c245608adb0e161b6c08d86450422199c98d866f1332214c71c889f23b202cc5978649108a3c8c5b683ed07d21afc3fc469f82aa2dc45b98b1d15821a7c5a6467f918a19fc2af85631c9e15ec944809702be03fc0798b591612046c83b91f90ec919fe727867e8eff0cfc4ac467f918a19fc467424984921eb43bf467f8cfe157a467c57b01ee0d1c3bf446588ca158a462c57b118a233a469cb7111e62b02467c56329b253a233fc21f0cfe158a466cb7115e60c6456048c58af653a49a5856307aa19bc28f843b0fd2181c75547a7918a1e9c18c92c8918b32846348317173d1e9e5f283131a1d11ae8c5846b08da402a12cc8b516fd094e19c8ebc843b09e432787a704b2094c10e81ca91872c8c57c8313158d23061a0833b15f922ee3ce8acf06860cf458845df96fe177c56448b98a06004a458cd251a7a35f2453c6c10d7e1b0c6444899a5be1ab48fc488d8c8a22e2232c66f07be193c23247bd862e0c6457347bb911a0cec3dd83190f79223619d83431821219e18a83171729214e2b1866f01391f1e22a88528af715ec87947aba326120c83b471393421bfa383c8db16a61414594457b8afe160c2bd90ec848342f4a6c862f048251ea33fc717250519d630188988cb315ec2c190d08bbb19bca3f43f980020fe41f88dd28a474234a5e90ae8a0306140c5903c883340cc7bd8173211d08d611a8674849309240ba81731f89092683f81791ee908d611a817502d6429a11ad03d02de41fa0e2c3c5083102b632680ac80cf0cfc36c8b2c80a3004403388f7098e014426486290c4208d2086cf010b16398a033c0510d6e1a84124936d021a019c28081c50705140631486330d6e18842708501061d019e374867f00ce3922086c24906364cac028936d021a1ba435084930e02275c31084c9098e145496a8eb71d0238443a0829b13ba26a478689711b1a1582280c34b0d01092602886290c42132426382490d01124e37e95c68557012402383cd0839014600880510992131c155897108b2071426384c900a20aac4b880470cfe0d6427080490f8d0aae96a851500a2132426382ab093a0d644b88047079a045a155c05125aa145426484c706b225c4024804710d909261ac834b12e201240238015002e057c20e410b8c4a18b434040ada1c61a02028c6e9062212ec00880ad0e2a34cc124866d1d1a21a496c94151d061474249849d09320cbc1a683490712347c288877300a201c492b85230d0651f42f3860514960aac2ee811727ee1404085858b169917762888d1f022e4fdc28088c50b161eaa291c5231ae229546178d411ada340c0cd8d748a47144468f8311114e148c36786bb0502526417c90ab1a5a0ddc6cc4523a8fa0cb2015ccf118c62edc6808b210056303225cc6430025117e143828518a9108e6798bbb1a12304c63343e581760f92124c0ad0cda556a056c0ad08be108c45840ad88be092426386e9015a0c7425c831b11621d045978b6d15e6304c560445f8d0600445a980ad098e1ba418e82490972179c008851b097617745b842498d0602b437b85fd063a0c6c37e82490c9a3a5c45886e9018200442648331134255a4340865906ea0db422f852310ce13cc3a08af3158224fc5b64249815a19346b38e97063a22c40088ac716f6126c5a2932d161d02b64588707015a131c3748249064a12e436782e70e02179c4588311119a00445b886e90d9e0b9c38085e70022146c25d85dd91b62cd45bb88bb0bba47cc22b8b68849322c41248707969a1d0423b4249815a)) (q (ReplayFast.packedGroup 6 0x73636d857c833b0c7432441918c22130a02bc6c100ad043610181cc820714cc27b40d186661622057c0d9033901762a082ce801b10943a74003861e000a003cb21158a0c5c5bd4003857a0cb2000c00300020dd43cd800d008e017418f8069002a18c4003819111ee237446b844507f23c02052c3170d5d000e001805d0b260034035806903450176006824f009a0124001800106ea23a405280af0b1e1e6c02e40af801a01ac03481a30005001e2628006801b003400186a90d4209bcae087090e01003635486a10e06000c35486a10dfe180c4d140078c42559400083750f36000c3148591203e218406840058b265112001c007015e16a42d783490d6e000c15c93310c6653ecae54003800a01ac00b8111015e4cf41a48005000e000a002c0af0d521a841a48701000a0f24003824b02064cf4006810d029625c2086c00106ea1e6c6fe8245021a160c6fa87c31cb9040e35b82bb0572052c968400d849602bc35486a106921c0410685e7000e1884393800500020dd431886330d6e16a42d5933d056a4df4209800d26a2173c6fe81452b8a2bd457b8af915da2bbc5798ae50d8a1c2c22a926328922b2c18681e502062b9c17a82ae856b092c35080070c4248e2157ce530b163b22125c0af0d521a841a48701000a0f242668970848b00042d48c87193a31d2057c6210c5219f4003938d0009001e00380050f5202ba068c6310d6a13a40ee822d1e1902be00380af0c425594ae080d10f82043446d83f9165102be00295c1099615a202ec0010b520172003c00500a21aa4350824502960abca04810f003a001c0578379000a00041ba86310d6a18842c684f10ed101462628050800f0914002932b056a0abc39e814b279e1bcc00394090d5216ac2d686a12aea4e7412583798fda133a125c5ab0b5a55d400080330d5218a431886b50ace163439c886109e21b2c1168e64848b0de435486a10e0200141bc83c9048a092cae0800106ea18c4310956308261874008800106ea18c4310956313b118760028569800216a4266805d12e109163148621048a1a02249c97d1546172c4ea424b892657041bc86b7057a004400083750c6218842b4824b13b115a631986b7065a0d2c1874493ab82083400283c900020dd431886b5099a163468b84f10e0d0de6249800486930014137c6fd2b6d001600295be84571d0457c420f85ce1e9a002c77f000907a63a08b5e800b0014000837503d21e6c78480d083d300140f48011041e50b4781420f85ce00441a488f701a250b428a822b0e5a09bc3b2820e86930d245a6942d06f1083e07487c483d3001431486330d6e57041aa834f061a4e8ca3180f70f010496254812481a300042d494ef1699017647e88e306ee235a002c6a90d421c0c3bf89f10ace083c31087850c3a167c2ce80050f5a017400083750c62104c06880330d5216ac2d685190a8e1384a1485690d961ebc3d6800119a21eac0f48e7f1bf24ef471e420f841e27c23e2c0011d9e2804700420f8f0a083cae082ed0b5216bc99880e50c4218a49318a672b991ebe96f93ae8e7b1cf473581f11cd900163d680011cc239740028df48f5b00041d983b51dfd034670793d880bb000402e80d11cc23974002c0051b811eae0008dc51d3a3a640028dfa8f0b1aa435092d70e051e060008ee51c0a4ef4722477f85ce4e6a3b4c4130e0d1cf67358e9e8e5b18c42d785ad02ba264a394d33f00111c1e00885188d77005c35d46f38de639340978e168de704b409c8e228d7701ac087469fa28241f41649164813719b432686392482026a31cc66f1f761a02286c6772b0912ae1a38362886312ac1b1428b8a1a1a7a0d5c1ab0516089a04dc6390862026a355c65b06191a7e2af92770ac5106620c869f1f1605fc821469f82da05ac7b546918c9a533a33fc1f703e2440a339d30b07aa3aac2ee44ab89561072312c0e32a5116ee40785ba84a31894128906f059244d232ec6e9095e12d232dc627143119060fd87e68c4b094416382c520b91136226886b20d50b367ee8ffb059a401212fd135229e097c7db45cf8992131c04245b38b663fa409b90d08b6704ec099900c853b16cc8c891390b9e466214bc29d1fee0a5c80241ad835a0c3230fc3b90981041607281050819186e0a39242834f0e2c1c781a68bf30c7443893fd039517564b8835c86ff1b341bf457d8dbe1b8c67543d38dc6330213bc21107a61c3c13b86910d2a478ca9c427787a61c3c13b9203106e1a3c75744158c9a105229ac5a10a690e5e33983970bf2530229ac711050a1b2499b448d84d654c2165c455071e1b7c448888f25622074a5189b51ebe0b2c2f38fa50919147e36086bf1a01142e9858eab0f01140632081bb2a763a5c2f3826b14b60a9a26ac5fd006a081c38244d3913a226c978891c88cb0e3c03a440588aa4d0204ac0b524521034202864d012a103a210c6e3050e21e2201c3390806220a1f4c0e5048e5732193cda7064e368a1f0c6250c5a19ea1c1c6cf05761ab4380433f8d461aac3804265ab5a17da118c2792a6108ae00083750a15081e10381c6830306047e2907f02fe429a0c0c5011f0606047ba415b846208ac0ad4231845643d42b990ec81a7034c0fb82310ed2108210ec66f0bea17520edcfc7215205fc84041c38c3e505410e417982f205bca934179a152) (ReplayFast.packedGroup 6 0x430d4095800202520e0c00103810ab600082ac8483000412042f580021772126c00104990bce000934e8487000412141018002040211fc001047d01c6000807085d70004acc42b580023eea159c001246109de000928884a7000485e41b180021f2a049c001012506be00093fe831f000415940f5800203d2089c001094d03f6000934c818b000407e409d8002292a040c00115390156000809c800f001c28480c516d22d2c02a8b6909e616742a78b5701022c6c583833329720c549728af0810316742a78b570aa22cf41a292b9160e2d9c24d805d24d21e8202ac0550b3a14245b58b1b067614745a586c109e602042b292e915e20c541429301113608ec3268e1916cd02062848b4b0d8213cca88808080ab16742848b6b02262cf42b286650a124ba45788b070a12147490983410506227c44e864d1c324ac46c7849b00aa2d9a089c59d0e32094a062c18f018a2d4c279859d0aa22d14a5988351076207495a81131646055c59192e515f22b843ce82171f45044e2ce854f16be15445a2834525722c3c02e8b7a818b063c9b6818f0b3a153c2a8851d000e142497282770d820ad44ca88371076494c95a80010d820ad437281630e2a13cc16786692b0602ec1c582f305d619c495c9451036217941978027004606bc0e880c5024e044c233840d04d2260c10b80cc85e72c64577879d260d0bae1c78b210c2e2c32167cacf15ae185c56642b5962a2cec30b8b0084ef2ce45a48b03162e2b540ab82bc84a714242a68104831f001c28484f3031e09dc5bf8b53059e2c8c12982b516bd0b3e3338ae084a7167428e92e9074a2be45a282851e26526441d92b504a62b8215acb2329320ad213bc18f000e13cc2ce851d04ee115c167864d08ea386417592e90a9a0da417992030d261b6457b8b21062a135a179cb1515a62d044438aea85d7030417542cf84ee030423a8b790c7a0b3c175c50902090b3e974854d0dde23ec5a342778a1213cc5aa8b17018211d45a78ad50c7a0ce416792f30209063e003818f16a6115c5bf859d0e321424279864d1c32041424d8b7b0a9a0d0c36c920316890416000864d0aca0bd41ea90bd0cde3a5c2ee8607020a1fa4007418f800e0bac22b859d0a3a1c6428484f30c9a11d470c849b11760bd4974854d031e0bcc333831f16022acc3228276863f1c3c36e9213240622745758cc116810bce564864505e50bd6000864d0aca19cc33781051d2d0bce5a385df11f50bae5aa8b0306821b742ce851d0a1213cc24d931b113e227440192b11b1e0bac974854d0dd22bb41ba8b3905060c74418805527fa0e2cad48b5085d7000444e881d16aa1b742ce851d0e3214245a4856508b6046c1ea8491071619342ee42bd8176085c49940558f3e075c2f3805500e50a861b38394844736bc3cf8ce8831f09e418e85f905d60d920c3c4d32425001e179800681032c1c1db8b1a800f14640c380070a32088c2ce84e10a9202040c782bd068e0cb41b0835f1d664d9c20e42238a321c5c003941d09e60a8404087590b3a138417a8223168a50743b98b7b031e2b1c18f8b0e8447167428e8081031e0af41bc84d50bfa55ec111834f0e090bd65b08b47283a1dcc5be82bd15f62c4417a849a8703000433786270c6e0e02212c6270c5e19ea0c7d57d04f2448434140818102063c9ac9120822b00042184081822604540128080870318e421d42fb8236075c82e408181020e0215ec2e70e0a4b7c17388990d5a0c9417d82bc87f30c6c44b43b7a5562afa1a4cacf1b3e2aba003c00705e716742a585188437360c6a98d9b19b630ec68582870605001e28c81870a3216741a4871709e614742708549000e2cd45af8b4516a6115436d866516a617145bb85a10d8a086c59191f50b8e2be444f95352a260c94563421b96ee16845a9870d04362c3c57c842b25cd001e2e28379000d0b3e576801315a9001e386800716522cac5898aff164e2cc497386c10db6115414391e8800f0edc36083f9000e2c1458c834125ce0a1c489889b26020b3c55e40078cca1b0438686db08aa001c57e8b0b0b8e168444f889d11361d7443c875105e64b8a003c4550db64b9c08d889d113620743a8805d09224b8c1c583110ee6117c00343f996762c0458a959106220c54a9a8aea876f2c0c58b8b4f16721b742e383cf113e54fc56a43798e1a086c0d6837506f22cac57f8b2716622ba497386db08aa0eda1bcc379084a0fe45ad8aef18262af2212cb0b15ca304c55943f988aa1b6c08d92e7113a207402e849107161dcc5628b7518262bda1bccb4115d6304c55c437596062ce45768abb25ce1d4c960434996c2167438b84e109e617145bf8b5506922c945bf8b11066652e418895350ddd0d265aa821b035a229218fd32d09350c3e3de8ab5062a2ac214fc29f04762d0a17ac28306050b3e188845e835b21c413c831d043e06b41b2421b8002523c18d821b21b2043215ac33b10f5028e0519492855f0abc5b0853716d50abe29e854316ad09be759822e831f1dfc38241898636207a0c3c5470b3906162a28543198905f62a28543184105e60c38179031205f40c78f7882f3061c0bc9099030a3e620c3c26f055e061c84842af82e205ec7be426f82f24382127c5450a862cea125c4b316490916352895284070eec22841b1836253020f2c52b2541))) (q (q (ReplayFast.packedGroup 6 0x9e413f827d044e4e9c2b38011003e30ec3008b8d114e4aaa00fc01104f209fc13e822709664e9c2ff866d0ace1b94388826b0b962ab4aa987d705fa34cc5198635061e1acc00f85f702d2175c086430f992e35ac6c083751b2d0bf62ae8d510b9e064a17dd2a70f4647aca4c8ebc857f0a6441c429da5264faca75422fa88e515c759421d84f20c3a04fc09f206906ee37184da836712ac949886c81fb03f474d409b85f6095c0138101069e0d2c1a9832f013609e413f827d274e089c0dd888d169a315c66b8c0709fa004a04dc6e505f6095c38d802702020d3c1a5834506a60cbc2b382bf04f209fc13e8e8d274e089c2ae888d05fa3cbc18b809b072e180c91287052a760f141e085111a3e0a742c590d2813709e49d3888d05fa0c5c10985670dca3a342ae851d0e2a28cc117953b04a60f5404d86f703660872117c71b04d6347c6ee822e857f159c12b802702020d2c1a28353065e34cc759827904fe09f49d384450b9e223415f42fb85f617fa15fc71b047a0afc17e831714650bee2ab8eb30a96095c38d802702020d3c1a5834506a609ac197827904fe09f49d38227111a3cbc15f82fb05fb2e445c188b917510bee109831705f60bf49a9890d0fb2140c6f9823719990bf65f880bb189d0bee18b82131f1a160c4868ae4857f2eb440b8cdf18ae1e9c990425780222c3a117cc0519b2332c5d58c55197e085c18982be804f0d140138afc844f4e9c3728226804f1b94080834f06960d4c13c827f04fa4e9c0dd8027044f1b3c972868d0e02052c4d041bb92c60de44c0402784f204049d38f2f068a0d4c1a5834f004e2c84912827d04fe06ec1a786e50e060d1406641bb8022173c94981bb17e631a46328b9318c6075c331821103ca208c24d41bb844e08bc18c8c111a26341c0eb81bb0236414a117c2830dc2168c5c28bc117722edc48b870b08aa55c43df42279bee089c0dd8b8505f62ee2113c84b1a0a046c82e40278dca17fc13e827f0cda00442fa9489003e1dcc0c989870bee0f042e79293004e175c1cf855702d2043628887b281c321b4390836a817b07fc228401f9d66038405e8435003e4e02080c34511a20d3c1a58353065e0404465826b050e52dc025804700220434551897d0dc2075c331821709361e943d18d8f23d60b5475e82fd02fe3e22086c2cf062a1b941438047042e04343708d7b03ae198c24d87a50f46363c93791eb05aa174c75e812f0bce07ec17187010f921b3c91793b1296205ac2f1410da96e240a080d4b7008e01241a5835304d60cbc08082870022124c08682170b962ab43ec836b24a64a9c517855726c229ec6218a8a821b0a1ca5b804d008e01244bb836b0dc204344b78c4312d61164220896917aa257a086c51d296e25dc2d185510a96257c4b2805712d50406a5b826b02020044249410184d6255402483530696011c1b584d7138a1cd439b94b7069e0d1438a832f002a0064023804904f2089c38d836b12aa085c26989850d9e1c042fe8679021a272c080822f0ee21afc2bf828104ad135e2a8854b136e1a5c4e144d3803209ac14a9459006a134c26b894913ee0c4c24944d78096012426b8925135e21fc4f744d7842e0c5498387d91be6135c11b89cb0b962a4a26bc91f0b96250a269c04b009224544ad895512e60c4c42844c3925a0bca259c4b30bb20c6418a8bba8967342c5ef8313193112ae1bc8596894f0c74a33449b86be0d941978dce85eb01244de419184a619341ec8e19086e0bd449385531d55061e0c88186864f168c2d08326892b1c44932449186f2167a23ac33706862c92214c42916c510162d186df080a26d2232c8570bf61d5c0bf826888bf085c36f81d729550d262f3823080bb0b3c571805d15b61d040088ae085b7131c02884c90ba90b3e02e8adb059e34cc569852f159e1e74a78866d15b2004457084f928fa0d22167cad7159a017456d8acf0d0e2b5449185a10b462b7424a8ade80bb2b3c388868708be2b5c1678ad905b6152c9118acd15be1b8c14385a315aa115443b93611036017456942db88be2b5c706849b159e1a1c45f8ae30676150c566834702360684056859f09764a4c56a8e2b05b50b3e22f8687059e2b5222fcacf08be2b64706846515c61bb479e854f24462b345698adf050e14ec2d186e100ae2b52232cacf08be2b640ab8e0d0d0e14f419d84650ef620cc56892b50c9a228c70c823b15bd11965678e0d062a4bcc565445f9c1a151c45f81a1015a24f2228ce7d0ba10d9e1738366888b1b3c37482e725be1c0426489a088770c3c461443187920f84ad8442b8cde10f2206c7b10f1a1d0a1b8d38d0d050bfe34186fd0601061635f92aa82fb085c6ee410b88aa232423f881b0c264742056c0ad0bea0de426584cd0d0902b61bc858d0bfe133426584c5018213cc4b88685021655ec2f386f70dfa1bc41b18365065e0c44179840d06020c7418d82ff013a0dc41b695a102fa1ca4056417d911a229c391888923b2224495888b5053e05f42a181850a8a1e7c6a4440d86f2133426589710d0a1bf42c685ff09550ede905877b02ae33fa1d2c6430c7a34a21c5c5370a7634fa1bcc011000d01ee03d820524e10dd622a83d286d31b7c232436784f256f219ccb3b16722c04a5c8b1486030c041b2400180021432145c0010515026e000809a863f) (ReplayFast.packedGroup 6 0x19c2c980a5079a027a052c22d147226dc5148a230216289204fc5230e3e1c8438e809f14e229843048a3c813f027c5538a5114f6042c4e7409f91aa10145214067a082159406e83cd00110166372801f10d1008600c85fd0bae12c41eb84f30a1201640378067034200642fe83d70962175c279850900b201bc033858f00364104a1582f50d760134023822d11c6008446e4067800e410447188cb120623bc46e891100ce0172037c6e50cda21a400f955a80b300642fe83d70bae12ec26286f10b261634746850b0a1212c44e080190bfa179c2eb805d00da02b402c88e912062374488869908f101b65878b7f16be2d142278b7a80b32424474890311fa238c46e86bf0809001e003859e80430164423846f1fa5006601081a10d060f8400c84150c9a103c037801b00da514c1c2406d80d601b403783e880431a0c1f08019082a1934207859f099a132c010806d00364f441f4803480431a0c00c859f099a132c13a83e1082a193420780e512c60814a29838500424e1200cc0190e0a1a0c13c82ed013d0066284864d0cf61a0c26684cb0b1a164c13c827f0d0a09f405280470036006435d95cf21c60e1401a81c7070610441a580a702f1029626584cd0d06193433d820b0df6573c871868505ce006c00c82072871027e341864d0cf6027c2588705000e082c037801b0032573c17390e309aa0e1204fc35b2045026e382835b0b3d018e031858b2196414416490ba80c742248bc82c92291007e00f898d0bfe027c03186e5003e3ad4008809b004e0d1438a826b065e155405284c30d7a1b3407082790876554c16740a5803e155403186e51d6a08bc008809b004e0d3c1a9826b065e029438186bd0d9a03840d98c351b12040405d811702d602cc7ca41b38dca3ad42aa87030d7a1b3407082870e2209ac371811b022e2d34620832708aa085c95387570d35045e2bd84e104de16142c5904c81c335046ac8d4b1abe168449140a5803e155428e809f00c61b9475a80110136009c388826b065e02940aa80e1022e217408087d71a8235646a5881d03c9045e61a8c2f18821b8c0f28455274e206c49a8c468203085ca50885c814b027c05240e199062ff415e8c90814b0d3c1a9801f045e106403186e51d6a004404d80270e2a09ac19780710ab62d1457c82cf0532554a04fc01f045e1b94080834f06960d4c38a86cf25ca03f404f94eb00121cdc0d984e305c9027e972834b069e007c08085ff0e6e155427381b280c7007c04f806309c217fa031c11725ca007c04f80a506a60404031822f069e0d2ca7580e10e6e06ca08bc09f003e0d1401394f109e61b9475a809b04d60cbc10e82cf2aa60ce2070c0090d6213c2052c62d09be407a04fc3530202007c03186e51d6a08bc04d8027069609ac197944f014a027c3fe84e709c60b9407081170a0614146388d19046e305a08bcb4d0a0e31d468d823718350386a278353068a040403186e5045e0044013809b050e1c54197811709860a7435e86cd059e551c2bd82170eca4ab204fc3530696007c11780a50e6e513c1a2810100c6026c013834f013e038414e8fbd043a06ce904943f0dca1c5436787010792133c0a582b7047e089a070c0a50a3a513c3728eb525ca12bc277857b02aa393c7de831517f231fc15e8c8e813f0d4c1a5801f045e0294a2783450202018c372809b069e1c8404f80e125ca1c0c38286590d9a2d3497093b7285611aa070c09b06a60d141a5801f045e040403187210dca3ad4a2780a5013e1cdc37292e1116650449c0920901c2140c2c1857f0a2e43a2070c01129d20acc13c923b0d21027e27784a5013e046c3ea857f16b10296a27901f0c5a13b472780e080c702b42a5859a803f0044372802701360a1c080834f06960d141a9826b065e007c0528157059e085c98187d90fae1f6c9298755254e086c17d9361015a3acc0b481b31a7e0e2c371811b08b6018a0d9c4fd298614740d942fb82ae2d3447694c30dc214749118eb91aad086e40e86e504362d346ac8d331d72362428e86d084374d846a0821b097613144648d4a84374d84372870306f21af40b486171a9502961978353068a0d2c1a78101004e026c00f8011014a30ec61b80ad073e167a0b4c4c5061d02961978353068a0d2c1a78101004e026c00f8011050e05a4279821b015a2d3436080a504f22f7210dc6e51b264d841bc8739098a19c410d4169804e085c1978353068a0d2c1a781010136007c008828704d605a46c9936105f6354a0b4c32f06a60d141a5834f0202009c04d801f02d20bf425d8375072e0e7e26684cb12e10e5e2ae85fe86eb4d8475c8b4d1afe1474360952510424e9c2d08d9085fb0cbc1a98101004e026c1a2834b069e007c0b486e525ca1c0c36682fd26c22d346bf8c951b22549437183150a690bf6972809b004e0d4c135832f0b3e0bf20b4c26b1a6605a497282fd061f153c2cc42fd9a9e325411bc3152aa505a613584c5098e13246a7827529ee554a00fc56700220a1c135827904fe09f42ff93a7044e147400f8169042e4c0c3ec9253254e08dc27c8d1f09ea2f4c6a08d75191a0c4c2804237850e4c0c3ed87550fb2494c6f9821702ae4aa497f861324da07440eb86b3191635cc6bc8bd7062a08da0b4c157050e18040b48b8125ea2e3a0b4c2131b3e34bc22b8c2e803f)) (q (ReplayFast.packedGroup 6 0x1bc40d7934b00d245bc03885b707c61e620d3c71103fa085c02e40578b4200445af874116b2041459d801916561cbc5ab822d1692197c36c86430c12015c1789160820b00645958b5f030e02b4337947d0b362af428e8549062e2d246568b5680f7087c12d93fd00f6072a081c53d0209009e2ff810326c2155c68780271a15040e67e866d00ba040c67b80191a1e009c6858e831a0e340c33485ff0a3a12f422a84490bce17d49aa8b20820701740d381031971069e2ff93a70a9e1554105410399fa02ec9d38d130cda341c371811b04364d6c68581a70205086e6838cfd1a1e42c468140278e1e4e9c68986e510d219b40138cb9043633f46998e971a0e33dc22d885f106a20741e988c918d612ec972421b89a2159c20d820b2ade1a02105ccfd1a16343c68988011a05081e2f385f511522c820d9c187038d04060d984c709921bf40804201a5fe13641e88b2883fb16841bb83fb0ec5076e2af8561095255220e3c0ad0b3d04863b986e70bea1b3c4498701093250fc90482e9133902460c386830b3e09fc13e8084802b09fc0c0400f84a60244090800e800f005400341b3802a0b6a0d1c0150889068600a8378815b0054056419f802a173a0cdc0150e2501e600a8078831f00543c74187802a06820c2c0150e11060600a89a082c3005425b415f802a0892080c0150d09034e00a8986816300544c04085802a258a035c01512f501a600a8970809b00541ee404b802a2572014c0150051012600a8084808f0054191403d80e20aea00dc5290f15005e2828184802b00540088908802b00f44888331119601340238015087e237401e89110a8a01243b98021120619444744015809a012c00d806b00d20054477801711d2151c0d14017807a2444198801511de147401e8911008e51ac46e838f0cbe006446b83cf002e4adc21680bb117d005e45092e71195005601e89110036147400b8015008e012426880b111ba410446b84ff01a623a47c387550e82228447b823b0b1e0cbc0b0818081a701ac034854d034502c605888e9007a244401083308163106c268803d08f6159200dc03d12220cc428e803d1222011c06983cd28d6151c27088dd11d21b6c080890300364c6c45f401b871e00f4488866500d2013400a801b113e200c00c80b111ae0f3c2138201293a167a069c0d30202240a069c15f008e012420e832f01a6008447440d3808e034c1c7946b11b9057e026804700920b72080c04d0ee5034e23d851d007a244402688ef0aca410446b958b0eaa228411d804b8ee6240a01ec66d296e240c38d88ad00d601a401e8017002a011c02488cb00ba198c0eb8e0b065e007c1a288d102be085c14380d311ee068c004941511fa012c47484590ab223bc0cd88dc8097012c024811b0cc2099c81840d391a252dc48181d70cda1c54034804b00920cacaad88e905d6117c08d83ef1e3e416c81880d3050e35ec08092b282f32e4418b8c5a82431fa41c04117850e1b74ace41158b821d2434e41058d92115c36e8283030d04062f3848c81fb0c6c144877081e303042af81910ac5038607c925081bb05049e78121051a0aea050c0f10246128c05040b38866188a053c2b103f9029637487031c4211a2050c497031d027e3b6943c813b1384079931c8137026c6b485071b31026e27f92c6812b0a0c2fd402180421a0c04a84c500421ba435386a301420de404d4095898a0084382835b00421a0a049c8a70e45008601081a1004213142484067a90e0e8201bc01903b9008600c83fd0bce131436982f50a3a0cac01b80490dd2013425a84530a9a17d4010859f09e6019c4fe8a1514161b6490183411365019e26280210b3e13cc00c832b07fa179c36982f50a3a00dc02486e9009a12d422985f500ce0cbc0498f69106e1d5431588a1047629447688a92812729e453d8a43299208ea033c4c500421b4c15540218032131436982f50092013432e858f2ace008201bca2114ba2a0c32b8a9e8043011c02481dd06a20f340c0401980de008400c80c1006e1ba4378809100ce16742cf85090ac9019e03381a0812319341ea866f1d2e024c126938480cf0084071801900de00dc37486f1269617f4326801500d64104914947d04f218bc03386752b49019e071801524524c8c2b2822d0d76019c192889880cf0f340718015013a48a201bc02101824d2c0488efd006e01bc00c85fd096202542ce80070b3e012400a804d00d20f3420386552452019c0d683470229025604880210032175c06080e3013e163c2a680a529161c94aad8279012902962fe8e730cea0db40a08872813f024401b82f50341024601b806f0182024428481050b3a027c1e681a0813f00dc048850900de0304082859d0042101c00c864d033e4c8c07180c1269610ac11686030c0a17f49fa94052b9a019c96f865b013b21944fc84a7069a076c1cd824a812319342eb80370b2a25d4060809104821f4a048c64d00de00dc2ca85652b4a00842cf80e30032067c33a40678cee093201bc021003217f432680c1099a00dc1ec95a50a120db433a937109de0274072809106e100de01080190c0a180c26680dd0dee030407e84c500de019ca1780371d2e159400482ff02c5019e03784b11382008400c86050c06133406e84c50976179c2eb80c10036005c820828f08ce1594116809d0502) (ReplayFast.packedGroup 6 0x349e78dff005e00fc7508ec701b616942d185a103f20eec03085e91d9a21642b687ef1db20e540928ec2801b4f3c763803f1d42168c2d0800d2646494407d8113107e1e540948edd03f20eec2f44129803a008c0128dff1b6a0484753818f03ee04a4a068e6e8227003492880fb003a008c012932301ca390c9e78dff1b6a1dd40898edd02423a9c0c7940d024f1834737412188c20702089c82b001a4c8c23d93cf1bfe00bc01f8ea11d8e036c02781f900c2187c766400d807e3a840278e51001a1e2c3a1400d9d8e16943f9800d252618d423d84a11db20e44761400d8fe64f3c6ff8e51005e3b1c01f8ea1009e16942d18ecd0772044c761800d072a508475341139d8e3b341dc880d01ca4f3c01f8ea1022611ec311841b115d044e7668dff1c864b2c76980f98342007a072d3cf1bfe00bc01f8ea11d8e036c02780e123ae4fac7278e511d4e3b3423d858703ee0ee402f882d10561e5c41e86d50ec204a40908ec3008639bc76e8e890352176a062d3eb0c6a390c0b88ed8814315dc76c400d83ee035c02283af001a1d841f1847b0eea12f409380e9021100362d285a3075e003203bce4f1c85017e02784c0807f04c4753805f007e01dc23d8e511d8e3b342c383b901b23b34728804f098220a43c4890080ef017c03b8de7024e007445b4077824e394407c816d1c8500fe02f8e5102623a9c7638db5028a0f1401f8edd0ede379c03b80c5024501de24e8112807f051406c804f0b4e16940fd83bb00ee39bc1028049054603946f38dcb007e00b43c8808900c21d2c074812280ef07ec018806127f204fc7218dff091204a202fc1311d4e01dc76683c5030a01ac0508edd0c82081473792930062168c2d0805f00c2016c3fa407781ce05040988ea71d8e013c1dc81330bda012474481e7041a08140218edd1cde04840188863107a019403b80cf1b964f546f34133877205042d285a3078e0efc76e8ec30242508c42c413182620d6c728413182863c3c1a78e4302de3aea096c6351db104ae1da81168253169c2d0829b037d04862d185a103f60ef42f541178b4a1684237837c822705ec76c41038116040a050c1ff00d501862508ec3008a013c02f83b10fed017e2d285a308f6128476183b10729014e0f581ef1d42061476e404f809e39440968e27026637fc09c8ea702763b340948db50141013e02780e11c4e04aca328dfe809f013c7538135025e37fc9e78e26809f390c029804f0b4e16940308dff026e03b4766805f10b202c6082874a80c301846da85a50b4602c43f881171c4e04fc714847b0d9e0aa41ca81131d85045e0988ecd0162216c02fc06100be168c2d086fd0bd23b72058c05f0f264e6c2d385a1052a0ac40584105811a022c6f38103a696372a058c1bf1cdd021614984ef0c5a0f7ca3185628107004439f84eb034a347c8d74073ab2645f200fc05d00e62dcc5848083163a0a1c042821701622dbc91186eb2572147400f85f116da1afc0818b590dc61f445b18eb5167e19a405d81af0cc1040e04280b116de01cc5b992b9003e17c45b6863d0b42020c58e866d1a663a0c2148b3e8163020c58e807316e62c24336801101622d646998e83167e0f945b140b1850e0ccc336811b08be17ec1a488d2810701cc9b68b7280e71cbc005c01116e60304005807316b2020c292854503222cfa041cb73163a0cec00880b1020605540828e49167e19940418b6f0476227c929805d042e02ec9cc8268810719ac2fa808304622b02041c66b17d22db43b981210932020c579410380ba045c58440b196e62c7419d823302c62d8c5b98011010a2d3496a8515298642bc3aa856111420e7411d8b6e80e72dcc0058b1d16122d3422a80850d82150c14392eb16de175c33585f5238208c44898ac080172dcc58486dd068201cc5a680b100ba199c0d7931b113e22749588d8f00162d6408d845508fe0b4c25d82d703261c149778b6e801701cc00881a7001502c600885430a8a2d640d38b3e80e72dcc2928b63161200440428b4d25aa1454360845702062bcc17380fd082239f49e7805d0d6606bc5b7913120ca0b0c975400b96122dcc0428b3f25ce151444d927b00162d8c4ca8b4c80171ba422e81b1169a2c245798283010a1b0c26892e7113a363c1a086dd05de1c2c47888f500ba06bc03989e505aa186410a821901de21e4005815880e74b9c4508783113a363c44f92530a8a0d0436e80bb289a065c09681af13ca09840398211016106be0e881d70d662dba0d3c719032347cc0c8851a820b05548f7823281631034add408580222dc2038c085034202c202bc79d08bd00d601a8b610cda00445af8b1900e22c6401a8b6100ba085c0088b5f274e2d6c31e86bf1c160cbc02b8b59160a0a1c95685031691015e0088b5f006a2d8458c8057006a2d84336801116be2c64038c31728fa2af202bc5ff274e2634037851d16b62d5c59586bf0ebd00d658c801116be1d045ac80191656190c0828b3b079e199402b8b5b2afa171401a85fd157a017458286231cfa0c5c2f084950b462d7202bc01116be1d045ac8187015a015c2fa809080af2c640088b5f0b621d045ac80191656041459d83cf0c86061c05680c111ca239c5ae865f00ae4b841d38b49070e55441bb90e5236a0e340d38447083e001c2cd80911f9a132c26686f70dfa)))) (q (q (q (ReplayFast.packedGroup 6 0xd641ad835301ba017c128406b848a1a9435681850e01016e02d814100c3061c762405b86b60d4c02d806100cb0cf402e406183fe061c1ac835b06a640147ef812f1cfa013c7fb81f305c61f3441f80612032007c2c2901680c301ac0c283c5075240740b385ee80bf0d641ad80bc80b70b3402d8ffd05923f7a02dc2c7058a3f6a020c44d0081014e184829124a1013e14b873a805b1a340878023238a00b2022c6e320e901068a1844d20fe0b248b3403f8dd20144381403380a24ba2017c08f07b500b614682b8801b08242e185cc800b00fc01680051ca200bc7668ec700660034713868f0c1e1a2434a817502ee3b64a238ea100823b4c2c6858b169a0114239878d102221d48ec87330e8d01160028e51009e1d0a020c03f005a0014728800d1c4e511c750802f1d9a00cc75f81771db213940208dcb1d8e013c2c083f7008a37fc07994830e8600bc7668ec7000a394406c8db50f0e1e2c76b880d0156080c7378edd0de20ab2022c0051ca2372c76383f70b0203640198ebf001a389c02780af0f0e1e2c76b922f101a07640558107040608a4737829504da3b72020c02d007e025c9a1403f800a394400680451c4d00b60028e51001a00fc713400580663afc0178ecd078a3b1c0068e270082013c2d385a5029e014c72180ef000a372c01680d501161d343a5876700b6379c06f804903ce1d6c1d68077282d016e006817f1c4d00160198ebf005e3b340028ed3078a014c721805f04ba0e249158fb109de347c2c8805a80bf00cc75f802f1d9a001476983c500a6390c205805b0b220b84405872b25a9016e0068e2703063b62029c0331d7e00bc76683c5001a389c029847b05c2164c2c88ed9090e3b0c3f4941d0c46194c91e934b292d014e0178ecd001a389c0298593288a037c0088de7285a063476c40539d8e3b4c02d857f00a5016e0068e271db206344458de680a700cc75f802f1d9a053c1e28ec70b4a168c2c882e104e212646e58ec301aa0fdc1d684ad072a379c3f79055100e504a017c00d1c4e014c728802f01d603bc0328dfe805f014c728802f1d8e0ee40068e270082169c2d2805b00c2390c0438de7019e161402f882510561d2c40680b90112112c6e583e72a1d021e76380531ca2016c030888b1c8501de1f3941d1d85018603b8dff005e0ee403082df1da501861dc80331d7e00347138041009e169c2d28585098220943a580870116018203bc00d1c4e01dc76994651c86060c0bf8ed91bce037c1e14077805e0034713804f0af25194721817f1bce01dc412861e80ef003471380410b4e1694081874a805f0034713802f005a37fc6e5934b1bce05fc032405b80a6394476380331d7e0034713847b0902120c02d8ed91d86379c1df8623016638d40bf818b0836390c75d8a891da6023401780771bfd02362bc80cf077200347138041009e36d4a328dff08da027c6e5950f28960d441f38243049a521433f8ea080b70034713848100b63b6203bc0531ca200b46e580e3006239bc0a380331d7e003471384831d8614e4a0582050d050196a328e4280c3509c6e540539d8e0ee40068e270b0e01846ff8065001a389c017805302e6379c02d804f105e1302030cec70b0e0ee40068e2702d605cc0bb8e431bce3b6404e94471da63a849a58dcb005a0fdc2dd805280b700cc75f800d1c4e11ec24193e11d8500ce0068e270b4a1684019805b1d9a0ed4095837b1bfe0f9c76383f31b96503c2968de702e6394202dcec700b637fc01985a50b420ecc325837b08e20f9c1f98ed31b9600140308e50800b038c002406582ee3b62030c00d1c4e503c022405b9d8e16842d2803300c20dec1f3814b001a389c1f98dcb0a5a1df4728803f82d6390a019c061007e39443ef803300a700347138041009e05ac0b98e431bce511c75080d700ca07ac0fc81f11d123b7473781a9241d01160b98de6807f00cc02280531d9a11bc6ff81470efa00fc721405380c21f843b587df0fc600cc0068e270082013c2d385a51d8e016c06380e701be038c0328ea11bce372c02981f703e202a40448e891d4e39bc114874b014e03ac6ff405b9d8e053c03087e30fde00cc2d285a300b63b0c1c9841b083e4c7c6f3405b8fbe1fac0068e270082013c2d185a1078226740f38065019e036c6f38ea10ede016c76e406187663b1a022c7df0ef200347138045268e37fa022c7e30066003471380410b4e169472c80e901e61d2c0828e42807f1f8c0068e270082169c2d280ef0161003601f800d1b6e37fa006c03f00c23b640068ebf009e168c991847b008a1fc441386d71d86128476683b508de12fc2b68ec6808b00fc0708e4301da003475f80330b4e16942d087e502563b342508ec3008a0eac3a6837b011a022c1f38de70652372a030c03f0282003475f85a3024a4f3c99186351d8637fc23d8ecd075e0a847cd8116807f394401f80c51d9900fe01f93cf1bfe003475f804f076a11bc08b87e50fbe209c3bc84bf093e11ec03b403fa79e37fc0068ebf0b4600fc76683b50ae211bc08b8ed90fc61f7c3f78779093e042472180e91c9e149c23d82a11d8500fe31a80a0801b3b1c006803f1ca2161c2ba812d1d9900fe0728e43279e37fc01f8ea11b6a4c8c92880250046007407d80611dba04840948ea7031e1e54a068775024d0186991847b0282) (ReplayFast.packedGroup 6 0xe13e800f0046175c0f18001008209fc00d807104f2030400880f1086e030c001834b001200341f6802f0e0a00540a98e4f119a43547df816d214900be94988cd06d50036061801100fe056c949800d0a5e074c5a3400da0da028c031829918b61d0462e400980060d2c13f80c10046003c020827d00e203c421b80c3000209e4008813f06d60024a04815b1199000e008827f008209f4038800f0006008c07880c1086e030c28a81611c9e007c45d800c8003008c13e801b00020fe4060800f008209fc03880f1086e00c413e801b00020fe4001804104fe01c4008802f0a2900c606187052526007c1a387b9001b04542b984388003006c007804104fe09f403880f1000609e40008011090a1c1425785fd0c060034065838501fa4842000c64d0006010413f827d00e209e406080110a2a0f644938413000205240de402f87b209e406085fd0c0600044938819035500b63888420804b0b9c012402986ba01041af402584f2070a011c04104fe09f403887b50007000c13f827d004a010400d8071001e09e4011814b090a00b49954023808209fc13e8071001e004400f802303d22d82011c00304f2010400d827d0046003c13f8071003e017401292930022014c08d80290bbe26fc83b402980a61b8c295931b113a2074029874103ca2d4a011c68d0bfa0e0a001c0250036003c13e827900220d2c014802f27f20514034801502460f14212802301f617140e48002805f010c3378041005e0d2c13f827d00e20044018802f069609fc13e8041003601c400780c123ba0ad433c88bb0091010e017834b04fe09f4020807100223acc018c249022a15fca74402f808e0d2c13f827d004a0104038800f038a53640218145005e536412488bb006100be01780be808f0d2c0128041003609e419a87c127ee21f4021c64d00d20f14a458a66806303c421c856b07d900a61a58025008209fc13e801b00e2003c13c814b090a005419f83e1281206f49f184ef281204fc0088d1f04690096020857b04fe09f4038801e803b06842cf401b84fa09fc020807104fe011c301842507c20bb41a78355001e0044020801b27060c1c18586a50d5a1ae407f931303360dcc01492bb02ba145496a8248803709fc02382ed05ce0d3c1aa800f04f20044020801d003602d430184250182094c99f80250dea1bec17994490839009603c843b081228cc5a680f700e6460a00ec0470c0610941f082ed05ce0304008811101ea0094011801d01e6099426a86b30086094c05f8030808701e4288838700960f2c1d3843500aa013200dc27f008e180c173834f06aa003c13c80110082006c03c81c5078a10ec00f85c51e5e096446087411a2a2dda00dc27f008e180c1f082ed05ce0d3c1aa827d04f20044020851b06fe19342098f2f078a14e43a2843b146603dc8c090cd2212461c8bf85b3015e03640fa801a806338bc402400f8dd209fc13e819f001e0bb40cd86a5008e0e649128603069e0d544f18279034608f4010847b002201042128307006200e451987bb04c500c607b820f230243348c19109226a461c09d80d9006207d4021944080ab1ee401c404d81ee083c7db90cd02da4282007c00f04fa09fc0cf80210082007c45d8038801f09fc13e819f0e0a06040c9898b0c0619e433b82450dd2278c13c81a3047a0084060801100820d2c007815b135a11a4052811f169a38a41a38081009a18dc0af843d0a4223340f0404d800206d4026836e801f09f413f819f0e0a19e40c086770182003c442805504fe09f40cf8705030212bc0078873068e4f3c33c80c10cee02041a5824504f2068c010801100820c3431b838103b63d8407c82731466177c15f822a801f09f413f819f0e0a03040c081930c061ba44f181a30042004402084a902a6019c25486790cee02042178553068e0004182800f021901061a98e0b002201040c3805396222c243a08b0e809f014c38d804f06320c545d24053975e32e41898c5a809f05e4625402d8b8a00b2024c33f010a020a020c041028e0182020c35b00d60194024835b07f2014c1ac835327060c1c92294590612004402781872ada0944a258099119a1cc42bf8573008213840dc405380220d4c1ac804f030e039c1ad8291060e4914ab6944504a2233439885850d3d013e0708052809300441a98e0b00ca0d6c1a9804906b2457c02e804f244a44b40eb82791642061c03b87a704c61d043ee8ca8809f0d6c073827d03261dcc0a7899c80930174032818706b20d6c1a9826b00b6017c02482872a961f643eb92531b1e022404381d11cfa4894936804f0cce4a8c64981010325021e07380868113039c95c9225010f0b04128404980924ae49129267164101260738087009e081473e8048810f31a4635874118d90126128913502824c8c0eb804907322c8202dc05b030e0d4c0438077053231a463587411c1631b2043c18701ce0b0402e8077042e01940c3835304d6021c0e89225257209e43d382630dba14c470e408780b60a6409a8065030e0d641ad8353010e0b242de87770f9e0b8c24781fb21f6451c1ac835b04f20222043c0e720be021ca228704810f07b414c813505c61f249178793117a40dc4458f6f010e41649eb81d50452512c7904087810e02262fe81ce810f08a41238f2101924d1203bc35906b60e0c0c2889880bf)) (q (ReplayFast.packedGroup 6 0x193c0d6807b04ee113c57540098bfa179c00188bb002208440048187004200343338023001e2bf45878b0b002e0fac57240238bea17f4000801116ea2dec1f58af703122c8200bc0010311003e33381d70f3e215c9378757113a09a490980b7055e51ac127400d842217d42fe8003000200445be8b2516fe2de433183eb03122bea004c5f50bfa179c00188bb0022002c20b8005001214bc292852b0a6221bc0d38b6080130044002800916fe4b4c5bd40098a0a00243a08b7c8013198c3cf884f24de210c3a8889d2582484c57d8b7928e603f2002c1511649000e06080110dca382c9d3936d1d1a0cbc28e800306a20d340c380130bce17d4006954d000a017458f80cd15fa2ad411c802b15ce046401e4005802e01744468023062e0014007801f00621414013800925561afc5ba402796023ad4583402395660024562401780ba0056587800916f50036006866d26da0004aad8b12801b19b4000955b00190026143821700110036011828700ba085c705832f0026179c2fa8b330013198c0eb879f08ca5472001c6e51d1a4e9c008806f0012152ca78800d00062cac00a8c1f1802307460d86bf0b42248c5944015802a01bc9b6800929e2000c595801b001a000400880170622207caa6804f10ce0a1c1818d3a802f005405d800d00de0024a7880031656006c3728e8d0a961474705832f274e004400b8003004701bc57f4017955a015c08d87db256a34ec6988d350f0622544a6858303290056037800929e2000c595801b001a1b947468557182a32f401180571a39000e00d800d001253c43728e8d0aae152c00a8023000635146128d5700ae331a001c0150046006c006800929e21b9474685571c160cbc3368001002e009ca9883670bce017410b80030fb24ac40ef4017802a006c00686e51d1a00242ab93a7002201040198c29184e005c60140419aba332400b8d608067003400a8023001253c43728e8d0aae4e9c008803300ae352c00b8d46806700543728e8d0012155c5804027970e2f1c5d380571799008e00686e51d1a00242ab936d00020044188881f2a9a047418a8313179d005600a80090dca3a342a5801e803700042fa8682802b003400a863f0b4200c402e4015801a0024a7886e51d1a152c705832f0cda4e9c0008011002a006c01186431586193ca988d670bce009c282860b006230cc4548c4480630f3c3888217254a19a4704402799be361c61f80571b41008e00a800d0e220024a7886e51d1a152c705832f274e084c323802319be361c61f92f7023601144638da08047003400893a70dca3a34004854b002a006c705832f0a0a182c02e83cf254a19a448387fe8037339c6d18c4729aa2ab200ac00d274e00040088311103e5534561831706263292006d36d001253c43728e8d0aae152c9d38001003600346868d0519f6081c341400d80364db40088001001a005200dd36d00ba0024a7886e51d1a155c2a5806f1c160cbc0008caf19ea33bc59586830bea00bc590885510ae075c1c792b70eae137200ad36d0022009c00494f10dca3a342ab854b0026179c2fa825516422d3467c88a919fd004e0008682801301bc336936d274e1b9400080110012009c0098015003633cc6848b4b04aa179ca9887010d9e108a00dc01326da004400480270dca3a3428e8023195a32c4009936d0022002401386e51d1a14740118cad000200541b2805d00361afc94b8891256200bc3828051076d00be2f385f52b55008e0378009004500ae2f385f5054e2c84420884d0f3d008e9b68b1280371b94746851d195a4e9c680401585ce0b5c9b6800900ba01bc705832f00021a0c2f385f51642006c00a8165256632ca00dc815256632ba00ac01300021a0c2fa954d05ce4db40088009004e01bc3728e8d0a3a4e9c656802a80134db4000801100120036188881f0019004e9b680010622207c008800daa9a10ea004c06f274e004400484f3001a004c68f8b4b02d21b042838cbf183234a45958aad0b42115401687d680270034004806f27e5003600484f300de1b94746851d1c160cbc9d38011001a347c0b480132672005469b8cc31652168436280d0802b026c27d83d108fa168431f8ccf185e185424a4013965613ec6b2400d801201bc9d380111876366466d8aad0fae16842798d1f169605a43628d83267200b2004c06f0dca3a349d38011001200340098d2d1876360c6cc8cdb155a15642a787d91aa6364c5a587fb2aad004e006806f0dca3a3428e815700264c443ed87550401004e3728e8d0a3a382c197801118120a1c17c8c2e801b01bc3728e8d0a3a382c197800d02ae003c90d8401253a3002006cb4b00de4e9c1d280090dca3a343608723112222243fd9205001a30c461c85590a9e308c61b850f1831003603793a7074a0024705832f0002004c5568c5519a600cc40f400980de1b94746851d1c160cbc9d38011001200340078b4b29722c1a007c64307a23b9a006c6e51d1a1474705832f0022003499c847d0a26085c1438c08801b004461d8cdb02361b94746851d1c160cbc0088217155a015c02287d703a20b4435981bb1b3500260048cc3183e4a1c6964009801230040be8cbe8013002460e8c190d7e06ea004c11b042e015c6ee8045118e34aa001c2f7255e0a14572400180b209e4008801b0002000c1a3832d0051) (ReplayFast.packedGroup 5 0x16d404885fd169d003e27981870b3e13cc0c3859b2ace006400b8187000213cc01184bb0b36034c2fa851d06c60cbc001956700320084aa8800f053e11540e6889d103a122c08d8aff0a0e2c3a011c18701221bf400e40178a920772007d4cd16fd00360088593015a13cc25d801900422d4c5af8b3508aa0004abd868305b22dda003c05d000e2bac0068af100062bec0088af9002e1d0400f800f00422bbc572845b2ae5005e0088af9001a2bc427f84f915d2005600c801e800f001c00a400f80062bec36e8ae4800f000c57d8741003e0034578800315f61c6c00c83ff004200040c38ae915ea2bbc00386bf10120c441b8400d802a003c00b91f315de000c57d8543001a1d64a3580190a925074a07884915d10036001800d15f5005e0018afb00222be4006801115f2061c056400f801e00560088af8801f003c577800315f60084006400f80062bec0068aeb15da000c57d871b0cca11540c38ae508fe12ec003400d8e82007a005c2e70002002c1b280290442000c1a382890d55002e000868306360c4417380010006179c2fa834706c6061c0018011000a11d4006800b0e820052006cb25162200ec5be4009801246ac2b791a8801316142b991ac800b000c006800b001200440078005002e008c59b4017a4e6000c45d800b0002030474b864d263e359c0f1801716222d1c5be852f0176075c7d78fad01e215841a683510dd211747d58fa903620c7c1908afa802f49cc000864d1ace078c74b931f0332000c0058011002e0d343a080010c9a359c74b800300222c3c5bd8e67168a4cb4a268ac702aa129cabe90d9291e072a00bc8bb0016014c3a08b7b2a2e2d12007c003001a002c0048001001e2c9457e8667004e227c958802f0d05003e00188bb0002005c0078b1115f62cdc141864d0026359c2f385fd16fa1e7c5bc92b3109e0b5c4218301054e06b4564400f8006002c0078003001614c445d823b113e4ac400880130bce1e7c029400f80560044007402b800200442fa866b2ab2008e3a08b34801b00240018187004200645958b371626150c36d83430cce005c3998aff15d2227408d82831b1e0b5448b81d10d662cca004c0010d06000c1f380c10022179c2fa8009001a002c20b80050046198c3cf885524de4adc44e92a5004e2b245a3819d0cde09ec17540278a62484a011cb7d001f1d045bd400d8bea00040088187001e00345bd80231589003e0c3800300020044591834706c61bf40d9400d8042061c2fe85e7000622ec0008011002e00340078b0f1566008e18e83650dfa071a007c283012a4acc08d82d7157a0c741b2400d95f62ac45728aef063a))) (q (q (ReplayFast.packedGroup 4 0x22ac3738b7d16220a1ca514033889e0172008c01100d900be008843a80570044591402780222cd2009c01116ed0026001874105de1c6c00586ef066e0bbc1a3802b000200241b08029029a49f412f80df004d002601582ef0e82002c15283372a964ad444a87d925620d1c000802f0c9a1a0400087410ace00c400486830e36179c37c801b00fa253411140098c5e004c00483570dfa00e2004c5670026180c326801b007e0a2c170800880630004abd402f800255ec177874100160a9419b954b256a2254017894d194e12e469c402f8e823492015c2ef0e82002c15283372a964ad444a871b0cd600042fa8d670be2556431d88b10125003600681a0804f0604341401d8b2602b200dc00106c50016177800500b9005e0c3801c801f006c00784f32ace006400b80271afa26340ee402789e6559c0158027006d00ae2799567001e005c6bc865f005600846b286df00322ca42b38d41079e0e3c29f802f0bce17f489085bf136a01d46ba884f07e20fd4221884322da16d42dc868b0d8e07cc09e8d76805f13cc048402b89e6008a00bc4f3001e006459484ff1696009c00b85e70025009e010866f0a921d642ca846308620e8a00bc00f003200845a48b2909fe2d2c4c68b5516a2190c27985171672220429f83cf109e0da438e884307e2) (ReplayFast.packedGroup 3 0x401087111156095c36d8287002e004c1ff85f10022017200bc00f002e12ec3e38476802b00e400e8b15002a2bf401d80350dce00cc5904015805600dc00f803f015a0054589864300462bf40008037003e003c01d8035007e007458a80cd00561c041b285fd0bea2c5c188851f16420b2c3914015806e005200ec03b006a00dc00f9361164a00ac01e84bb003a2c5c2a1803f0b36152458d810b15f900fe01b8187003d00f601b8017003d00ee01b8021003d00de01b803980062c9201bc741005500b6588828716aa115445586c10f6e00dc01694a30b422df45bc85f30b921b340db870105ae23845f78006806f)) (q (ReplayFast.packedGroup 2 0x8400c8035030e0034000800300460d941888011004e2ca459b959115fd00460c38001001a008c1b2831100360cbc0188003001e004432180130d7e1c8c4478889005a476440494f9002e2c049238b06802f244cac88abb2a862ce2009c00316162de40008187001a003c0118b4f06ca0c44ac840118006) (ReplayFast.packedGroup 1 0x140068009000622ac12b86dd00ba002c00380030002007c00a83470a62100c188802f06c200a431280248013003400f801500120172006c015001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28370 : (runProg 6 (evenMask 217) (s28370,get4 s28370 0) p28370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h87 h91 h96 h104 h106 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28370 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3683,Z7104,(R u1 Z6 1)⟩,⟨(R u68 Z1004 68),(R Z4474 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1950,(R (R Z5210 u87 87) u91 91),Z1950,Z1950⟩,⟨(R u124 Z2707 124),Z6130,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z172 68),Z3854,Z7262,(R u68 Z172 68)⟩,⟨Z1235,Z4644,Z1235,Z1235⟩,⟨Z2196,Z5368,Z2196,Z2196⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),Z6386,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4030 u14 14) u78 78),Z7509,(R u65 Z431 65)⟩,⟨Z1476,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1476,Z1476⟩,⟨Z2359,(R Z5545 u106 106),Z2359,Z2359⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6658 u104 104),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4250 u87 87),(R Z7735 u104 104),(R u15 Z717 15)⟩,⟨(R Z1760 u106 106),(R Z5057 u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2469,Z5791,Z2469,Z2469⟩,⟨Z3462,(R Z6926 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,Z7149,(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),Z4512,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1986,(R Z5259 u87 87),Z1986,Z1986⟩,⟨(R u117 Z2738 117),Z6184,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z225,Z3885,Z7353,Z225⟩,⟨Z1312,Z4702,Z1312,Z1312⟩,⟨Z2224,Z5401,Z2224,Z2224⟩,⟨(R u121 Z2932 121),Z6453,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4133,Z7542,(R (R Z540 u79 79) u91 91)⟩,⟨Z1531,(R (R Z4821 u14 14) u78 78),Z1531,Z1531⟩,⟨Z2403,(R Z5665 u106 106),Z2403,Z2403⟩,⟨(R u64 Z3174 64),Z6755,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4294,Z7769,(R u96 Z804 96)⟩,⟨Z1814,Z5083,Z1814,Z1814⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5838,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3534,Z6950,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3775,Z7189,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1105,(R Z4558 u106 106),Z1105,Z1105⟩,⟨Z2029,(R Z5296 u87 87),Z2029,Z2029⟩,⟨(R u53 Z2760 53),Z6250,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z330 u87 87),(R (R Z3985 u14 14) u78 78),Z7431,(R Z330 u87 87)⟩,⟨Z1340,(R (R Z4761 u14 14) u78 78),Z1340,Z1340⟩,⟨(R Z2267 u60 60),(R Z5447 u91 91),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z2952 57),Z6538,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4171,Z7600,(R u68 Z577 68)⟩,⟨(R u15 Z1572 15),(R (R Z4853 u14 14) u78 78),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u15 Z2419 15),(R Z5715 u106 106),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u64 Z3267 64),(R Z6823 u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z895,(R Z4338 u91 91),Z7824,Z895⟩,⟨(R u68 Z1853 68),Z5113,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2600,Z5970,Z2600,Z2600⟩,⟨Z3575,(R Z7003 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3799,Z7219,(R u4 Z156 4)⟩,⟨Z1150,Z4592,Z1150,Z1150⟩,⟨(R u121 Z2125 121),Z5329,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2818 53),Z6330,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4010 u14 14) u78 78) u106 106),Z7458,(R u68 Z366 68)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R (R Z4782 u14 14) u78 78) u87 87),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2325,(R Z5492 u91 91),Z2325,Z2325⟩,⟨(R u57 Z3014 57),(R Z6578 u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4213 u87 87) u106 106),Z7697,(R (R Z647 u78 78) u79 79)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z4875 u14 14) u78 78),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R Z2451 u79 79),Z5745,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3355,Z6896,Z3355,Z3355⟩⟩,⟨⟨(R Z967 u91 91),Z4380,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1913 117),Z5171,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2662,Z6052,Z2662,Z2662⟩,⟨Z3620,Z7050,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,Z7128,(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),Z4482,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1968,(R (R Z5220 u87 87) u91 91),Z1968,Z1968⟩,⟨(R u53 Z2723 53),Z6140,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3873,(R Z7280 u104 104),(R u1 Z176 1)⟩,⟨(R u121 Z1268 121),Z4654,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,(R Z5376 u106 106),Z2210,Z2210⟩,⟨(R u57 Z2916 57),Z6409,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4044 u14 14) u78 78),Z7522,(R Z462 u14 14)⟩,⟨Z1496,(R (R (R Z4806 u14 14) u78 78) u91 91),Z1496,Z1496⟩,⟨Z2376,Z5560,Z2376,Z2376⟩,⟨Z3105,Z6674,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z721 15),Z4259,(R Z7742 u104 104),(R u15 Z721 15)⟩,⟨(R Z1764 u106 106),(R (R Z5063 u87 87) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u64 Z2473 64),Z5800,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3471,Z6933,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,(R Z7159 u104 104),(R u65 Z34 65)⟩,⟨Z1076,Z4524,Z1076,Z1076⟩,⟨Z2001,(R Z5266 u87 87),Z2001,Z2001⟩,⟨(R u117 Z2742 117),Z6196,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z251,Z3891,Z7367,Z251⟩,⟨Z1317,Z4729,Z1317,Z1317⟩,⟨Z2233,Z5410,Z2233,Z2233⟩,⟨(R u121 Z2936 121),Z6494,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z546,Z4143,Z7569,Z546⟩,⟨(R u96 Z1541 96),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2407,Z5681,Z2407,Z2407⟩,⟨(R Z3207 u128 128),Z6784,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4308,(R Z7782 u104 104),(R u65 Z840 65)⟩,⟨Z1818,(R (R Z5092 u91 91) u106 106),Z1818,Z1818⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5846,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3543,Z6960,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3782,Z7195,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1115,(R Z4565 u106 106),Z1115,Z1115⟩,⟨Z2035,(R Z5302 u87 87),Z2035,Z2035⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6296,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z3990 u14 14) u78 78) u91 91),Z7440,(R u4 Z335 4)⟩,⟨Z1349,(R (R Z4767 u14 14) u78 78),Z1349,Z1349⟩,⟨(R u124 Z2278 124),(R Z5459 u91 91),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 Z2956 57),(R Z6546 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4184,(R Z7620 u104 104),(R u68 Z586 68)⟩,⟨(R u96 Z1633 96),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2429,Z5720,Z2429,Z2429⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u60 60) 64),Z6853,(R u64 (R (R (R Z3290 u32 32) u56 56) u60 60) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u60 60) 64)⟩⟩,⟨⟨Z913,(R Z4346 u91 91),(R Z7837 u104 104),Z913⟩,⟨(R u68 Z1864 68),Z5140,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2610,Z5986,Z2610,Z2610⟩,⟨Z3582,Z7009,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3805,(R Z7242 u104 104),(R u68 Z160 68)⟩,⟨Z1155,Z4602,Z1155,Z1155⟩,⟨Z2141,Z5333,Z2141,Z2141⟩,⟨(R u53 Z2822 53),Z6350,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z387,(R (R Z4016 u14 14) u78 78),(R Z7468 u104 104),Z387⟩,⟨(R u124 Z1436 124),(R (R Z4787 u14 14) u78 78),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2342,(R Z5498 u91 91),Z2342,Z2342⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6592,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4220 u87 87),Z7702,(R Z651 u79 79)⟩,⟨(R u65 Z1689 65),(R (R Z4881 u14 14) u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2456,(R Z5762 u106 106),Z2456,Z2456⟩,⟨Z3373,Z6903,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z973 4),Z4397,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1928,Z5181,Z1928,Z1928⟩,⟨(R Z2689 u56 56),Z6064,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3637,Z7072,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,Z7134,(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),Z4490,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1972 u104 104),(R Z5233 u87 87),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2727 53),Z6154,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3877,Z7298,(R u65 Z206 65)⟩,⟨(R u121 Z1280 121),Z4674,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2215,Z5388,Z2215,Z2215⟩,⟨(R u57 Z2921 57),Z6416,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4048 u14 14) u78 78),Z7527,(R Z490 u106 106)⟩,⟨Z1500,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1500,Z1500⟩,⟨(R Z2395 u106 106),Z5571,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6717,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z727 15),Z4270,(R Z7748 u104 104),(R u15 Z727 15)⟩,⟨Z1787,(R Z5073 u91 91),Z1787,Z1787⟩,⟨Z2487,Z5817,Z2487,Z2487⟩,⟨Z3488,Z6939,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3733,Z7175,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,Z4545,Z1090,Z1090⟩,⟨Z2018,(R Z5277 u87 87),Z2018,Z2018⟩,⟨(R u117 Z2747 117),Z6202,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3966,Z7398,(R Z276 u78 78)⟩,⟨Z1328,(R (R Z4752 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2237,(R (R Z5421 u91 91) u106 106),Z2237,Z2237⟩,⟨(R u121 Z2940 121),Z6502,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4153,Z7584,(R u4 Z555 4)⟩,⟨Z1564,(R (R Z4843 u14 14) u78 78),Z1564,Z1564⟩,⟨(R u15 Z2411 15),Z5688,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u64 Z3221 64),Z6796,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4322 u91 91),Z7794,(R u65 Z851 65)⟩,⟨(R u4 Z1828 4),(R Z5101 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2560,Z5862,Z2560,Z2560⟩,⟨Z3550,Z6977,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3787,Z7199,(R u4 Z148 4)⟩,⟨Z1121,(R Z4572 u106 106),Z1121,Z1121⟩,⟨(R Z2056 u56 56),(R (R Z5317 u91 91) u106 106),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u117 Z2784 117),Z6309,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z3996 u14 14) u78 78),Z7448,(R u4 Z345 4)⟩,⟨Z1364,(R (R (R Z4772 u14 14) u78 78) u87 87),Z1364,Z1364⟩,⟨Z2295,(R (R Z5472 u91 91) u106 106),Z2295,Z2295⟩,⟨(R u121 Z2977 121),Z6552,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4193 u87 87) u91 91),Z7652,(R u68 Z592 68)⟩,⟨(R u96 Z1638 96),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2435,Z5727,Z2435,Z2435⟩,⟨Z3331,Z6866,Z3331,Z3331⟩⟩,⟨⟨Z917,(R Z4361 u91 91),Z917,Z917⟩,⟨(R u53 Z1879 53),Z5147,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2634,Z6002,Z2634,Z2634⟩,⟨Z3587,(R Z7024 u104 104),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,Z7250,(R u68 Z164 68)⟩,⟨(R (R Z1207 u32 32) u56 56),Z4620,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2154,(R Z5353 u106 106),Z2154,Z2154⟩,⟨(R u117 Z2843 117),Z6362,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4021 u14 14) u78 78),(R Z7476 u104 104),(R u65 Z415 65)⟩,⟨Z1448,(R (R Z4791 u14 14) u78 78),Z1448,Z1448⟩,⟨Z2347,(R Z5522 u106 106),Z2347,Z2347⟩,⟨(R u124 Z3086 124),Z6614,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4230 u87 87),Z7709,(R u15 Z709 15)⟩,⟨(R u65 Z1700 65),(R (R Z4887 u14 14) u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,(R Z5772 u106 106),Z2461,Z2461⟩,⟨Z3412,Z6910,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z982 4),Z4402,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1935,(R (R Z5193 u87 87) u91 91),Z1935,Z1935⟩,⟨(R u120 Z2693 120),Z6086,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3644,Z7078,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,Z7140,(R u65 Z26 65)⟩,⟨(R u53 Z1039 53),Z4506,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1976 u104 104),(R Z5250 u87 87),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2732 53),Z6176,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3881,Z7304,(R u65 Z213 65)⟩,⟨Z1300,Z4688,Z1300,Z1300⟩,⟨Z2220,Z5395,Z2220,Z2220⟩,⟨(R u57 Z2928 57),(R Z6426 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z499 15),Z4128,Z7536,(R u15 Z499 15)⟩,⟨Z1518,(R (R Z4817 u14 14) u78 78),Z1518,Z1518⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5653 u106 106),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6739,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z758,Z4286,(R Z7757 u104 104),Z758⟩,⟨Z1799,(R Z5078 u106 106),Z1799,Z1799⟩,⟨(R Z2503 u128 128),Z5826,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3498,Z6943,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3739,Z7181,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1099,Z4552,Z1099,Z1099⟩,⟨(R Z2024 u104 104),(R Z5286 u87 87),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u117 Z2752 117),Z6217,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u15 Z296 15),(R (R Z3980 u14 14) u78 78),Z7414,(R u15 Z296 15)⟩,⟨Z1336,(R (R Z4757 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2241,(R Z5429 u91 91),Z2241,Z2241⟩,⟨(R u121 Z2944 121),Z6520,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4163,(R Z7591 u104 104),(R u4 Z563 4)⟩,⟨Z1568,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1568,Z1568⟩,⟨Z2415,Z5697,Z2415,Z2415⟩,⟨(R Z3258 u128 128),Z6808,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z879,(R (R Z4329 u91 91) u106 106),(R Z7804 u104 104),Z879⟩,⟨(R u4 Z1836 4),Z5106,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2583,Z5954,Z2583,Z2583⟩,⟨Z3568,(R Z6995 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3793,Z7206,(R u4 Z152 4)⟩,⟨Z1126,(R Z4585 u106 106),Z1126,Z1126⟩,⟨(R u57 Z2091 57),(R Z5322 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2788 117),Z6316,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4005 u14 14) u78 78),Z7454,(R u4 Z352 4)⟩,⟨Z1396,(R (R (R Z4776 u14 14) u78 78) u87 87),Z1396,Z1396⟩,⟨Z2319,(R Z5482 u91 91),Z2319,Z2319⟩,⟨(R u57 Z3010 57),Z6557,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4198 u87 87),Z7670,(R Z624 u14 14)⟩,⟨(R u96 Z1646 96),(R (R Z4869 u14 14) u78 78),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2444,Z5736,Z2444,Z2444⟩,⟨Z3341,Z6885,Z3341,Z3341⟩⟩,⟨⟨Z938,(R Z4368 u91 91),Z938,Z938⟩,⟨(R u117 Z1905 117),(R Z5155 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2645,Z6018,Z2645,Z2645⟩,⟨Z3594,Z7038,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3837,Z7254,(R u68 Z168 68)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z4628,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2162,Z5361,Z2162,Z2162⟩,⟨(R u120 Z2898 120),Z6372,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4025 u14 14) u78 78),Z7491,(R u65 Z424 65)⟩,⟨Z1470,(R (R Z4797 u14 14) u78 78),Z1470,Z1470⟩,⟨Z2351,(R Z5532 u106 106),Z2351,Z2351⟩,⟨(R u124 Z3093 124),Z6634,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4245 u87 87),(R Z7720 u104 104),(R u15 Z713 15)⟩,⟨Z1734,(R (R Z4893 u14 14) u78 78),Z1734,Z1734⟩,⟨Z2465,(R Z5781 u106 106),Z2465,Z2465⟩,⟨Z3420,Z6917,Z3420,Z3420⟩⟩,⟨⟨(R u4 Z989 4),Z4418,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1942,(R Z5201 u87 87),Z1942,Z1942⟩,⟨(R u124 Z2700 124),Z6114,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3671,Z7092,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,Z7115,(R u1 Z9 1)⟩,⟨(R u68 Z1006 68),(R Z4476 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1955,(R (R Z5211 u87 87) u91 91),Z1955,Z1955⟩,⟨(R u124 (R u120 Z2709 120) 124),Z6132,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨(R u68 Z173 68),Z3861,Z7268,(R u68 Z173 68)⟩,⟨(R u57 Z1239 57),Z4648,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z5371,Z2198,Z2198⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),Z6392,(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4032 u14 14) u78 78),Z7512,Z436⟩,⟨Z1479,(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106),Z1479,Z1479⟩,⟨Z2360,(R Z5549 u106 106),Z2360,Z2360⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6662 u104 104),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4254 u91 91),Z7736,(R u15 Z718 15)⟩,⟨Z1761,(R (R Z5058 u87 87) u91 91),Z1761,Z1761⟩,⟨(R u64 Z2470 64),Z5794,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3465,Z6928,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3724,Z7150,(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R Z4516 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1990,(R Z5260 u87 87),Z1990,Z1990⟩,⟨(R u117 Z2739 117),Z6190,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z228,Z3886,(R Z7356 u104 104),Z228⟩,⟨Z1313,Z4704,Z1313,Z1313⟩,⟨Z2225,Z5402,Z2225,Z2225⟩,⟨(R u121 Z2933 121),Z6462,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4134,Z7549,(R Z543 u91 91)⟩,⟨Z1535,(R (R Z4824 u14 14) u78 78),Z1535,Z1535⟩,⟨Z2404,(R Z5670 u106 106),Z2404,Z2404⟩,⟨Z3183,Z6760,Z3183,Z3183⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4296,Z7771,(R (R Z806 u78 78) u79 79)⟩,⟨Z1815,Z5087,Z1815,Z1815⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5841,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3538,Z6951,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3776,Z7191,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R Z4560 u106 106),Z1108,Z1108⟩,⟨Z2031,(R Z5297 u87 87),Z2031,Z2031⟩,⟨(R u53 Z2761 53),Z6253,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R (R Z3986 u14 14) u78 78),Z7435,(R (R Z332 u79 79) u87 87)⟩,⟨Z1344,(R (R Z4762 u14 14) u78 78),Z1344,Z1344⟩,⟨(R Z2268 u60 60),(R Z5452 u91 91),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 Z2953 57),Z6541,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4172,Z7601,(R u68 Z580 68)⟩,⟨(R u15 Z1573 15),(R (R Z4854 u14 14) u78 78),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2420 15),Z5717,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),Z6825,(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨Z899,(R Z4340 u91 91),Z7827,Z899⟩,⟨(R u68 Z1854 68),Z5114,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2602,Z5974,Z2602,Z2602⟩,⟨Z3577,Z7004,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3800,(R Z7221 u104 104),(R u4 Z157 4)⟩,⟨Z1151,Z4597,Z1151,Z1151⟩,⟨(R u121 Z2126 121),(R Z5330 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2819 53),Z6334,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4012 u14 14) u78 78) u106 106),Z7459,(R u68 Z371 68)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R (R Z4783 u14 14) u78 78) u87 87),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2332,(R Z5493 u91 91),Z2332,Z2332⟩,⟨(R u57 Z3015 57),(R Z6580 u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4214 u87 87) u106 106),(R Z7699 u104 104),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z4876 u14 14) u78 78),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2452 u79 79),Z5752,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3357,Z6898,Z3357,Z3357⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z4382 u106 106),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u117 Z1914 117),Z5173,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2663,Z6054,Z2663,Z2663⟩,⟨Z3632,Z7053,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,Z7129,(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),Z4484,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1969,(R (R Z5221 u87 87) u91 91),Z1969,Z1969⟩,⟨(R u53 Z2724 53),Z6144,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3874,Z7284,(R u1 Z180 1)⟩,⟨(R u121 Z1270 121),Z4656,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,(R Z5377 u106 106),Z2212,Z2212⟩,⟨(R u57 Z2917 57),Z6410,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4045 u14 14) u78 78),Z7523,(R Z466 u14 14)⟩,⟨Z1497,(R (R (R Z4807 u14 14) u78 78) u91 91),Z1497,Z1497⟩,⟨Z2377,Z5564,Z2377,Z2377⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6678,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4260,Z7743,(R u15 Z722 15)⟩,⟨Z1765,(R Z5064 u87 87),Z1765,Z1765⟩,⟨(R u64 Z2474 64),Z5801,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3472,Z6935,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3729,(R Z7160 u104 104),Z35⟩,⟨Z1077,Z4528,Z1077,Z1077⟩,⟨Z2002,(R (R Z5269 u87 87) u106 106),Z2002,Z2002⟩,⟨(R u117 Z2743 117),Z6197,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3892,Z7373,(R Z254 u14 14)⟩,⟨Z1319,Z4730,Z1319,Z1319⟩,⟨Z2234,Z5411,Z2234,Z2234⟩,⟨(R u121 Z2937 121),Z6496,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4147,Z7578,(R u4 Z548 4)⟩,⟨Z1544,(R (R Z4840 u14 14) u78 78),Z1544,Z1544⟩,⟨(R u15 Z2408 15),Z5682,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3208 u128 128),Z6789,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4310,(R Z7784 u104 104),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),(R Z5094 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5852,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3546,Z6961,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3783,(R Z7196 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1116,(R Z4566 u106 106),Z1116,Z1116⟩,⟨Z2052,(R Z5313 u91 91),Z2052,Z2052⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6298,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z3992 u14 14) u78 78) u91 91),Z7441,(R u4 Z339 4)⟩,⟨Z1355,(R (R (R Z4768 u14 14) u78 78) u87 87),Z1355,Z1355⟩,⟨(R u124 Z2285 124),(R (R Z5465 u91 91) u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6548 u104 104),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4185,Z7627,(R u68 Z587 68)⟩,⟨(R u96 Z1634 96),(R (R (R Z4860 u14 14) u78 78) u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2430,Z5723,Z2430,Z2430⟩,⟨Z3317,Z6856,Z3317,Z3317⟩⟩,⟨⟨Z914,(R Z4348 u91 91),Z7843,Z914⟩,⟨(R Z1865 u104 104),Z5141,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2611,Z5989,Z2611,Z2611⟩,⟨Z3583,(R Z7010 u104 104),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3806,Z7244,(R u68 Z161 68)⟩,⟨Z1182,Z4613,Z1182,Z1182⟩,⟨Z2147,Z5338,Z2147,Z2147⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6354,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4017 u14 14) u78 78),Z7470,(R u1 Z389 1)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R (R Z4788 u14 14) u78 78),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2344,(R Z5502 u91 91),Z2344,Z2344⟩,⟨(R u121 Z3036 121),Z6602,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4224 u87 87),Z7703,(R u15 Z706 15)⟩,⟨(R u65 Z1692 65),(R (R Z4882 u14 14) u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2457 64),(R Z5763 u106 106),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3375,Z6906,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z976 4),Z4398,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1929,Z5185,Z1929,Z1929⟩,⟨(R Z2690 u60 60),Z6070,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3639,Z7073,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,Z7137,(R u65 Z23 65)⟩,⟨(R u53 Z1032 53),Z4494,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1973 u104 104),(R Z5234 u87 87),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2728 53),Z6158,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3878,Z7300,(R u65 Z207 65)⟩,⟨(R Z1282 u91 91),Z4676,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2216,Z5389,Z2216,Z2216⟩,⟨(R u57 Z2922 57),Z6418,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4122 u87 87),Z7531,(R (R Z491 u78 78) u106 106)⟩,⟨Z1505,(R (R Z4814 u14 14) u78 78),Z1505,Z1505⟩,⟨(R (R Z2396 u78 78) u106 106),Z5575,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6718,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4274 u106 106),Z7750,(R u15 Z729 15)⟩,⟨Z1788,Z5074,Z1788,Z1788⟩,⟨Z2493,Z5821,Z2493,Z2493⟩,⟨Z3489,(R Z6940 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3735,Z7177,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,Z4546,Z1093,Z1093⟩,⟨Z2020,(R Z5279 u87 87),Z2020,Z2020⟩,⟨(R u117 Z2748 117),Z6206,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3970,Z7401,(R Z279 u78 78)⟩,⟨Z1330,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1330,Z1330⟩,⟨Z2238,(R Z5423 u91 91),Z2238,Z2238⟩,⟨(R u121 Z2941 121),Z6508,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4154,Z7585,(R u4 Z557 4)⟩,⟨(R u15 Z1565 15),(R (R Z4844 u14 14) u78 78),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2412,Z5691,Z2412,Z2412⟩,⟨Z3237,Z6797,Z3237,Z3237⟩⟩,⟨⟨(R u65 Z854 65),(R Z4324 u91 91),(R Z7797 u104 104),(R u65 Z854 65)⟩,⟨(R u4 Z1831 4),Z5103,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2576,Z5868,Z2576,Z2576⟩,⟨Z3551,Z6987,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3789,Z7202,(R u4 Z149 4)⟩,⟨Z1123,(R Z4581 u106 106),Z1123,Z1123⟩,⟨Z2083,(R Z5318 u91 91),Z2083,Z2083⟩,⟨(R u117 Z2785 117),Z6310,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4001 u14 14) u78 78),Z7449,(R u4 Z346 4)⟩,⟨Z1366,(R (R (R Z4773 u14 14) u78 78) u87 87),Z1366,Z1366⟩,⟨Z2299,(R Z5473 u91 91),Z2299,Z2299⟩,⟨(R u121 Z2979 121),Z6553,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z595,(R (R Z4194 u87 87) u91 91),Z7657,Z595⟩,⟨(R u96 Z1640 96),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2438,Z5730,Z2438,Z2438⟩,⟨Z3335,(R Z6871 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z924,(R Z4362 u91 91),Z924,Z924⟩,⟨(R u53 Z1885 53),(R Z5149 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2635,(R Z6006 u104 104),Z2635,Z2635⟩,⟨Z3589,Z7028,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3830,(R Z7251 u104 104),(R u68 Z165 68)⟩,⟨(R (R Z1208 u32 32) u56 56),Z4624,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2157,Z5354,Z2157,Z2157⟩,⟨(R u117 Z2844 117),Z6364,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4022 u14 14) u78 78),Z7479,(R u65 Z418 65)⟩,⟨Z1452,(R (R Z4792 u14 14) u78 78),Z1452,Z1452⟩,⟨Z2348,Z5524,Z2348,Z2348⟩,⟨(R u124 Z3087 124),Z6618,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4232 u87 87),Z7715,(R u15 Z710 15)⟩,⟨Z1706,(R (R Z4888 u14 14) u78 78),Z1706,Z1706⟩,⟨(R u64 Z2462 64),(R Z5774 u106 106),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3413,(R Z6911 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z984 4),Z4404,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1937,(R Z5194 u87 87),Z1937,Z1937⟩,⟨(R u124 Z2694 124),Z6092,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3647,Z7079,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,Z7142,(R u65 Z27 65)⟩,⟨(R u53 Z1041 53),Z4508,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1977,(R Z5251 u87 87),Z1977,Z1977⟩,⟨(R u53 Z2735 53),Z6178,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3882,Z7317,(R u65 Z214 65)⟩,⟨Z1302,Z4689,Z1302,Z1302⟩,⟨Z2221,Z5396,Z2221,Z2221⟩,⟨(R u57 Z2929 57),(R Z6428 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4129 u91 91),Z7537,(R u15 Z512 15)⟩,⟨(R u96 Z1527 96),(R (R Z4818 u14 14) u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5656,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3158,(R Z6742 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z765 15),Z4288,Z7759,(R u15 Z765 15)⟩,⟨Z1803,Z5079,Z1803,Z1803⟩,⟨(R (R Z2504 u104 104) u128 128),Z5830,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3527,Z6946,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3741,(R Z7182 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1101,(R Z4553 u106 106),Z1101,Z1101⟩,⟨(R Z2026 u104 104),(R Z5290 u87 87),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2753,Z6222,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z301 15),(R (R (R Z3981 u14 14) u78 78) u87 87),Z7420,(R u15 Z301 15)⟩,⟨Z1337,(R (R (R Z4758 u14 14) u78 78) u106 106),Z1337,Z1337⟩,⟨Z2242,(R Z5430 u91 91),Z2242,Z2242⟩,⟨(R u121 Z2945 121),Z6533,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4164,Z7595,(R u4 Z564 4)⟩,⟨(R u15 Z1569 15),(R (R Z4850 u14 14) u78 78),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2416 15),Z5700,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R Z3259 u128 128),Z6809,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z882,(R Z4333 u91 91),(R Z7805 u104 104),Z882⟩,⟨(R u4 Z1837 4),Z5107,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2584,Z5958,Z2584,Z2584⟩,⟨Z3569,Z6996,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3794,Z7215,(R u4 Z153 4)⟩,⟨Z1127,(R Z4586 u106 106),Z1127,Z1127⟩,⟨(R u57 Z2095 57),(R Z5325 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2789 117),Z6318,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4006 u14 14) u78 78),(R Z7455 u104 104),(R u4 Z353 4)⟩,⟨Z1397,(R (R (R Z4777 u14 14) u78 78) u87 87),Z1397,Z1397⟩,⟨Z2320,(R Z5486 u91 91),Z2320,Z2320⟩,⟨(R u57 Z3011 57),Z6560,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z644,(R Z4200 u87 87),(R Z7674 u104 104),Z644⟩,⟨(R u96 Z1649 96),(R (R Z4870 u14 14) u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2448,Z5737,Z2448,Z2448⟩,⟨Z3351,Z6886,Z3351,Z3351⟩⟩,⟨⟨Z941,Z4373,Z941,Z941⟩,⟨(R u117 Z1907 117),Z5158,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2649,Z6042,Z2649,Z2649⟩,⟨Z3595,Z7040,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3839,(R Z7259 u104 104),(R u68 Z169 68)⟩,⟨(R u120 Z1224 120),Z4632,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2189,Z5362,Z2189,Z2189⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),(R Z6378 u104 104),(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4026 u14 14) u78 78),Z7492,(R u65 Z427 65)⟩,⟨Z1471,(R (R Z4798 u14 14) u78 78),Z1471,Z1471⟩,⟨Z2353,Z5536,Z2353,Z2353⟩,⟨(R u124 Z3094 124),Z6642,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4246 u87 87),Z7727,(R u15 Z714 15)⟩,⟨Z1735,(R (R Z4896 u14 14) u78 78),Z1735,Z1735⟩,⟨(R u64 Z2466 64),(R Z5782 u106 106),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3422,Z6921,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z990 4),Z4420,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1945,(R Z5203 u87 87),Z1945,Z1945⟩,⟨(R u124 Z2701 124),Z6118,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3675,Z7096,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3686,Z7119,(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),Z4478,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1957,(R (R Z5214 u87 87) u91 91),Z1957,Z1957⟩,⟨(R u124 (R u120 Z2710 120) 124),Z6134,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3866,Z7275,(R u68 Z174 68)⟩,⟨(R u57 Z1242 57),Z4650,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2200,Z5372,Z2200,Z2200⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),Z6402,(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4041 u14 14) u78 78),Z7513,Z440⟩,⟨Z1487,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1487,Z1487⟩,⟨Z2362,Z5553,Z2362,Z2362⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z6664 u104 104),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4256 u91 91),Z7738,(R u15 Z719 15)⟩,⟨(R Z1762 u106 106),(R Z5059 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u64 Z2471 64),Z5795,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3467,Z6929,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,Z7155,(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),Z4520,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,(R Z5261 u87 87),Z1995,Z1995⟩,⟨(R u117 Z2740 117),Z6192,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3889,Z7359,(R Z249 u14 14)⟩,⟨Z1314,Z4706,Z1314,Z1314⟩,⟨Z2228,Z5406,Z2228,Z2228⟩,⟨(R u121 Z2934 121),(R Z6470 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4136,(R Z7553 u104 104),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1537 96),(R (R Z4825 u14 14) u78 78),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u15 Z2405 15),(R Z5671 u106 106),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3205 u128 128),Z6775,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4305,Z7773,(R u1 Z814 1)⟩,⟨Z1816,(R Z5088 u91 91),Z1816,Z1816⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5842,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3539,Z6952,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3778,Z7192,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1113,(R Z4561 u106 106),Z1113,Z1113⟩,⟨Z2032,(R Z5298 u87 87),Z2032,Z2032⟩,⟨(R u53 Z2762 53),Z6258,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R (R Z3987 u14 14) u78 78),(R Z7438 u104 104),(R (R Z333 u79 79) u87 87)⟩,⟨Z1346,(R (R Z4763 u14 14) u78 78),Z1346,Z1346⟩,⟨(R u124 Z2274 124),(R Z5455 u91 91),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z2954 57),Z6544,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4181,Z7602,(R u68 Z581 68)⟩,⟨(R u96 Z1583 96),(R (R Z4857 u14 14) u78 78),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u15 Z2421 15),Z5718,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u64 (R (R (R Z3286 u32 32) u56 56) u60 60) 64),Z6826,(R u64 (R (R (R Z3286 u32 32) u56 56) u60 60) 64),(R u64 (R (R (R Z3286 u32 32) u56 56) u60 60) 64)⟩⟩,⟨⟨Z908,(R Z4344 u91 91),(R Z7833 u104 104),Z908⟩,⟨(R u68 Z1859 68),(R Z5138 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2607,Z5978,Z2607,Z2607⟩,⟨Z3579,Z7005,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3801,Z7223,(R u4 Z158 4)⟩,⟨Z1153,Z4598,Z1153,Z1153⟩,⟨(R u121 Z2128 121),Z5331,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2820 53),Z6338,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4013 u14 14) u78 78),Z7464,(R u68 Z372 68)⟩,⟨(R u96 Z1431 96),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2334,(R Z5494 u91 91),Z2334,Z2334⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6582,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4216 u87 87) u106 106),Z7700,(R (R Z649 u78 78) u79 79)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z4877 u14 14) u78 78),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2453 u79 79),(R Z5759 u106 106),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3359,Z6901,Z3359,Z3359⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z4388,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u117 Z1917 117),Z5176,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2665,Z6060,Z2665,Z2665⟩,⟨Z3633,Z7065,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,Z7132,(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),Z4486,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1970,(R (R Z5225 u87 87) u106 106),Z1970,Z1970⟩,⟨(R u53 Z2725 53),(R Z6148 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3875,Z7287,(R u1 Z186 1)⟩,⟨(R u121 Z1271 121),Z4668,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2213,(R Z5380 u106 106),Z2213,Z2213⟩,⟨(R u57 Z2918 57),Z6412,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4046 u14 14) u78 78),Z7524,(R Z487 u78 78)⟩,⟨Z1498,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1498,Z1498⟩,⟨Z2382,Z5566,Z2382,Z2382⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6690,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4265,Z7744,(R u15 Z723 15)⟩,⟨Z1771,(R Z5065 u87 87),Z1771,Z1771⟩,⟨Z2481,Z5806,Z2481,Z2481⟩,⟨Z3473,Z6936,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3730,Z7167,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,Z4529,Z1087,Z1087⟩,⟨Z2003,(R (R Z5270 u87 87) u106 106),Z2003,Z2003⟩,⟨(R u117 Z2744 117),Z6198,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z270,(R (R Z3894 u14 14) u78 78),(R Z7384 u104 104),Z270⟩,⟨Z1322,Z4732,Z1322,Z1322⟩,⟨Z2235,Z5417,Z2235,Z2235⟩,⟨(R u121 Z2938 121),Z6498,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4150 u106 106),Z7579,(R u4 Z551 4)⟩,⟨(R Z1551 u78 78),(R (R Z4841 u14 14) u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2409,Z5685,Z2409,Z2409⟩,⟨Z3209,Z6790,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z845 65),(R Z4314 u91 91),Z7788,(R u65 Z845 65)⟩,⟨(R u4 Z1825 4),(R Z5095 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5855,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3547,Z6962,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3784,Z7197,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1118,(R Z4568 u106 106),Z1118,Z1118⟩,⟨(R Z2053 u56 56),(R Z5315 u91 91),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6306,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z3993 u14 14) u78 78),Z7444,(R u4 Z340 4)⟩,⟨Z1358,(R (R (R (R Z4769 u14 14) u78 78) u87 87) u91 91),Z1358,Z1358⟩,⟨(R u124 Z2287 124),(R (R Z5467 u91 91) u106 106),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6549,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4186,Z7640,(R u68 Z589 68)⟩,⟨(R u96 Z1635 96),(R (R (R Z4861 u14 14) u78 78) u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2432,Z5724,Z2432,Z2432⟩,⟨Z3319,Z6860,Z3319,Z3319⟩⟩,⟨⟨Z915,(R Z4350 u91 91),Z915,Z915⟩,⟨Z1871,Z5143,Z1871,Z1871⟩,⟨Z2613,Z5998,Z2613,Z2613⟩,⟨Z3585,Z7012,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3808,Z7245,(R u68 Z162 68)⟩,⟨Z1185,Z4616,Z1185,Z1185⟩,⟨Z2149,Z5339,Z2149,Z2149⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6358,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4018 u14 14) u78 78),(R Z7474 u104 104),(R u1 Z392 1)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2345,(R Z5508 u91 91),Z2345,Z2345⟩,⟨(R u121 Z3037 121),(R Z6606 u104 104),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4226 u87 87),Z7705,(R u15 Z707 15)⟩,⟨(R u65 Z1694 65),(R (R Z4883 u14 14) u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,(R Z5766 u106 106),Z2459,Z2459⟩,⟨Z3376,Z6907,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z978 4),Z4399,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1931,Z5186,Z1931,Z1931⟩,⟨(R (R Z2691 u56 56) u60 60),Z6074,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,⟨Z3641,(R Z7076 u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,Z7138,(R u65 Z24 65)⟩,⟨(R u53 Z1036 53),Z4496,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1974 u104 104),(R Z5247 u87 87),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2729 53),Z6170,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3879,(R Z7301 u104 104),(R u65 Z208 65)⟩,⟨Z1288,Z4685,Z1288,Z1288⟩,⟨Z2217,Z5390,Z2217,Z2217⟩,⟨(R u57 Z2926 57),Z6422,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4124 u87 87),Z7532,(R (R Z492 u78 78) u106 106)⟩,⟨Z1507,(R (R Z4815 u14 14) u78 78),Z1507,Z1507⟩,⟨(R (R Z2397 u78 78) u106 106),Z5576,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6733,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z730 15),Z4278,(R Z7754 u104 104),(R u15 Z730 15)⟩,⟨Z1789,Z5076,Z1789,Z1789⟩,⟨(R (R Z2501 u104 104) u128 128),Z5822,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3493,Z6941,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3737,Z7178,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1097,Z4548,Z1097,Z1097⟩,⟨Z2021,(R Z5283 u87 87),Z2021,Z2021⟩,⟨(R u117 Z2749 117),(R Z6212 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z3977 u14 14) u78 78),Z7402,(R Z280 u78 78)⟩,⟨Z1331,(R (R Z4754 u14 14) u78 78),Z1331,Z1331⟩,⟨Z2239,(R Z5424 u91 91),Z2239,Z2239⟩,⟨(R u121 Z2942 121),(R Z6512 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4158,Z7588,(R u4 Z560 4)⟩,⟨Z1566,(R (R Z4847 u14 14) u78 78),Z1566,Z1566⟩,⟨Z2413,Z5693,Z2413,Z2413⟩,⟨Z3256,Z6798,Z3256,Z3256⟩⟩,⟨⟨Z859,(R Z4326 u91 91),Z7799,Z859⟩,⟨(R u4 Z1833 4),Z5104,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2581,Z5914,Z2581,Z2581⟩,⟨Z3563,Z6989,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3791,Z7203,(R u4 Z150 4)⟩,⟨Z1124,(R Z4583 u106 106),Z1124,Z1124⟩,⟨(R u57 Z2086 57),(R Z5319 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2786 117),Z6312,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4002 u14 14) u78 78),Z7450,(R u4 Z347 4)⟩,⟨Z1367,(R (R (R (R Z4774 u14 14) u78 78) u87 87) u106 106),Z1367,Z1367⟩,⟨Z2316,(R Z5476 u91 91),Z2316,Z2316⟩,⟨(R u121 Z2981 121),Z6554,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z599,(R (R Z4196 u87 87) u91 91),(R Z7661 u104 104),Z599⟩,⟨(R u96 Z1643 96),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2439,Z5731,Z2439,Z2439⟩,⟨Z3337,Z6878,Z3337,Z3337⟩⟩,⟨⟨Z926,(R Z4364 u91 91),Z926,Z926⟩,⟨(R u117 Z1900 117),(R Z5150 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2636,Z6010,Z2636,Z2636⟩,⟨Z3591,Z7031,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3833,Z7252,(R u68 Z166 68)⟩,⟨(R u96 Z1219 96),Z4625,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2160,Z5356,Z2160,Z2160⟩,⟨(R u117 Z2846 117),Z6366,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4023 u14 14) u78 78),Z7480,(R u65 Z421 65)⟩,⟨Z1453,(R (R Z4793 u14 14) u78 78),Z1453,Z1453⟩,⟨Z2349,Z5525,Z2349,Z2349⟩,⟨(R u124 Z3088 124),Z6622,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4234 u87 87),(R Z7718 u104 104),(R u15 Z711 15)⟩,⟨Z1712,(R (R Z4889 u14 14) u78 78),Z1712,Z1712⟩,⟨Z2463,(R Z5777 u106 106),Z2463,Z2463⟩,⟨Z3417,Z6913,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z986 4),Z4414,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1938,(R Z5197 u87 87),Z1938,Z1938⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6110,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,⟨Z3649,Z7085,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,Z7143,(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),Z4509,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1982,(R Z5252 u87 87),Z1982,Z1982⟩,⟨(R u53 Z2736 53),Z6180,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3883,Z7340,(R u65 Z218 65)⟩,⟨Z1305,Z4690,Z1305,Z1305⟩,⟨Z2222,Z5397,Z2222,Z2222⟩,⟨(R u121 Z2930 121),Z6430,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z517,(R Z4130 u91 91),(R Z7540 u104 104),Z517⟩,⟨(R u96 Z1528 96),(R (R Z4819 u14 14) u78 78),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2401,Z5658,Z2401,Z2401⟩,⟨(R u64 Z3170 64),Z6745,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4290,Z7760,(R (R Z784 u14 14) u32 32)⟩,⟨Z1808,Z5080,Z1808,Z1808⟩,⟨(R (R Z2505 u104 104) u128 128),Z5831,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3530,Z6948,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z7184,Z88⟩,⟨Z1102,(R Z4556 u106 106),Z1102,Z1102⟩,⟨(R Z2027 u104 104),(R Z5291 u87 87),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u53 Z2758 53),Z6238,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R (R Z3982 u14 14) u78 78) u87 87),Z7425,(R (R Z328 u79 79) u87 87)⟩,⟨Z1338,(R (R Z4759 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2243,(R Z5443 u91 91),Z2243,Z2243⟩,⟨Z2946,Z6536,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z566 4),Z4166,Z7597,(R u4 Z566 4)⟩,⟨(R u15 Z1570 15),(R (R Z4851 u14 14) u78 78),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u15 Z2417 15),Z5707,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3260 u128 128),Z6810,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z885,(R Z4334 u91 91),Z7812,Z885⟩,⟨(R u4 Z1838 4),Z5108,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2585,Z5962,Z2585,Z2585⟩,⟨Z3570,Z6997,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3795,Z7217,(R u4 Z154 4)⟩,⟨Z1128,(R Z4588 u106 106),Z1128,Z1128⟩,⟨(R u121 Z2121 121),(R Z5326 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2806,(R Z6326 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4008 u14 14) u78 78),Z7456,(R u68 Z361 68)⟩,⟨(R Z1415 u32 32),(R (R (R Z4778 u14 14) u78 78) u87 87),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2321,(R Z5487 u91 91),Z2321,Z2321⟩,⟨(R u57 Z3012 57),Z6561,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z645,(R Z4206 u87 87),(R Z7675 u104 104),Z645⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z4871 u14 14) u78 78),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2449 u79 79),Z5738,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3352,Z6887,Z3352,Z3352⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z4374,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u117 Z1909 117),Z5165,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2660,Z6046,Z2660,Z2660⟩,⟨Z3596,Z7042,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3840,Z7260,(R u68 Z170 68)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z4641,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2193,Z5365,Z2193,Z2193⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z6380 u104 104),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4028 u14 14) u78 78),Z7498,(R u65 Z428 65)⟩,⟨Z1473,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1473,Z1473⟩,⟨Z2354,Z5540,Z2354,Z2354⟩,⟨(R u124 Z3098 124),Z6644,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4248 u87 87),Z7733,(R u15 Z715 15)⟩,⟨Z1736,(R (R Z4897 u14 14) u78 78),Z1736,Z1736⟩,⟨Z2467,(R Z5788 u106 106),Z2467,Z2467⟩,⟨Z3428,Z6923,Z3428,Z3428⟩⟩,⟨⟨(R u68 Z999 68),Z4472,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1946,(R Z5206 u87 87),Z1946,Z1946⟩,⟨(R u124 (R u120 Z2703 120) 124),Z6126,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,⟨Z3677,Z7098,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3689,Z7125,(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),Z4481,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1959,(R (R Z5215 u87 87) u91 91),Z1959,Z1959⟩,⟨(R u53 Z2722 53),Z6138,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z175,Z3868,(R Z7279 u104 104),Z175⟩,⟨(R u57 Z1248 57),Z4652,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R Z5375 u106 106),Z2207,Z2207⟩,⟨(R u57 Z2914 57),Z6406,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4042 u14 14) u78 78),Z7519,(R Z461 u14 14)⟩,⟨Z1495,(R (R (R Z4805 u14 14) u78 78) u91 91),Z1495,Z1495⟩,⟨Z2365,Z5557,Z2365,Z2365⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z6666 u104 104),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u15 Z720 15),Z4258,Z7739,(R u15 Z720 15)⟩,⟨(R Z1763 u106 106),(R Z5062 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2472,Z5796,Z2472,Z2472⟩,⟨Z3470,Z6932,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3726,(R Z7158 u104 104),(R u65 Z33 65)⟩,⟨(R Z1070 u87 87),Z4521,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1998,(R Z5262 u87 87),Z1998,Z1998⟩,⟨(R u117 Z2741 117),Z6193,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3890,Z7366,(R Z250 u14 14)⟩,⟨Z1316,Z4708,Z1316,Z1316⟩,⟨Z2230,Z5407,Z2230,Z2230⟩,⟨(R u121 Z2935 121),Z6493,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4142,(R Z7554 u104 104),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1539 96),(R (R Z4838 u14 14) u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2406,Z5680,Z2406,Z2406⟩,⟨(R Z3206 u128 128),Z6779,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4306,Z7779,(R u1 Z817 1)⟩,⟨Z1817,(R Z5091 u91 91),Z1817,Z1817⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5845,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3540,Z6956,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3780,Z7193,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1114,(R Z4564 u106 106),Z1114,Z1114⟩,⟨Z2034,(R Z5301 u87 87),Z2034,Z2034⟩,⟨(R u53 Z2763 53),Z6262,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z334,(R (R Z3988 u14 14) u78 78),Z7439,Z334⟩,⟨Z1347,(R (R Z4766 u14 14) u78 78),Z1347,Z1347⟩,⟨(R u124 Z2276 124),(R Z5457 u91 91),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 Z2955 57),(R Z6545 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4182,Z7603,(R u68 Z583 68)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z4858 u14 14) u78 78),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2428,Z5719,Z2428,Z2428⟩,⟨(R u64 (R (R (R Z3289 u32 32) u56 56) u60 60) 64),Z6836,(R u64 (R (R (R Z3289 u32 32) u56 56) u60 60) 64),(R u64 (R (R (R Z3289 u32 32) u56 56) u60 60) 64)⟩⟩,⟨⟨Z911,(R Z4345 u91 91),(R Z7834 u104 104),Z911⟩,⟨(R u68 Z1860 68),Z5139,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2608,Z5982,Z2608,Z2608⟩,⟨Z3581,Z7006,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3803,Z7238,(R u68 Z159 68)⟩,⟨Z1154,Z4600,Z1154,Z1154⟩,⟨(R Z2131 u106 106),Z5332,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2821 53),Z6340,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4015 u14 14) u78 78),Z7465,(R u68 Z377 68)⟩,⟨(R u124 (R u96 Z1433 96) 124),(R (R Z4785 u14 14) u78 78),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2336,(R Z5497 u91 91),Z2336,Z2336⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6588,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4217 u87 87),Z7701,(R Z650 u78 78)⟩,⟨(R u1 Z1663 1),(R (R Z4878 u14 14) u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R Z5761 u106 106),Z2454,Z2454⟩,⟨Z3372,Z6902,Z3372,Z3372⟩⟩,⟨⟨Z970,Z4390,Z970,Z970⟩,⟨Z1924,Z5177,Z1924,Z1924⟩,⟨Z2666,Z6061,Z2666,Z2666⟩,⟨Z3635,Z7071,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,Z7133,(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),Z4489,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1971 u104 104),(R Z5229 u87 87),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2726 53),Z6150,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3876,Z7296,(R u65 Z202 65)⟩,⟨(R u121 Z1279 121),Z4672,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2214,Z5383,Z2214,Z2214⟩,⟨(R u57 Z2920 57),Z6414,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4047 u14 14) u78 78),(R Z7525 u104 104),(R (R Z488 u78 78) u106 106)⟩,⟨Z1499,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1499,Z1499⟩,⟨Z2388,Z5570,Z2388,Z2388⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6692,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4266,Z7745,(R u15 Z725 15)⟩,⟨Z1782,(R Z5071 u87 87),Z1782,Z1782⟩,⟨Z2484,Z5816,Z2484,Z2484⟩,⟨Z3475,Z6937,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3732,Z7173,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,Z4536,Z1088,Z1088⟩,⟨Z2014,(R (R Z5275 u87 87) u106 106),Z2014,Z2014⟩,⟨(R u117 Z2745 117),Z6200,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z3915 u91 91),Z7392,(R Z275 u78 78)⟩,⟨Z1326,(R (R (R Z4751 u14 14) u78 78) u87 87),Z1326,Z1326⟩,⟨Z2236,(R Z5419 u91 91),Z2236,Z2236⟩,⟨(R u121 Z2939 121),Z6500,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4151 u106 106),(R Z7582 u104 104),(R u4 Z554 4)⟩,⟨Z1553,(R (R Z4842 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u15 Z2410 15),Z5686,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3211,Z6793,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),(R Z4316 u91 91),Z7791,(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),(R Z5100 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5856,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3548,Z6968,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3786,Z7198,(R u4 Z145 4)⟩,⟨Z1119,(R Z4570 u106 106),Z1119,Z1119⟩,⟨(R Z2055 u56 56),(R Z5316 u91 91),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6308,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z3994 u14 14) u78 78),(R Z7447 u104 104),(R u4 Z341 4)⟩,⟨Z1363,(R (R (R Z4770 u14 14) u78 78) u87 87),Z1363,Z1363⟩,⟨(R Z2290 u106 106),(R (R Z5471 u91 91) u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6550,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4190 u87 87),Z7643,(R u68 Z590 68)⟩,⟨(R u96 Z1637 96),(R (R (R Z4862 u14 14) u78 78) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2433,Z5725,Z2433,Z2433⟩,⟨Z3323,Z6865,Z3323,Z3323⟩⟩,⟨⟨Z916,(R Z4352 u91 91),Z916,Z916⟩,⟨(R u53 Z1874 53),Z5146,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2623,Z6000,Z2623,Z2623⟩,⟨Z3586,Z7013,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3809,Z7248,(R u68 Z163 68)⟩,⟨(R Z1205 u56 56),Z4617,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2151,Z5352,Z2151,Z2151⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6361,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4020 u14 14) u78 78),(R Z7475 u104 104),(R u1 Z398 1)⟩,⟨Z1447,(R (R Z4790 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2346,Z5521,Z2346,Z2346⟩,⟨(R u121 Z3039 121),Z6610,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4228 u87 87),Z7708,(R u15 Z708 15)⟩,⟨(R u65 Z1698 65),(R (R Z4884 u14 14) u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2460 64),(R Z5768 u106 106),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3380,Z6908,Z3380,Z3380⟩⟩,⟨⟨(R u4 Z980 4),Z4400,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1933,Z5192,Z1933,Z1933⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z6078 u104 104),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,⟨Z3642,Z7077,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R Z7139 u104 104),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),Z4505,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1975,(R (R Z5248 u87 87) u106 106),Z1975,Z1975⟩,⟨(R u53 Z2731 53),Z6174,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3880,Z7303,(R u65 Z212 65)⟩,⟨Z1299,Z4686,Z1299,Z1299⟩,⟨Z2219,Z5392,Z2219,Z2219⟩,⟨(R u57 Z2927 57),Z6424,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z493,Z4126,(R Z7533 u104 104),Z493⟩,⟨Z1509,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1509,Z1509⟩,⟨(R Z2398 u78 78),Z5586,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6734,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z731 15),Z4282,(R Z7756 u104 104),(R u15 Z731 15)⟩,⟨Z1797,Z5077,Z1797,Z1797⟩,⟨(R Z2502 u104 104),Z5823,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3495,Z6942,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3738,Z7179,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1098,Z4549,Z1098,Z1098⟩,⟨Z2023,(R Z5285 u87 87),Z2023,Z2023⟩,⟨(R u117 Z2751 117),Z6214,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z281,(R (R Z3978 u14 14) u78 78),Z7408,Z281⟩,⟨Z1335,(R (R Z4756 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2240,(R Z5425 u91 91),Z2240,Z2240⟩,⟨(R u121 Z2943 121),Z6518,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4162,Z7589,(R u4 Z561 4)⟩,⟨(R u15 Z1567 15),(R (R Z4848 u14 14) u78 78),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2414 15),Z5696,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3257,Z6803,Z3257,Z3257⟩⟩,⟨⟨Z864,(R Z4328 u91 91),Z7800,Z864⟩,⟨(R u4 Z1834 4),(R Z5105 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2582,Z5927,Z2582,Z2582⟩,⟨Z3566,Z6992,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3792,Z7205,(R u4 Z151 4)⟩,⟨Z1125,(R Z4584 u106 106),Z1125,Z1125⟩,⟨(R u57 Z2089 57),(R Z5320 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2787 117),Z6314,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4004 u14 14) u78 78),Z7453,(R u4 Z351 4)⟩,⟨Z1394,(R (R (R Z4775 u14 14) u78 78) u87 87),Z1394,Z1394⟩,⟨Z2318,(R Z5481 u91 91),Z2318,Z2318⟩,⟨Z2999,Z6556,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z615 15),(R Z4197 u87 87),Z7663,(R u15 Z615 15)⟩,⟨(R u96 Z1644 96),(R (R Z4868 u14 14) u78 78),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2441,Z5733,Z2441,Z2441⟩,⟨Z3339,Z6884,Z3339,Z3339⟩⟩,⟨⟨Z935,(R Z4366 u91 91),Z935,Z935⟩,⟨(R u117 Z1903 117),(R Z5152 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2639,Z6014,Z2639,Z2639⟩,⟨Z3593,Z7037,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3835,Z7253,(R u68 Z167 68)⟩,⟨(R u96 Z1222 96),Z4626,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2161,Z5358,Z2161,Z2161⟩,⟨(R u120 Z2892 120),Z6370,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4024 u14 14) u78 78),Z7483,(R u65 Z422 65)⟩,⟨Z1469,(R (R Z4794 u14 14) u78 78),Z1469,Z1469⟩,⟨Z2350,Z5530,Z2350,Z2350⟩,⟨(R u124 Z3092 124),(R Z6630 u104 104),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4236 u87 87),(R Z7719 u104 104),(R u15 Z712 15)⟩,⟨Z1729,(R (R Z4892 u14 14) u78 78),Z1729,Z1729⟩,⟨(R u64 Z2464 64),(R Z5778 u106 106),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3418,Z6914,Z3418,Z3418⟩⟩,⟨⟨(R u4 Z987 4),Z4416,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1939,(R Z5200 u87 87),Z1939,Z1939⟩,⟨(R u120 Z2698 120),Z6112,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3651,Z7086,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3721,Z7145,(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),Z4510,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1984,(R Z5256 u87 87),Z1984,Z1984⟩,⟨(R u117 Z2737 117),Z6182,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3884,Z7350,(R u65 Z219 65)⟩,⟨Z1310,Z4692,Z1310,Z1310⟩,⟨Z2223,Z5398,Z2223,Z2223⟩,⟨(R u121 Z2931 121),Z6450,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z523,(R Z4132 u91 91),Z7541,Z523⟩,⟨(R u96 Z1530 96),(R (R Z4820 u14 14) u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2402,(R Z5664 u106 106),Z2402,Z2402⟩,⟨(R u64 Z3172 64),Z6751,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4292,Z7763,(R u96 Z803 96)⟩,⟨Z1813,Z5081,Z1813,Z1813⟩,⟨(R (R Z2506 u104 104) u128 128),Z5837,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3531,Z6949,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3763,Z7185,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1103,(R Z4557 u106 106),Z1103,Z1103⟩,⟨(R Z2028 u104 104),(R Z5292 u87 87),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u53 Z2759 53),Z6242,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R (R Z3984 u14 14) u78 78) u87 87),Z7430,(R Z329 u79 79)⟩,⟨Z1339,(R (R Z4760 u14 14) u78 78),Z1339,Z1339⟩,⟨Z2264,(R Z5446 u91 91),Z2264,Z2264⟩,⟨(R u57 Z2951 57),Z6537,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4170,(R Z7599 u104 104),(R u68 Z574 68)⟩,⟨Z1571,(R (R Z4852 u14 14) u78 78),Z1571,Z1571⟩,⟨Z2418,(R Z5708 u106 106),Z2418,Z2418⟩,⟨(R Z3261 u128 128),Z6821,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z888,(R Z4336 u91 91),(R Z7819 u104 104),Z888⟩,⟨(R u68 Z1848 68),Z5109,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2598,Z5966,Z2598,Z2598⟩,⟨Z3574,Z6998,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3797,Z7218,(R u4 Z155 4)⟩,⟨Z1135,Z4589,Z1135,Z1135⟩,⟨(R u121 Z2123 121),Z5328,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2817 53),(R Z6328 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4009 u14 14) u78 78) u106 106),Z7457,(R u68 Z365 68)⟩,⟨(R Z1418 u60 60),(R (R (R Z4779 u14 14) u78 78) u87 87),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2323,(R Z5488 u91 91),Z2323,Z2323⟩,⟨(R u57 Z3013 57),Z6570,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4212 u87 87),Z7688,(R (R Z646 u78 78) u79 79)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z4874 u14 14) u78 78),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R Z2450 u79 79),Z5741,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3353,Z6888,Z3353,Z3353⟩⟩,⟨⟨(R Z966 u87 87),Z4377,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1911 117),Z5170,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2661,Z6050,Z2661,Z2661⟩,⟨Z3613,Z7044,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3841,Z7261,(R u68 Z171 68)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z4642,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2194,Z5366,Z2194,Z2194⟩,⟨(R u120 (R Z2908 u104 104) 120),Z6382,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4029 u14 14) u78 78),Z7503,(R u65 Z430 65)⟩,⟨Z1474,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1474,Z1474⟩,⟨Z2356,(R Z5542 u106 106),Z2356,Z2356⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z6654 u104 104),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4249 u87 87),Z7734,(R u15 Z716 15)⟩,⟨Z1750,(R (R Z4903 u14 14) u78 78),Z1750,Z1750⟩,⟨(R u64 Z2468 64),Z5789,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3446,Z6925,Z3446,Z3446⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4473 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1949,(R Z5207 u87 87),Z1949,Z1949⟩,⟨(R u120 Z2704 120),Z6129,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3682,Z7099,Z3682,Z3682⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28370 ok28370)
