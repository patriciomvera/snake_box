import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s23254 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1116994971095728186) (lf 155659) (lf 155659)) (node (lf 34637904994343) (lf 8855446060660679245876) (lf 34637904994343) (lf 34637904994343)) (node (lf 135804250415303) (lf 15234940950) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 936849882932035640) (lf 8121147447) (lf 8121147447))) (node (node (lf 94567463469188) (lf 1135033558995271782) (lf 94567463469188) (lf 94567463469188)) (node (lf 93696104730989123407855654) (lf 927843783860142138) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843297) (lf 15235334214) (lf 1843297) (lf 1843297)) (lf 3260681)) (node (node (lf 14563877013) (lf 1008900880974168108) (lf 14563877013) (lf 14563877013)) (node (lf 12349472928) (lf 1144040757645852748) (lf 12349472928) (lf 12349472928)) (node (lf 136905372803241) (lf 6125057700878335901710) (lf 136905372803241) (lf 136905372803241)) (lf 3514795)) (node (node (lf 1368103) (lf 9371909855430677545006) (lf 1368103) (lf 1368103)) (node (lf 114912858267791) (lf 1144046255204073562) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911023) (lf 96767761055776) (lf 16040911023) (lf 16040911023)) (lf 810743599364210734))) (node (node (node (lf 1597587) (lf 138547525812300) (lf 1597587) (lf 1597587)) (node (lf 11879702701) (lf 1144016568389681206) (lf 11879702701) (lf 11879702701)) (node (lf 12691792317210438467608) (lf 1022439171941974048) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13872496543863466164312) (lf 15570108478) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5436088337) (lf 7895990184446622285868) (lf 5436088337) (lf 5436088337)) (node (lf 16711622809) (lf 1035930175722438714) (lf 16711622809) (lf 16711622809)) (node (lf 1013431976446263456) (lf 16846225512) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457325)) (node (node (lf 4093861901) (lf 9298276000423524368428) (lf 4093861901) (lf 4093861901)) (node (lf 118211393151171) (lf 1135020364117262414) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941731) (lf 6936696429023057936404) (lf 1941731) (lf 1941731)) (lf 3539307)) (node (node (lf 7046766629) (lf 8855473078959908634670) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192777) (lf 9372026978707803340900) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085497268139327664) (lf 7674593222366639472676) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 1116988374025961518))) (node (node (node (lf 1237127) (lf 1135024762768031830) (lf 1237127) (lf 1237127)) (node (lf 3959873587) (lf 1135024762163740726) (lf 3959873587) (lf 3959873587)) (node (lf 6107586587) (lf 137999849865254) (lf 6107586587) (lf 6107586587)) (lf 1040507)) (node (node (lf 10403094675) (lf 94564040228908) (lf 10403094675) (lf 10403094675)) (node (lf 4094124085) (lf 113255738097740) (lf 4094124085) (lf 4094124085)) (node (lf 8707908163813707907236) (lf 6936696424625011425292) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359035)) (node (node (lf 10805764239) (lf 1116988373153005614) (lf 10805764239) (lf 10805764239)) (node (lf 14564270279) (lf 1035945568885227606) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 9932619796) (lf 8389533805) (lf 8389533805)) (lf 3424633)) (node (node (lf 3959791659) (lf 7896044232040197341236) (lf 3959791659) (lf 3959791659)) (node (lf 1728595) (lf 1022420478901846028) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 8191291207615796346916) (lf 2056439) (lf 2056439)) (lf 1080962875541815348))) (node (node (node (lf 1384601) (lf 1080987064797626464) (lf 1384601) (lf 1384601)) (node (lf 103915996995733) (lf 1135039055815114806) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332690001999) (lf 1022424880169648188) (lf 53332690001999) (lf 53332690001999)) (lf 14093884496544365527102)) (node (node (lf 963853893275631750) (lf 94564040409132) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16980091053) (lf 126450683035724) (lf 16980091053) (lf 16980091053)) (node (lf 66527500755045) (lf 7674638245168773726220) (lf 66527500755045) (lf 66527500755045)) (lf 3244369)) (node (node (lf 1319057) (lf 1080959575597350958) (lf 1319057) (lf 1319057)) (node (lf 5167996941) (lf 9372081014206750490710) (lf 5167996941) (lf 5167996941)) (node (lf 7584211047) (lf 114359276273686) (lf 7584211047) (lf 7584211047)) (lf 3539327)) (node (node (lf 33538124849165) (lf 7896134304032744914996) (lf 33538124849165) (lf 33538124849165)) (node (lf 118761350267028) (lf 16845488142) (lf 118761350267028) (lf 118761350267028)) (node (lf 8389566517) (lf 8191291208715307974694) (lf 8389566517) (lf 8389566517)) (lf 126452897726518)))) (node (node (node (node (lf 1138821) (lf 1135009369739460666) (lf 1138821) (lf 1138821)) (node (lf 34637770711055) (lf 9371972909123995729972) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609976631447) (lf 1022413882771505178) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798679) (lf 8191291218610912624696) (lf 7986798679) (lf 7986798679))) (node (node (lf 11745239183) (lf 1144046255673950320) (lf 11745239183) (lf 11745239183)) (node (lf 1515577) (lf 9150512904345811009594) (lf 1515577) (lf 1515577)) (node (lf 53332690018385) (lf 1044959922079203408) (lf 53332690018385) (lf 53332690018385)) (lf 3260687)) (node (node (lf 1269787) (lf 1116987273641672748) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 1144050653250650188) (lf 13624713411) (lf 13624713411)) (node (lf 9150634525732254580904) (lf 91268994875406) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457381)) (node (node (lf 127005338427555) (lf 1080959575597465646) (lf 127005338427555) (lf 127005338427555)) (node (lf 8191291231262545068174) (lf 8486529217773582450784) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 10737926176) (lf 1974385) (lf 1974385)) (lf 95666571755566))) (node (node (node (lf 172037) (lf 113258623877198) (lf 172037) (lf 172037)) (node (lf 16174686383) (lf 125351037075510) (lf 16174686383) (lf 16174686383)) (node (lf 16711885015) (lf 1022408385884373028) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456473) (lf 8560262135479863541828) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11879456911) (lf 9297942734051098345516) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124558541550600218) (lf 1144016568389943354) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 811043) (lf 6936642381429482881036) (lf 811043) (lf 811043)) (lf 3457327)) (node (node (lf 4093911061) (lf 6862999539014284247086) (lf 4093911061) (lf 4093911061)) (node (lf 8486430125394151096454) (lf 9298167932724164952142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958115) (lf 87970862596116) (lf 1958115) (lf 1958115)) (lf 3441009)) (node (node (lf 11879653543) (lf 9372026949020989390894) (lf 11879653543) (lf 11879653543)) (node (lf 123709085573321) (lf 9298240003512342544486) (lf 123709085573321) (lf 123709085573321)) (node (lf 958515) (lf 8560081973902582349860) (lf 958515) (lf 958515)) (lf 1144009971790233646))) (node (node (node (lf 1106053) (lf 123154228576346) (lf 1106053) (lf 1106053)) (node (lf 12550824083) (lf 131948912263222) (lf 12550824083) (lf 12550824083)) (node (lf 794715) (lf 16845684774) (lf 794715) (lf 794715)) (lf 2089211)) (node (node (lf 12013723795) (lf 837764093791649836) (lf 12013723795) (lf 12013723795)) (node (lf 8389107771) (lf 1080977167783411788) (lf 8389107771) (lf 8389107771)) (node (lf 57731273252903) (lf 87970325725196) (lf 57731273252903) (lf 57731273252903)) (lf 3506491)) (node (node (lf 14966546583) (lf 7896044228741662457902) (lf 14966546583) (lf 14966546583)) (node (lf 15638012101) (lf 1144031961552732246) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 127553281785876) (lf 7315693645) (lf 7315693645)) (lf 3375485)) (node (node (lf 11745468587) (lf 8855274923874838855732) (lf 11745468587) (lf 11745468587)) (node (lf 6107586627) (lf 1022431474018287628) (lf 6107586627) (lf 6107586627)) (node (lf 2056419) (lf 6936804525309719674918) (lf 2056419) (lf 2056419)) (lf 1144013270325116980))) (node (node (node (lf 1006739467) (lf 1135030260460388448) (lf 1006739467) (lf 1006739467)) (node (lf 103915996881045) (lf 1144052852273938486) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364451415) (lf 1022439173821022268) (lf 69825364451415) (lf 69825364451415)) (lf 140204511772894)) (node (node (lf 3825410071) (lf 1144008871808434220) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705591) (lf 139646433181772) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500738633) (lf 101164465455116) (lf 66527500738633) (lf 66527500738633)) (lf 3473751)) (node (node (lf 11208532131) (lf 7896134300734210031662) (lf 11208532131) (lf 11208532131)) (node (lf 5167947789) (lf 1117015860944044122) (lf 5167947789) (lf 5167947789)) (node (lf 8523735143) (lf 6125057707475405668378) (lf 8523735143) (lf 8523735143)) (lf 837764097616855084)) (node (node (lf 103915728511141) (lf 9298086853637220974644) (lf 103915728511141) (lf 103915728511141)) (node (lf 134154915709076) (lf 1022420479438716948) (lf 134154915709076) (lf 134154915709076)) (node (lf 2040053) (lf 7231952435987167510576) (lf 2040053) (lf 2040053)) (lf 138547525812278)))) (node (node (node (node (lf 1138823) (lf 8926216268) (lf 1138823) (lf 1138823)) (node (lf 792729753094504590) (lf 9372080995515052818484) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8191327264458147414166) (lf 1022431474957811738) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 12616974396) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892968591) (lf 1144050653854679160) (lf 13892968591) (lf 13892968591)) (node (lf 11511025036863824265240) (lf 8265105217603160948794) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287299617) (lf 1044959922616074328) (lf 53332287299617) (lf 53332287299617)) (lf 3293463)) (node (node (lf 102264984453258) (lf 8855446056262632734764) (lf 102264984453258) (lf 102264984453258)) (node (lf 1613893) (lf 8855401038958056620110) (lf 1613893) (lf 1613893)) (node (lf 892971) (lf 103363622961166) (lf 892971) (lf 892971)) (lf 3424615)) (node (node (lf 1035923583082487942) (lf 8412724199592309817390) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8781650092016033906830) (lf 8855473106447699329120) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510992432) (lf 8191327234213792120864) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 927837189676056622))) (node (node (node (lf 1220741) (lf 1026933973664432206) (lf 1220741) (lf 1220741)) (node (lf 11879686289) (lf 139646433067062) (lf 11879686289) (lf 11879686289)) (node (lf 16711950553) (lf 1022424878559035428) (lf 16711950553) (lf 16711950553)) (node (lf 1121531563521933528) (lf 118761215164496) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14026940557) (lf 810742496966901804) (lf 14026940557) (lf 14026940557)) (node (lf 103916399583387) (lf 9150611983537613340730) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859747) (lf 8559955859918876213260) (lf 1859747) (lf 1859747)) (lf 3424565)) (node (node (lf 499745) (lf 8264952088618760306734) (lf 499745) (lf 499745)) (node (lf 5436416069) (lf 9371981930616901648462) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 90169885884436) (lf 1859787) (lf 1859787)) (lf 3359091)) (node (node (lf 12416524453) (lf 837768490630168628) (lf 12416524453) (lf 12416524453)) (node (lf 132506252353737) (lf 9372081023002843512934) (lf 132506252353737) (lf 132506252353737)) (node (lf 811059) (lf 7231952429390097743908) (lf 811059) (lf 811059)) (lf 837768495663366196))) (node (node (node (lf 1646727) (lf 138546787336197) (lf 1646727) (lf 1646727)) (node (lf 33538930286629) (lf 1035951066443415606) (lf 33538930286629) (lf 33538930286629)) (node (lf 8389402701) (lf 1022420481854636088) (lf 8389402701) (lf 8389402701)) (lf 1139548161054703804)) (node (node (lf 7748434236364146507923) (lf 8264979109117012951084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107757) (lf 117653784674380) (lf 8389107757) (lf 8389107757)) (node (lf 131407277777095) (lf 738667308863750156) (lf 131407277777095) (lf 131407277777095)) (lf 3547567)) (node (node (lf 122056529363094) (lf 8855274920576303972398) (lf 122056529363094) (lf 122056529363094)) (node (lf 5302231115) (lf 9371954913417183887446) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 6936714444521079078934) (lf 7315497005) (lf 7315497005)) (lf 3473789)) (node (node (lf 11745452171) (lf 927840484519936052) (lf 11745452171) (lf 11745452171)) (node (lf 1728659) (lf 15234859020) (lf 1728659) (lf 1728659)) (node (lf 1859763) (lf 8560118003799113007142) (lf 1859763) (lf 1859763)) (lf 113258757996598))) (node (node (node (lf 13624254603) (lf 1117018060839911524) (lf 13624254603) (lf 13624254603)) (node (lf 9002839869819446395028) (lf 1008908577555447866) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101321431) (lf 124808529051710) (lf 15101321431) (lf 15101321431)) (lf 3293443)) (node (node (lf 3825475609) (lf 8855364991469339918380) (lf 3825475609) (lf 3825475609)) (node (lf 12685090993) (lf 1117015860944044108) (lf 12685090993) (lf 12685090993)) (node (lf 136904835916005) (lf 999876089398935564) (lf 136904835916005) (lf 136904835916005)) (lf 3277145)) (node (node (lf 55528894341157) (lf 9298086850338686091310) (lf 55528894341157) (lf 55528894341157)) (node (lf 52232238784527) (lf 1135032458745249882) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735087) (lf 103364428267546) (lf 8523735087) (lf 8523735087)) (lf 1026915281966759980)) (node (node (lf 103915460010125) (lf 9298122882434240004148) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232775721031) (lf 16845537300) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549813) (lf 936845484885524528) (lf 16980549813) (lf 16980549813)) (lf 927843786745823290)))) (node (node (node (node (lf 1204363) (lf 131950321729612) (lf 1204363) (lf 1204363)) (node (lf 1071953480082833550) (lf 1026922976333217846) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 9076798001593970114710) (lf 1022420480244023328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 999906875724562494) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288473615) (lf 783720896786710572) (lf 3288473615) (lf 3288473615)) (node (lf 12416622761) (lf 9298122885732774887482) (lf 12416622761) (lf 12416622761)) (node (lf 123709958062288) (lf 14898978910) (lf 123709958062288) (lf 123709958062288)) (lf 3260711)) (node (node (lf 270363) (lf 9298194935630231552044) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 1008919572671840334) (lf 1630279) (lf 1630279)) (node (lf 811051) (lf 5903651739295679725588) (lf 811051) (lf 811051)) (lf 3359083)) (node (node (lf 3288670247) (lf 9371954891426951331886) (lf 3288670247) (lf 3288670247)) (node (lf 62127843434569) (lf 9372026976508780085344) (lf 62127843434569) (lf 62127843434569)) (node (lf 1085498367919587504) (lf 6789149506826970382372) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1026916381478387758))) (node (node (node (lf 188423) (lf 1144027563976278094) (lf 188423) (lf 188423)) (node (lf 8855234388183685070992) (lf 117653784674358) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 136904298930377) (lf 15235055652) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531562716496056) (lf 127557845188696) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1204243) (lf 9297969755648862617644) (lf 1204243) (lf 1204243)) (node (lf 9224218816401005428890) (lf 9372026955618059157562) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280612) (lf 693631312589963276) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473719)) (node (node (lf 499725) (lf 95663551856686) (lf 499725) (lf 499725)) (node (lf 7047094345) (lf 9372062995410194464846) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 846758097967349780) (lf 1663147) (lf 1663147)) (lf 3539315)) (node (node (lf 15637881001) (lf 1008905279020384308) (lf 15637881001) (lf 15637881001)) (node (lf 1080978823360086160) (lf 1022401787203895308) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056437) (lf 936838887815757860) (lf 2056437) (lf 2056437)) (lf 1026919680013271092))) (node (node (node (lf 1646725) (lf 139646903238746) (lf 1646725) (lf 1646725)) (node (lf 93091568025198314593337380) (lf 1135032458745249846) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1826911) (lf 1022439173552586808) (lf 1826911) (lf 1826911)) (lf 2089087)) (node (node (lf 1237015) (lf 9297996777246626889772) (lf 1237015) (lf 1237015)) (node (lf 139100906021045) (lf 1135024762163740748) (lf 139100906021045) (lf 139100906021045)) (node (lf 8781695141208057757862) (lf 6936723446222775697420) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408207)) (node (node (lf 1318945) (lf 927837185985052718) (lf 1318945) (lf 1318945)) (node (lf 13893197963) (lf 9298239994716249522262) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 103364159832086) (lf 16980484325) (lf 16980484325)) (lf 3408255)) (node (node (lf 33538393350187) (lf 1080962874132234292) (lf 33538393350187) (lf 33538393350187)) (node (lf 14564352149) (lf 1022420479036063758) (lf 14564352149) (lf 14564352149)) (node (lf 8389599349) (lf 936839987327385638) (lf 8389599349) (lf 8389599349)) (lf 123154228576310))) (node (node (node (lf 7453250302387237781643) (lf 1144039658738401380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638441930775) (lf 1116994970222952506) (lf 34638441930775) (lf 34638441930775)) (node (lf 14967038159) (lf 15235317828) (lf 14967038159) (lf 14967038159)) (lf 3547567)) (node (node (lf 12416393367) (lf 8265105209906579554348) (lf 12416393367) (lf 12416393367)) (node (lf 103366442483872) (lf 1080989262411497548) (lf 103366442483872) (lf 103366442483872)) (node (lf 136905372803301) (lf 8560262104693537964044) (lf 136905372803301) (lf 136905372803301)) (lf 3473755)) (node (node (lf 8412490009117514285188) (lf 8412679163596036030510) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100949364644900102929465414) (lf 1135033558256894042) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194319) (lf 114359544709146) (lf 16175194319) (lf 16175194319)) (lf 1116987274514333740)) (node (node (lf 8707709976289488486540) (lf 1080962874132348980) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038939215151126) (lf 1022424877619511318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 114361021104176) (lf 2023543) (lf 2023543)) (lf 1026922978682372154))))) (node (node (node (node (node (lf 286731) (lf 1135009369000722437) (lf 286731) (lf 286731)) (node (lf 26941189316623) (lf 9298167918430513791028) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441649815) (lf 16845553686) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 999900278654746680) (lf 8523800679) (lf 8523800679))) (node (node (lf 94567664820356) (lf 1144040758115811430) (lf 94567664820356) (lf 94567664820356)) (node (lf 93696104730989123407855638) (lf 8265069188806141919290) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338137) (lf 16845946950) (lf 6510338137) (lf 6510338137)) (lf 3293449)) (node (node (lf 12416458905) (lf 1026915279752085548) (lf 12416458905) (lf 12416458905)) (node (lf 103366442483872) (lf 1117024657037197388) (lf 103366442483872) (lf 103366442483872)) (node (lf 9150666052579048063176) (lf 7674584203072756809742) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375461)) (node (node (lf 56628540203047) (lf 1008901980485795886) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813078204559) (lf 1135043453861691482) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718415) (lf 101165807632416) (lf 17114718415) (lf 17114718415)) (lf 95661135872005))) (node (node (node (lf 1597603) (lf 139646903238732) (lf 1597603) (lf 1597603)) (node (lf 132503030849709) (lf 113254932774966) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691900407449987383320) (lf 1044959918857977888) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 13872496543863466164280) (lf 7969930296323065118788) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5436219409) (lf 783720899202629676) (lf 5436219409) (lf 5436219409)) (node (lf 1116994424494424216) (lf 1080966172667232314) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123709555343520) (lf 5682263784414951669772) (lf 123709555343520) (lf 123709555343520)) (lf 3522861)) (node (node (lf 221197) (lf 9372062976718496792620) (lf 221197) (lf 221197)) (node (lf 127007486173379) (lf 1144027563506221134) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056429) (lf 720657308400746516) (lf 2056429) (lf 2056429)) (lf 3285391)) (node (node (lf 7046832169) (lf 9298194936729743179822) (lf 7046832169) (lf 7046832169)) (node (lf 101553310987325458780586000) (lf 9298276031209849946212) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974965) (lf 8560036937906308562980) (lf 974965) (lf 974965)) (lf 1135002771930857477))) (node (node (node (lf 1368199) (lf 1135024762902249558) (lf 1368199) (lf 1368199)) (node (lf 12550840499) (lf 123151745499190) (lf 12550840499) (lf 12550840499)) (node (lf 104576584825607806998102042) (lf 1022425978204897318) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1007707)) (node (node (lf 12013707411) (lf 1008900880973873196) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860085) (lf 1008919572671742028) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003056068993060733092) (lf 720652910354235404) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391803)) (node (node (lf 14966595735) (lf 1135002771930923054) (lf 14966595735) (lf 14966595735)) (node (lf 15638012103) (lf 1080981565830021206) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 107762072190996) (lf 7584194637) (lf 7584194637)) (lf 3449251)) (node (node (lf 3959808043) (lf 837768492777685044) (lf 3959808043) (lf 3959808043)) (node (lf 6107619411) (lf 76972458229772) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 114360215797796) (lf 2023651) (lf 2023651)) (lf 1116991672560844852))) (node (node (node (lf 1646745) (lf 1135030259721961477) (lf 1646745) (lf 1646745)) (node (lf 103916265447589) (lf 1144046255204073526) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701911) (lf 1022425979681292348) (lf 69825498701911) (lf 69825498701911)) (lf 115457101795695841518534718)) (node (node (lf 1253401) (lf 1008900880974053420) (lf 1253401) (lf 1253401)) (node (lf 139100905971885) (lf 131948912263244) (lf 139100905971885) (lf 139100905971885)) (node (lf 66528037642343) (lf 8560081960708442816524) (lf 66528037642343) (lf 66528037642343)) (lf 3342673)) (node (node (lf 15100813457) (lf 1116988373153185838) (lf 15100813457) (lf 15100813457)) (node (lf 5436448837) (lf 1026943867054456922) (lf 5436448837) (lf 5436448837)) (node (lf 8523751535) (lf 6936696432321592819738) (lf 8523751535) (lf 8523751535)) (lf 783720902088310828)) (node (node (lf 90673421238059478307651620) (lf 927840485325258804) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 134154915823764) (lf 1022405086275698708) (lf 134154915823764) (lf 134154915823764)) (node (lf 7852564533) (lf 114360350015526) (lf 7852564533) (lf 7852564533)) (lf 131950321729590)))) (node (node (node (node (lf 1204357) (lf 1144016568860000314) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122169894) (lf 9298194940028278063156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804653068487) (lf 1022418280818081818) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798647) (lf 114361557975096) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892722831) (lf 1135043453861691397) (lf 13892722831) (lf 13892722831)) (node (lf 66524279136309) (lf 9298086856935755857978) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288977) (lf 15235416144) (lf 6510288977) (lf 6510288977)) (lf 3162391)) (node (node (lf 6107389979) (lf 1135001672419590188) (lf 6107389979) (lf 6107389979)) (node (lf 13624729795) (lf 1144052852273938508) (lf 13624729795) (lf 13624729795)) (node (lf 9150666052579047833768) (lf 8560081961807954444302) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3539301)) (node (node (lf 783718705347707014) (lf 1116988373153300526) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8781587041621250719886) (lf 8855464099248444571744) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129722695761) (lf 7969930276531855818784) (lf 62129722695761) (lf 62129722695761)) (lf 837765197128482862))) (node (node (node (lf 303109) (lf 113258758094926) (lf 303109) (lf 303109)) (node (lf 132503030849681) (lf 126450682921014) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564384921) (lf 747687706351681572) (lf 14564384921) (lf 14564384921)) (node (lf 136905775456441) (lf 127556503011396) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14026940559) (lf 9371729710346070769708) (lf 14026940559) (lf 14026940559)) (node (lf 94905178115550791936065562) (lf 8855446063959214129210) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1876195) (lf 666609714825691148) (lf 1876195) (lf 1876195)) (lf 3522863)) (node (node (lf 270357) (lf 810743595539005486) (lf 270357) (lf 270357)) (node (lf 8486466154191170060422) (lf 9371954909019137376334) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056431) (lf 6125057704176870785044) (lf 2056431) (lf 2056431)) (lf 3457393)) (node (node (lf 12416524455) (lf 9298276001523035996206) (lf 12416524455) (lf 12416524455)) (node (lf 132506252353743) (lf 9372026979807314968678) (lf 132506252353743) (lf 132506252353743)) (node (lf 974947) (lf 96768029491236) (lf 974947) (lf 974947)) (lf 1144009971319816199))) (node (node (node (lf 1187975) (lf 125353251864666) (lf 1187975) (lf 1187975)) (node (lf 837768498751226002) (lf 136347495645238) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8389353549) (lf 11811971120) (lf 8389353549) (lf 8389353549)) (lf 2056379)) (node (node (lf 14161207443) (lf 7600896322462261133356) (lf 14161207443) (lf 14161207443)) (node (lf 4094074925) (lf 1117005965339246668) (lf 4094074925) (lf 4094074925)) (node (lf 108203214782563847118798918) (lf 6125057699778824273932) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522875)) (node (node (lf 14966546575) (lf 837765194242801710) (lf 14966546575) (lf 14966546575)) (node (lf 14564335817) (lf 8412724221582542372950) (lf 14564335817) (lf 14564335817)) (node (lf 7315693613) (lf 6051225692985136201750) (lf 7315693613) (lf 7315693613)) (lf 3391869)) (node (node (lf 12550774955) (lf 9150422829054728552500) (lf 12550774955) (lf 12550774955)) (node (lf 6107586579) (lf 1022435872064864268) (lf 6107586579) (lf 6107586579)) (node (lf 2056403) (lf 828753595062485030) (lf 2056403) (lf 2056403)) (lf 1144013270459334708))) (node (node (node (lf 9597722763) (lf 1144037459580928096) (lf 9597722763) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 927843783054819386) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 69825364451407) (lf 15235252284) (lf 69825364451407) (lf 69825364451407)) (lf 140204511707358)) (node (node (lf 5972893719) (lf 927836087278747692) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705583) (lf 1026943867054456908) (lf 69823216705583) (lf 69823216705583)) (node (lf 66528037642313) (lf 846753699920838668) (lf 66528037642313) (lf 66528037642313)) (lf 3490135)) (node (node (lf 12013854883) (lf 927837186790375470) (lf 12013854883) (lf 12013854883)) (node (lf 100344827885064449117683724) (lf 1135030259721961562) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927759) (lf 90170288537626) (lf 7449927759) (lf 7449927759)) (lf 94566926090284)) (node (node (lf 97318390243469) (lf 963869282344288308) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 1022435872601735188) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 101166881374256) (lf 16712114357) (lf 16712114357)) (lf 139646903238710)))) (node (node (node (node (lf 1204359) (lf 123154228576332) (lf 1204359) (lf 1204359)) (node (lf 1071953480082866342) (lf 102259682132022) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9076798002144061571222) (lf 1022435873004388378) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 107764756545596) (lf 16712130775) (lf 16712130775))) (node (node (lf 7600842263877932630150) (lf 1144052852273938437) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94300641405253634983526424) (lf 8412679170193105797178) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123710025179345) (lf 15235481688) (lf 123710025179345) (lf 123710025179345)) (lf 3244321)) (node (node (lf 2214813717) (lf 9298167914032467279916) (lf 2214813717) (lf 2214813717)) (node (lf 11953832472922519257092) (lf 9150548944137946316878) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909411) (lf 1044913185855356942) (lf 909411) (lf 909411)) (lf 3457383)) (node (node (lf 1035923583015338118) (lf 8486511175887282241582) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712209) (lf 9298194964217533874272) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 118757993938976) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 963865986829303854))) (node (node (node (lf 1351813) (lf 1026933973798649934) (lf 1351813) (lf 1351813)) (node (lf 16174686381) (lf 113255738097718) (lf 16174686381) (lf 16174686381)) (node (lf 15101272217) (lf 936838889090973732) (lf 15101272217) (lf 15101272217)) (node (lf 1121531563521933496) (lf 122059750096976) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11879587985) (lf 8264952087519248678956) (lf 11879587985) (lf 11879587985)) (node (lf 1126003273486450858) (lf 9298185936127558189114) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1876069) (lf 81373255860236) (lf 1876069) (lf 1876069)) (lf 3473717)) (node (node (lf 4093812749) (lf 9297969756748374245422) (lf 4093812749) (lf 4093812749)) (node (lf 5973286981) (lf 9298239990318203011150) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 747678906165018644) (lf 1859755) (lf 1859755)) (lf 3391859)) (node (node (lf 15637749925) (lf 98961147215924) (lf 15637749925) (lf 15637749925)) (node (lf 132506252353681) (lf 9372081028500401651824) (lf 132506252353681) (lf 132506252353681)) (node (lf 679987) (lf 101166076067876) (lf 679987) (lf 679987)) (lf 98964972601396))) (node (node (node (lf 1187973) (lf 138547391594586) (lf 1187973) (lf 1187973)) (node (lf 33538930286613) (lf 1135030259721961526) (lf 33538930286613) (lf 33538930286613)) (node (lf 794701) (lf 1022424879901212728) (lf 794701) (lf 794701)) (lf 139105000128700)) (node (node (lf 1220629) (lf 8412553061706957799468) (lf 1220629) (lf 1220629)) (node (lf 12685107381) (lf 1008923970718318668) (lf 12685107381) (lf 12685107381)) (node (lf 128108608413863) (lf 7674584201973245181964) (lf 128108608413863) (lf 128108608413863)) (lf 3178821)) (node (node (lf 122056529363086) (lf 9150422825756193669166) (lf 122056529363086) (lf 122056529363086)) (node (lf 6107537483) (lf 9371972927815693402198) (lf 6107537483) (lf 6107537483)) (node (lf 16175177957) (lf 7674593214670058078230) (lf 16175177957) (lf 16175177957)) (lf 3539325)) (node (node (lf 12550758563) (lf 98962086920244) (lf 12550758563) (lf 12550758563)) (node (lf 14430134467) (lf 16845471756) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 846767993571999782) (lf 1728691) (lf 1728691)) (lf 117656804573238))) (node (node (node (lf 10403045515) (lf 1135032459349426276) (lf 10403045515) (lf 10403045515)) (node (lf 9002857884217955877012) (lf 1026922976333365306) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140202833862863) (lf 122052435230782) (lf 140202833862863) (lf 140202833862863)) (lf 3416479)) (node (node (lf 5972959257) (lf 9298086849239174463532) (lf 5972959257) (lf 5972959257)) (node (lf 12685090977) (lf 1135030259721961548) (lf 12685090977) (lf 12685090977)) (node (lf 136905372803303) (lf 9395748876) (lf 136905372803303) (lf 136905372803303)) (lf 3293529)) (node (node (lf 88255274378863047984037892) (lf 9371873826633658515502) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 52232104534087) (lf 1144039658134208602) (lf 52232104534087) (lf 52232104534087)) (node (lf 7449731119) (lf 882790193923866650) (lf 7449731119) (lf 7449731119)) (lf 1035922481221517356)) (node (node (lf 6936768500368374268044) (lf 9371909858729212428340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106488855) (lf 1022401787874983958) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007269) (lf 999895880608235568) (lf 2007269) (lf 2007269)) (lf 102263507599418)))) (node (node (node (node (lf 1335435) (lf 136348368306252) (lf 1335435) (lf 1335435)) (node (lf 1071952929991475342) (lf 1080966172666970166) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1777753) (lf 1022425977802244128) (lf 1777753) (lf 1777753)) (node (lf 1144050661371723990) (lf 999913472794427454) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 5435957263) (lf 6862972516317008347180) (lf 5435957263) (lf 5435957263)) (node (lf 12416622745) (lf 9371909862027747311674) (lf 12416622745) (lf 12416622745)) (node (lf 1013431976446263456) (lf 15235530846) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3309863)) (node (node (lf 1812111373) (lf 9371981911925203976236) (lf 1812111373) (lf 1812111373)) (node (lf 56630687948871) (lf 1026933971449757774) (lf 56630687948871) (lf 56630687948871)) (node (lf 614443) (lf 6936669407425293664276) (lf 614443) (lf 614443)) (lf 3391851)) (node (node (lf 3825541159) (lf 8855464071760653877294) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192783) (lf 9372081019704308629600) (lf 62128917192783) (lf 62128917192783)) (node (lf 8892402629997261095088) (lf 6936723459416915230756) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 1026916381612605486))) (node (node (node (lf 319495) (lf 1144027564110495822) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 1035945568885194806) (lf 1466419) (lf 1466419)) (node (lf 136904298930329) (lf 16845668388) (lf 136904298930329) (lf 136904298930329)) (lf 1121530463204868280)) (node (node (lf 1543675923) (lf 9371756731943835041836) (lf 1543675923) (lf 1543675923)) (node (lf 1126002723126591642) (lf 9298276008120105762874) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 107598678076771388835266596) (lf 7674539165976971395084) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522871)) (node (node (lf 10805797015) (lf 1008901980485500974) (lf 10805797015) (lf 10805797015)) (node (lf 7047159881) (lf 9372081009808703979598) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023323630321834) (lf 8560136008302017871892) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3252619)) (node (node (lf 8560118009301034123428) (lf 1135006070465806388) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1080987069898670224) (lf 1022405085738827788) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007267) (lf 999889283538468900) (lf 2007267) (lf 2007267)) (lf 1026919680147488820))) (node (node (node (lf 1253521) (lf 1026943869269082208) (lf 1253521) (lf 1253521)) (node (lf 93091568025198314593337364) (lf 1144039658134208566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332690034775) (lf 12348842040) (lf 53332690034775) (lf 53332690034775)) (lf 14093884496544902529118)) (node (node (lf 10256632912558071889926) (lf 9371783753541599313964) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 139100906021037) (lf 1144031961552699468) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076870067985174806694) (lf 747674508118507532) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440975)) (node (node (lf 1297089471455625232) (lf 95663552036910) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 113263322349706) (lf 9372026971011221946454) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906676909) (lf 936831191234363414) (lf 15906676909) (lf 15906676909)) (lf 3441023)) (node (node (lf 33538393350181) (lf 1116991671688069172) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564237461) (lf 1022431474152505358) (lf 14564237461) (lf 14564237461)) (node (lf 8121131109) (lf 999890383050096678) (lf 8121131109) (lf 8121131109)) (lf 123154362794038))) (node (node (node (lf 5167751181) (lf 1080990363332509798) (lf 5167751181) (lf 5167751181)) (node (lf 31339772698647) (lf 1135009369000869946) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114587351) (lf 16845930564) (lf 17114587351) (lf 17114587351)) (lf 3383707)) (node (node (lf 14563877015) (lf 8855401020266358947884) (lf 14563877015) (lf 14563877015)) (node (lf 12617973936) (lf 1135032458745249868) (lf 12617973936) (lf 12617973936)) (node (lf 132506789388489) (lf 122055186694156) (lf 132506789388489) (lf 132506789388489)) (lf 3490139)) (node (node (lf 8412526037914533249156) (lf 8855401021365870575662) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100949364644900102929465358) (lf 1144040757645852762) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 127553684439066) (lf 16175194287) (lf 16175194287)) (lf 1135001673023848492)) (node (node (lf 8707709974640019669132) (lf 1116991671688183860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038389123694614) (lf 1022425977131155478) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523817079) (lf 122057602613296) (lf 8523817079) (lf 8523817079)) (lf 1035930177802911802))))) (node (node (node (node (node (lf 286739) (lf 1135009369605242938) (lf 286739) (lf 286739)) (node (lf 34637904994319) (lf 9371954894725486215220) (lf 34637904994319) (lf 34637904994319)) (node (lf 135804250415255) (lf 1022405086678351898) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 12348538936) (lf 8523800663) (lf 8523800663))) (node (node (lf 1171471) (lf 1144040758250029158) (lf 1171471) (lf 1171471)) (node (lf 93696104703966975552176150) (lf 8412643141396086767674) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510338129) (lf 1022435876628267088) (lf 6510338129) (lf 6510338129)) (lf 3326217)) (node (node (lf 14563942553) (lf 1035922479141044268) (lf 14563942553) (lf 14563942553)) (node (lf 5570601027) (lf 1144046255204073548) (lf 5570601027) (lf 5570601027)) (node (lf 9150666052579048063144) (lf 8560027918612425900046) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391845)) (node (node (lf 88858040197222780681601030) (lf 1026916379263713326) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405532684431) (lf 1144050653250650202) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718383) (lf 846764695037116448) (lf 17114718383) (lf 17114718383)) (lf 95666437537838))) (node (node (node (lf 7158066364012550996100) (lf 963883578881130574) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702697) (lf 6040420406) (lf 11879702697) (lf 11879702697)) (node (lf 15101272279) (lf 15235022880) (lf 15101272279) (lf 15101272279)) (node (lf 13872496543863466033208) (lf 8560226106682844512324) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 9731956877) (lf 8264925065921484406828) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550665770) (lf 1116994970223067194) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 827491) (lf 5903624713299868942348) (lf 827491) (lf 827491)) (lf 3408175)) (node (node (lf 499739) (lf 9372080991117006307372) (lf 499739) (lf 499739)) (node (lf 127008023109831) (lf 8412724217184495861838) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941707) (lf 8191075026037589147668) (lf 1941707) (lf 1941707)) (lf 3375473)) (node (node (lf 7046897705) (lf 9371981913024715604014) (lf 7046897705) (lf 7046897705)) (node (lf 101553901350691461298454544) (lf 9372063007504822370404) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958563) (lf 91270471270436) (lf 958563) (lf 958563)) (lf 1135002772535476270))) (node (node (node (lf 1630343) (lf 1144031962022789206) (lf 1630343) (lf 1630343)) (node (lf 12148170915) (lf 125351037190198) (lf 12148170915) (lf 12148170915)) (node (lf 6510305357) (lf 1022435873809694758) (lf 6510305357) (lf 6510305357)) (lf 1007675)) (node (node (lf 14161191059) (lf 1135001672419295276) (lf 14161191059) (lf 14161191059)) (node (lf 4094124077) (lf 1026933971449659468) (lf 4094124077) (lf 4094124077)) (node (lf 9003074083391570215076) (lf 8191075021639542636556) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440955)) (node (node (lf 14966595727) (lf 1144009971319881774) (lf 14966595727) (lf 14966595727)) (node (lf 14027399365) (lf 1117010363385856086) (lf 14027399365) (lf 14027399365)) (node (lf 7584194605) (lf 114359142055956) (lf 7584194605) (lf 7584194605)) (lf 3473785)) (node (node (lf 3959775267) (lf 8264979113515059462196) (lf 3959775267) (lf 3959775267)) (node (lf 5839151171) (lf 124803965501452) (lf 5839151171) (lf 5839151171)) (node (lf 2023635) (lf 792724798043455526) (lf 2023635) (lf 2023635)) (lf 1135006071070359604))) (node (node (node (lf 1646761) (lf 1135030260326170720) (lf 1646761) (lf 1646761)) (node (lf 103916265447573) (lf 1135043453861691446) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825498701903) (lf 1022431477239513148) (lf 69825498701903) (lf 69825498701903)) (lf 1148555360443678942)) (node (node (lf 1677910037) (lf 1026915279751970860) (lf 1677910037) (lf 1677910037)) (node (lf 1135011022429913260) (lf 136347495645260) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 62129454243881) (lf 96766418878476) (lf 62129454243881) (lf 62129454243881)) (lf 3359063)) (node (node (lf 1843361) (lf 1135002771931103278) (lf 1843361) (lf 1843361)) (node (lf 44535388872717) (lf 1035951066443415642) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211023) (lf 8560009910810986151962) (lf 7584211023) (lf 7584211023)) (lf 810742499852582956)) (node (node (lf 90673421238059478307651596) (lf 8265069185507607035956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1098997070428668052) (lf 1022407285298987028) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16980582645) (lf 127554489745446) (lf 16980582645) (lf 16980582645)) (lf 136348368306230)))) (node (node (node (node (lf 1335429) (lf 1144016568994218042) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169870) (lf 9371981916323250487348) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609976533143) (lf 1022420479841370138) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 122058139484216) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 1135043454465704056) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136297) (lf 9371873833230728282170) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288929) (lf 16846028880) (lf 6510288929) (lf 6510288929)) (lf 3227927)) (node (node (lf 12550627475) (lf 1144008871808548908) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 963883575995449422) (lf 14161600707) (lf 14161600707)) (node (lf 9150666052578913616040) (lf 8560117990604973473806) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359079)) (node (node (lf 8486285992611741450374) (lf 1135002771931217966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125297806) (lf 9298185957018279116896) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129454063665) (lf 8191291205416773091360) (lf 62129454063665) (lf 62129454063665)) (lf 837765192095219719))) (node (node (node (lf 565253) (lf 1008919575154917454) (lf 565253) (lf 565253)) (node (lf 11879686313) (lf 131948912148534) (lf 11879686313) (lf 11879686313)) (node (lf 136904298930391) (lf 1022418281489170468) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641238745) (lf 114362497499206) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805715085) (lf 6862999537914772619308) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124557991190806554) (lf 9298167921729048674362) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892579) (lf 7674512144379207122956) (lf 1892579) (lf 1892579)) (lf 3375413)) (node (node (lf 4093911053) (lf 7896017207143898185774) (lf 4093911053) (lf 4093911053)) (node (lf 1646665) (lf 9298185947122674466894) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 738671706910261268) (lf 1958091) (lf 1958091)) (lf 3482023)) (node (node (lf 15637749927) (lf 9372062977818008420398) (lf 15637749927) (lf 15637749927)) (node (lf 123709085573265) (lf 9298276032309361573990) (lf 123709085573265) (lf 123709085573265)) (node (lf 974931) (lf 6936804524210208047140) (lf 974931) (lf 974931)) (lf 1144009971924451374))) (node (node (node (lf 1253511) (lf 131950321729626) (lf 1253511) (lf 1253511)) (node (lf 1482805) (lf 138546787336246) (lf 1482805) (lf 1482805)) (node (lf 745549) (lf 15235153968) (lf 745549) (lf 745549)) (lf 14020088513050675347516)) (node (node (lf 12013756563) (lf 7896044227642150830124) (lf 12013756563) (lf 12013756563)) (node (lf 68723570810925) (lf 1135020364117164108) (lf 68723570810925) (lf 68723570810925)) (node (lf 108203214782563847118798886) (lf 6789140486433576091660) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309887)) (node (node (lf 87971266216078) (lf 8264979110216524578862) (lf 87971266216078) (lf 87971266216078)) (node (lf 15638077641) (lf 8855446079352376918102) (lf 15638077641) (lf 15638077641)) (node (lf 8389501005) (lf 693636810148102166) (lf 8389501005) (lf 8389501005)) (lf 3416479)) (node (node (lf 11745452195) (lf 9297996781644673400884) (lf 11745452195) (lf 11745452195)) (node (lf 1761491) (lf 1022439170599796748) (lf 1761491) (lf 1761491)) (node (lf 2056371) (lf 7231952430489609371686) (lf 2056371) (lf 2056371)) (lf 102263507337270))) (node (node (node (lf 10403029131) (lf 1035953267547095140) (lf 10403029131) (lf 10403029131)) (node (lf 9002857885867424759972) (lf 963872580610654266) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364418639) (lf 16845865020) (lf 69825364418639) (lf 69825364418639)) (lf 1148555360443678942)) (node (node (lf 2214797333) (lf 8265069181109560524844) (lf 2214797333) (lf 2214797333)) (node (lf 69823216672815) (lf 1035951066443415628) (lf 69823216672815) (lf 69823216672815)) (node (lf 66528037642281) (lf 103363488743436) (lf 66528037642281) (lf 66528037642281)) (lf 3178841)) (node (node (lf 8338730055520019054755) (lf 8265069182209072152622) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1695823) (lf 1144037459110920282) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 96767358402586) (lf 7449927727) (lf 7449927727)) (lf 94566926204972)) (node (node (lf 103915728511117) (lf 8265105214304626065460) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106587207) (lf 1044959918052671508) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549861) (lf 8560136023695180660784) (lf 16980549861) (lf 16980549861)) (lf 139647037456438)))) (node (node (node (node (lf 1335431) (lf 125353251864652) (lf 1335431) (lf 1335431)) (node (lf 8781442908838841073806) (lf 102260621656118) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076770979996205891734) (lf 1044959918455324698) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 114361826410556) (lf 17114783975) (lf 17114783975))) (node (node (lf 1140973581) (lf 1144052852743716988) (lf 1140973581) (lf 1140973581)) (node (lf 11511308765289750265880) (lf 8855401027962940342330) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123710025179297) (lf 16846094424) (lf 123710025179297) (lf 123710025179297)) (lf 3309861)) (node (node (lf 2214813709) (lf 9371954890327439704108) (lf 2214813709) (lf 2214813709)) (node (lf 15369543875) (lf 9298122896727891165262) (lf 15369543875) (lf 15369543875)) (node (lf 909387) (lf 9529966606) (lf 909387) (lf 909387)) (lf 3506535)) (node (node (lf 1384489) (lf 8855446057362144362542) (lf 1384489) (lf 1384489)) (node (lf 53331750412365) (lf 9371981940512506298464) (lf 53331750412365) (lf 53331750412365)) (node (lf 132506789224625) (lf 122056528871456) (lf 132506789224625) (lf 132506789224625)) (lf 95666437832750))) (node (node (node (lf 1613957) (lf 1135020364721520718) (lf 1613957) (lf 1613957)) (node (lf 16174686377) (lf 1008919572671742006) (lf 16174686377) (lf 16174686377)) (node (lf 16711885001) (lf 1022431475628900388) (lf 16711885001) (lf 16711885001)) (node (lf 1121531563521802424) (lf 127557308317776) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14027071633) (lf 8412526040109193527340) (lf 14027071633) (lf 14027071633)) (node (lf 1126003273486450842) (lf 9371972912422530613306) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 57731139018789) (lf 5903651734897633214476) (lf 57731139018789) (lf 57731139018789)) (lf 3522869)) (node (node (lf 172045) (lf 9371756733043346669614) (lf 172045) (lf 172045)) (node (lf 7047028805) (lf 9372026966613175435342) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 96766955749396) (lf 2056395) (lf 2056395)) (lf 3424627)) (node (node (lf 12416589993) (lf 963869282075590708) (lf 12416589993) (lf 12416589993)) (node (lf 1080987069898670280) (lf 9372081032898448162936) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 111830139851395718072385586) (lf 846766894060372004) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 98964972716084))) (node (node (node (lf 1253509) (lf 138546787336199) (lf 1253509) (lf 1253509)) (node (lf 31339638464533) (lf 1144037459110920246) (lf 31339638464533) (lf 31339638464533)) (node (lf 1024097) (lf 1022431476971077688) (lf 1024097) (lf 1024097)) (lf 139105000063164)) (node (node (lf 12147957909) (lf 8855274919476792344620) (lf 12147957909) (lf 12147957909)) (node (lf 12685107373) (lf 1080981565829988428) (lf 12685107373) (lf 12685107373)) (node (lf 9076870068535266394310) (lf 90169349013516) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342661)) (node (node (lf 122056529330318) (lf 9297996778346138517550) (lf 122056529330318) (lf 122056529330318)) (node (lf 6107553867) (lf 8855473100950141190230) (lf 6107553867) (lf 6107553867)) (node (lf 16980517101) (lf 8560036930209727168534) (lf 16980517101) (lf 16980517101)) (lf 3359103)) (node (node (lf 12550758539) (lf 1008905279020564532) (lf 12550758539) (lf 12550758539)) (node (lf 14430134419) (lf 1022401787338113038) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 103365233573926) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 8926216246))) (node (node (node (lf 11476885643) (lf 1135032459483644004) (lf 11476885643) (lf 11476885643)) (node (lf 9002857885867424645268) (lf 1035930175722324026) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101321423) (lf 1859646) (lf 15101321423) (lf 15101321423)) (lf 3482023)) (node (node (lf 5973155865) (lf 9371873825534146887724) (lf 5973155865) (lf 5973155865)) (node (lf 12685025441) (lf 1144037459110920268) (lf 12685025441) (lf 12685025441)) (node (lf 136904835915977) (lf 8191291194421656813580) (lf 136904835915977) (lf 136904835915977)) (lf 3391835)) (node (node (lf 125906229502117) (lf 963865983809404974) (lf 125906229502117) (lf 125906229502117)) (node (lf 43435743043599) (lf 1080990361923141722) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 936833390257618970) (lf 16175194343) (lf 16175194343)) (lf 1035922481355735084)) (node (node (lf 8707709976289488486564) (lf 1008905279020679220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232641470535) (lf 1022405086409916438) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443547829) (lf 11811668016) (lf 16443547829) (lf 16443547829)) (lf 1008908580038639674)))) (node (node (node (node (lf 1597579) (lf 138546787221509) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 1116994970222805046) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 1022431475360464928) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 13959299134) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 783720898263105580) (lf 2214731789) (lf 2214731789)) (node (lf 16711622837) (lf 1008908577555562554) (lf 16711622837) (lf 16711622837)) (node (lf 123709958062240) (lf 16846143582) (lf 123709958062240) (lf 123709958062240)) (lf 3375405)) (node (node (lf 4093861909) (lf 9298239971626505338924) (lf 4093861909) (lf 4093861909)) (node (lf 127007083520195) (lf 1080977167783510094) (lf 127007083520195) (lf 127007083520195)) (node (lf 109412288176133264657432618) (lf 8191048004439824875540) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457387)) (node (node (lf 7046766631) (lf 9298185929530488422446) (lf 7046766631) (lf 7046766631)) (node (lf 62127843434513) (lf 9298194966416557129828) (lf 62127843434513) (lf 62127843434513)) (node (lf 1085498367919390896) (lf 747687702258040868) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1035923580733145134))) (node (node (node (lf 581639) (lf 117656670388310) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 1080981565829988406) (lf 3691421747) (lf 3691421747)) (node (lf 9150593986187843141784) (lf 1022420480646676518) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 2056315)) (node (node (lf 1812111379) (lf 837764092583657516) (lf 1812111379) (lf 1812111379)) (node (lf 1548349) (lf 9372062984415078187066) (lf 1548349) (lf 1548349)) (node (lf 9003074085041039229124) (lf 8191048000041778364428) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277113)) (node (node (lf 10805797007) (lf 1026916379263418414) (lf 10805797007) (lf 10805797007)) (node (lf 13490512069) (lf 1008923970718351446) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 103364025614356) (lf 1941613) (lf 1941613)) (lf 3375481)) (node (node (lf 1400875) (lf 1144013269854765108) (lf 1400875) (lf 1400875)) (node (lf 8855446076609906933904) (lf 1022407284762116108) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007251) (lf 11006361636) (lf 2007251) (lf 2007251)) (lf 1035926879268028468))) (node (node (node (lf 1384593) (lf 1026943869403299936) (lf 1384593) (lf 1384593)) (node (lf 93091568025196665124454420) (lf 1135033558256894006) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332690034767) (lf 15235219512) (lf 53332690034767) (lf 53332690034767)) (lf 14093884496544902529086)) (node (node (lf 10256777027746147745798) (lf 927836086473424940) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12685058221) (lf 123151745499212) (lf 12685058221) (lf 12685058221)) (node (lf 1908841) (lf 8560036924712169029644) (lf 1908841) (lf 1908841)) (lf 3457359)) (node (node (lf 1319065) (lf 1008901980485681198) (lf 1319065) (lf 1319065)) (node (lf 5167996997) (lf 9298276023513268551766) (lf 5167996997) (lf 5167996997)) (node (lf 16980484269) (lf 999881586957074454) (lf 16980484269) (lf 16980484269)) (lf 3473791)) (node (node (lf 26941055082509) (lf 1135006070465986612) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443449493) (lf 1022439170734014478) (lf 16443449493) (lf 16443449493)) (node (lf 8121131061) (lf 1044926379994890278) (lf 8121131061) (lf 8121131061)) (lf 125353251864630))) (node (node (node (lf 774698310208405636) (lf 1117019160351539302) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638307680279) (lf 1144016568389828666) (lf 34638307680279) (lf 34638307680279)) (node (lf 17114587343) (lf 1022431477910601798) (lf 17114587343) (lf 17114587343)) (lf 3178761)) (node (node (lf 10805780629) (lf 9298122878036193493036) (lf 10805780629) (lf 10805780629)) (node (lf 12617973920) (lf 1144039658134208588) (lf 12617973920) (lf 12617973920)) (node (lf 132506789388457) (lf 127552744914956) (lf 132506789388457) (lf 132506789388457)) (lf 3539291)) (node (node (lf 8412526040113556504708) (lf 9150548926545760272430) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100949364644899552838074382) (lf 1117024657037197402) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718439) (lf 6125057710773940551712) (lf 17114718439) (lf 17114718439)) (lf 1144008872278605868)) (node (node (lf 8707709976289488437388) (lf 1135006070466101300) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610110882003) (lf 1022431474689376278) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147495) (lf 127555160834096) (lf 8121147495) (lf 8121147495)) (lf 1035930177937129530))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135009369000722439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637770743823) (lf 9298185932829023305780) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609976631495) (lf 1022407285701640218) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800631) (lf 107764488110136) (lf 8523800631) (lf 8523800631))) (node (node (lf 9961448974183116652550) (lf 1135039056419192944) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730988573316399126) (lf 8855364999165921312826) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510338081) (lf 1022439175163199568) (lf 6510338081) (lf 6510338081)) (lf 3244303)) (node (node (lf 14564139161) (lf 1080958476085837868) (lf 14564139161) (lf 14564139161)) (node (lf 13356277955) (lf 1135043453861691468) (lf 13356277955) (lf 13356277955)) (node (lf 8855486620552901755048) (lf 8560036925811680657422) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424613)) (node (node (lf 88859811084653856798556166) (lf 1035923578652672046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125297862) (lf 1144052852273938522) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040714415) (lf 103364830920736) (lf 16040714415) (lf 16040714415)) (lf 95661135872007))) (node (node (node (lf 106501) (lf 963883579015348302) (lf 106501) (lf 106501)) (node (lf 11879702673) (lf 123151745384502) (lf 11879702673) (lf 11879702673)) (node (lf 14564384969) (lf 16845635616) (lf 14564384969) (lf 14564384969)) (node (lf 113643491687329514818043960) (lf 114362363281476) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10805715087) (lf 8855220876281263800364) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124558541550665754) (lf 1135009369000984634) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843875) (lf 6493920523659648335884) (lf 843875) (lf 843875)) (lf 3440943)) (node (node (lf 2214764557) (lf 810743594062610478) (lf 2214764557) (lf 2214764557)) (node (lf 7896134315035445444742) (lf 8855446074954330406990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941675) (lf 8560009907512451268628) (lf 1941675) (lf 1941675)) (lf 3408241)) (node (node (lf 11342766245) (lf 9298239972726016966702) (lf 11342766245) (lf 11342766245)) (node (lf 101553901350691461164236816) (lf 9372081021903331885156) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958547) (lf 6789194542823244169252) (lf 958547) (lf 958547)) (lf 1135002772669693998))) (node (node (node (lf 79791760605869320014184452) (lf 1144031962157006934) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550824099) (lf 126450683035702) (lf 12550824099) (lf 12550824099)) (node (lf 8389402715) (lf 15235072038) (lf 8389402715) (lf 8389402715)) (lf 2072827)) (node (node (lf 10403111059) (lf 1144008871808253996) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860077) (lf 1035941170838618188) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 8560009903114404757516) (lf 1892455) (lf 1892455)) (lf 3473723)) (node (node (lf 10403111055) (lf 837765193303277614) (lf 10403111055) (lf 10403111055)) (node (lf 14564270277) (lf 1135024762163773526) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 122055723565076) (lf 8389501029) (lf 8389501029)) (lf 3187075)) (node (node (lf 3959775243) (lf 8412553066105004310580) (lf 3959775243) (lf 3959775243)) (node (lf 5839151123) (lf 1022425976460066828) (lf 5839151123) (lf 5839151123)) (node (lf 2023603) (lf 8560081975002093977638) (lf 2023603) (lf 2023603)) (lf 1135006071204577332))) (node (node (node (lf 7379454317793767374980) (lf 1135030259721961479) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 101716973625493) (lf 1144050653250650166) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232909938767) (lf 1022435875286089788) (lf 52232909938767) (lf 52232909938767)) (lf 140204511772910)) (node (node (lf 2214797335) (lf 1135001672419475500) (lf 2214797335) (lf 2214797335)) (node (lf 34638576148527) (lf 138546787336268) (lf 34638576148527) (lf 34638576148527)) (node (lf 66528037642341) (lf 7231952416195958210572) (lf 66528037642341) (lf 66528037642341)) (lf 3424599)) (node (node (lf 2617548835) (lf 1144009971320061998) (lf 2617548835) (lf 2617548835)) (node (lf 5436448781) (lf 1080987063388209242) (lf 5436448781) (lf 5436448781)) (node (lf 7584210991) (lf 87971265249306) (lf 7584210991) (lf 7584210991)) (lf 94566925910060)) (node (node (lf 90673421238057828838834188) (lf 8855364995867386429492) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 134154513055892) (lf 1022418280415428628) (lf 134154513055892) (lf 134154513055892)) (node (lf 16712114405) (lf 6936804530807277813808) (lf 16712114405) (lf 16712114405)) (lf 138547391594550)))) (node (node (node (node (lf 1597573) (lf 117656670355532) (lf 1597573) (lf 1597573)) (node (lf 91277957943849737030778894) (lf 9372026952319524274228) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061571270) (lf 1022425977399590938) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114800375) (lf 127555697705016) (lf 17114800375) (lf 17114800375))) (node (node (lf 13892706443) (lf 1144050653720461432) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136281) (lf 963872580879171642) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510223393) (lf 1022439175700070488) (lf 6510223393) (lf 6510223393)) (lf 3277079)) (node (node (lf 12550627467) (lf 8486511174787770613804) (lf 12550627467) (lf 12550627467)) (node (lf 8338874188302428700867) (lf 8265105228598277226574) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909421) (lf 8560136005003482988558) (lf 909421) (lf 909421)) (lf 3408231)) (node (node (lf 1035920284480454790) (lf 1144009971320176686) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8781650092566125265038) (lf 9371972933313251541088) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510992464) (lf 114359947362336) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 95666437718062))) (node (node (node (lf 1155205) (lf 1008919575289135182) (lf 1155205) (lf 1155205)) (node (lf 132503030833321) (lf 138546787221558) (lf 132503030833321) (lf 132503030833321)) (node (lf 136903762043033) (lf 1022420480512458788) (lf 136903762043033) (lf 136903762043033)) (node (lf 136904835801273) (lf 8560262142076933308496) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11879456909) (lf 810742496027377708) (lf 11879456909) (lf 11879456909)) (node (lf 103916399648923) (lf 9371954898024021098554) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859779) (lf 8191020978444014092300) (lf 1859779) (lf 1859779)) (lf 3391797)) (node (node (lf 270349) (lf 810743596478529582) (lf 270349) (lf 270349)) (node (lf 5436416071) (lf 9298194954321929224270) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 8560027921910960783380) (lf 1958059) (lf 1958059)) (lf 3539313)) (node (node (lf 11879653541) (lf 9372080992216517935150) (lf 11879653541) (lf 11879653541)) (node (lf 132505178595473) (lf 9372063008604333998182) (lf 132505178595473) (lf 132505178595473)) (node (lf 974899) (lf 828752495550857252) (lf 974899) (lf 974899)) (lf 98964972421172))) (node (node (node (lf 1384583) (lf 136348368306266) (lf 1384583) (lf 1384583)) (node (lf 31339638579237) (lf 139646433181750) (lf 31339638579237) (lf 31339638579237)) (node (lf 1024091) (lf 16845766704) (lf 1024091) (lf 1024091)) (lf 139105000128748)) (node (node (lf 14161240211) (lf 837764094731173932) (lf 14161240211) (lf 14161240211)) (node (lf 8389107765) (lf 1144027563506122828) (lf 8389107765) (lf 8389107765)) (node (lf 108203214782563297027211302) (lf 6936714439023520940044) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3350935)) (node (node (lf 999887088542466190) (lf 8412553062806469427246) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15638143177) (lf 9298167937122211463254) (lf 15638143177) (lf 15638143177)) (node (lf 8389500973) (lf 6125057705276382412822) (lf 8389500973) (lf 8389500973)) (lf 3441021)) (node (node (lf 12550791339) (lf 9371783757939645825076) (lf 12550791339) (lf 12550791339)) (node (lf 1728707) (lf 1044959917515800588) (lf 1728707) (lf 1728707)) (node (lf 1859795) (lf 7674674288259443916838) (lf 1859795) (lf 1859795)) (lf 8926101558))) (node (node (node (lf 11476770955) (lf 1080989263820882020) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759956) (lf 102260621803578) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 140202833862871) (lf 114355853721662) (lf 140202833862871) (lf 140202833862871)) (lf 3162371)) (node (node (lf 3825410069) (lf 8486430109994477797420) (lf 3825410069) (lf 3825410069)) (node (lf 1432179320012849198) (lf 1080987063388209228) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 132506789404901) (lf 936825693676224524) (lf 132506789404901) (lf 132506789404901)) (lf 3227993)) (node (node (lf 1351717) (lf 8486430111093989425198) (lf 1351717) (lf 1351717)) (node (lf 44535523106831) (lf 1080989262411497562) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 101165404979226) (lf 8523735119) (lf 8523735119)) (lf 1008900883457245228)) (node (node (lf 130304007577741) (lf 9150548929844295155764) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106587159) (lf 15234924564) (lf 48934106587159) (lf 48934106587159)) (node (lf 2072821) (lf 103365904662576) (lf 2072821) (lf 2072821)) (lf 102263507484730)))) (node (node (node (node (lf 1597575) (lf 126452763508812) (lf 1597575) (lf 1597575)) (node (lf 1071953480082866318) (lf 1008908577555300406) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 9076798002144061472918) (lf 1022418281220735008) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 122058407919676) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214731791) (lf 1144052852877934716) (lf 2214731791) (lf 2214731791)) (node (lf 11511308765289616048152) (lf 9150548933142830039098) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622460577) (lf 1044959923018727518) (lf 123709622460577) (lf 123709622460577)) (lf 3227943)) (node (node (lf 4093911067) (lf 9371972904725949218860) (lf 4093911067) (lf 4093911067)) (node (lf 1026930679425286276) (lf 9371909873022863589454) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909355) (lf 114358739402766) (lf 909355) (lf 909355)) (lf 3539303)) (node (node (lf 2751782949) (lf 9298167915131978907694) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434573) (lf 9298240000213807661152) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919587536) (lf 127554087092256) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 1008901982968873006))) (node (node (node (lf 122887) (lf 1135020364855738446) (lf 122887) (lf 122887)) (node (lf 16174686353) (lf 1135020364117164086) (lf 16174686353) (lf 16174686353)) (node (lf 16711884953) (lf 936838890701586468) (lf 16711884953) (lf 16711884953)) (node (lf 9187586568371679461560) (lf 122060286967896) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14027202705) (lf 8855247897879028072492) (lf 14027202705) (lf 14027202705)) (node (lf 1126003273486385306) (lf 9298239979323086733370) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 107598678076773038304280644) (lf 6936669403027247153164) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424567)) (node (node (lf 499733) (lf 963865983540707374) (lf 499733) (lf 499733)) (node (lf 5973352521) (lf 9298276019115222040654) (lf 5973352521) (lf 5973352521)) (node (lf 2056363) (lf 101165002326036) (lf 2056363) (lf 2056363)) (lf 3473779)) (node (node (lf 15637815465) (lf 98962086740020) (lf 15637815465) (lf 15637815465)) (node (lf 1008921229322158224) (lf 1022399588180606988) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023669) (lf 103365099356196) (lf 2023669) (lf 2023669)) (lf 1008905281503756340))) (node (node (node (lf 1384581) (lf 138547525812314) (lf 1384581) (lf 1384581)) (node (lf 33538661720085) (lf 1080989262411497526) (lf 33538661720085) (lf 33538661720085)) (node (lf 1024077) (lf 1022435875017654328) (lf 1024077) (lf 1024077)) (lf 1139548161054703804)) (node (node (lf 810731505810817156) (lf 9150422824656682041388) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16980091067) (lf 1117010363385823308) (lf 16980091067) (lf 16980091067)) (node (lf 9076870068535266394278) (lf 6494001588452941152268) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457357)) (node (node (lf 122056126677134) (lf 9371783754641110941742) (lf 122056126677134) (lf 122056126677134)) (node (lf 13893198019) (lf 9298194958719975735382) (lf 13893198019) (lf 13893198019)) (node (lf 16175177901) (lf 7674674279463350894614) (lf 16175177901) (lf 16175177901)) (lf 3383707)) (node (node (lf 1417261) (lf 1035926877187440692) (lf 1417261) (lf 1417261)) (node (lf 14564352197) (lf 1022408384407977998) (lf 14564352197) (lf 14564352197)) (node (lf 2007157) (lf 882796790993633318) (lf 2007157) (lf 2007157)) (lf 9060433974))) (node (node (node (lf 13624369291) (lf 1144039658604183652) (lf 13624369291) (lf 13624369291)) (node (lf 34638441930791) (lf 1080966172667117626) (lf 34638441930791) (lf 34638441930791)) (node (lf 17114603743) (lf 2056254) (lf 17114603743) (lf 17114603743)) (lf 3514795)) (node (node (lf 10268893333) (lf 963864884297777196) (lf 10268893333) (lf 10268893333)) (node (lf 12416589985) (lf 1035953265466703948) (lf 12416589985) (lf 12416589985)) (node (lf 136904835915945) (lf 114358605185036) (lf 136904835915945) (lf 136904835915945)) (lf 3440987)) (node (node (lf 6641602578041397330052) (lf 8265105211006091182126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 52232104501263) (lf 1117019159478976602) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114734831) (lf 10335272986) (lf 17114734831) (lf 17114734831)) (lf 1080958477495304236)) (node (node (lf 8707655931444491223180) (lf 1035926877187555380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151174) (lf 1022408384944848918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007221) (lf 107763951239216) (lf 2007221) (lf 2007221)) (lf 1026922978548154426)))) (node (node (node (node (lf 1335443) (lf 138547391594572) (lf 1335443) (lf 1335443)) (node (lf 62125695688749) (lf 1135009369000722486) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526426882073) (lf 1022435873407041568) (lf 66526426882073) (lf 66526426882073)) (node (lf 66527500640313) (lf 14898937918) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3288473613) (lf 7600842279266732589100) (lf 3288473613) (lf 3288473613)) (node (lf 16711622825) (lf 1026922976333479994) (lf 16711622825) (lf 16711622825)) (node (lf 123709957996704) (lf 15571116136) (lf 123709957996704) (lf 123709957996704)) (lf 3440941)) (node (node (lf 221205) (lf 9372026947921477763116) (lf 221205) (lf 221205)) (node (lf 118211393167559) (lf 1117005965339344974) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958125) (lf 84672327663636) (lf 1958125) (lf 1958125)) (lf 3506539)) (node (node (lf 3825541157) (lf 9371972905825460846638) (lf 3825541157) (lf 3825541157)) (node (lf 62128917192781) (lf 9371981942711529554020) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367650955440) (lf 7305658340891777351716) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 1080959577006932014))) (node (node (node (lf 1171591) (lf 1080981567373705302) (lf 1171591) (lf 1171591)) (node (lf 3959857203) (lf 1117010363385823286) (lf 3959857203) (lf 3959857203)) (node (lf 6376087579) (lf 124805710331942) (lf 6376087579) (lf 6376087579)) (lf 1024123)) (node (node (lf 10134659219) (lf 94563100704812) (lf 10134659219) (lf 10134659219)) (node (lf 33539064504365) (lf 9372080998813587701818) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074085041039229092) (lf 84671790792716) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309881)) (node (node (lf 14966595739) (lf 1080959575597170734) (lf 14966595739) (lf 14966595739)) (node (lf 14027399367) (lf 1026938369496268886) (lf 14027399367) (lf 14027399367)) (node (lf 7584194661) (lf 936830091722735636) (lf 7584194661) (lf 7584194661)) (lf 3408249)) (node (node (lf 3154485291) (lf 837768491838160948) (lf 3154485291) (lf 3154485291)) (node (lf 1080987069898621072) (lf 1022418279878557708) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2007219) (lf 107763145932836) (lf 2007219) (lf 2007219)) (lf 1035926879402246196))) (node (node (node (lf 1646737) (lf 1035951068523839584) (lf 1646737) (lf 1646737)) (node (lf 101716973740181) (lf 1144040757645852726) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825498701915) (lf 16845832248) (lf 69825498701915) (lf 69825498701915)) (lf 14093884496544902398014)) (node (node (lf 14429642899) (lf 963864884029259820) (lf 14429642899) (lf 14429642899)) (node (lf 16980091061) (lf 125351037190220) (lf 16980091061) (lf 16980091061)) (node (lf 62129454243941) (lf 6789194529629104635916) (lf 62129454243941) (lf 62129454243941)) (lf 3490127)) (node (node (lf 15100813465) (lf 1035923578652557358) (lf 15100813465) (lf 15100813465)) (node (lf 42336231399437) (lf 9372062999808240975958) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 8191291199919214952470) (lf 1957999) (lf 1957999)) (lf 3506559)) (node (node (lf 33538393350157) (lf 1144013269854945332) (lf 33538393350157) (lf 33538393350157)) (node (lf 134154915823812) (lf 15234875406) (lf 134154915823812) (lf 134154915823812)) (node (lf 8389566565) (lf 11140579366) (lf 8389566565) (lf 8389566565)) (lf 126452763508790))) (node (node (node (lf 79174300680324) (lf 1135033558861054054) (lf 79174300680324) (lf 79174300680324)) (node (lf 34638307581975) (lf 7896134307331279798330) (lf 34638307581975) (lf 34638307581975)) (node (lf 1144037465621446862) (lf 1022439174492110918) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3227913)) (node (node (lf 12416393365) (lf 9371909854331165917228) (lf 12416393365) (lf 12416393365)) (node (lf 12617908384) (lf 1080990361923141708) (lf 12617908384) (lf 12617908384)) (node (lf 136905372803273) (lf 8559955861018387841038) (lf 136905372803273) (lf 136905372803273)) (lf 3318163)) (node (node (lf 8412526040113757855876) (lf 9298122879135705120814) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 122609573945543) (lf 1135039055815114842) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040911055) (lf 90170691190816) (lf 16040911055) (lf 16040911055)) (lf 1144008872412823596)) (node (node (lf 1433647) (lf 1144013269855060020) (lf 1433647) (lf 1433647)) (node (lf 135804653084887) (lf 1022435872735952918) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147479) (lf 103366441533496) (lf 8121147479) (lf 8121147479)) (lf 1080966174076698682))))))
set_option maxRecDepth 524288 in
private def p23254 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xba4331875d0e5a1c4c7708429108500563cd87bb0b92170429585b90b32165c319885d036a02dc00a87bf00ce3a2c02284d710ea220200ac0150f7f00cc01a8ca1187612d463d4775858e0b0c3b24015816e16e42e08633036a217432485c90a56192c0338e8b002a011426b829d05e208cc3fc88750ffa22143df87e10eea05c416182e91b6921d66508c490992320a419c18318811e6e3dd85c90b8214ac2dc88b50f3613e42cc8597097a18cc25f81b5016e00d403380150ff306d414e823302ed1e6e3dd852b140e1e6c0da85010b311eee2e0852b0b7213fc2cb834b0c611e6e50388b50f361fe473e864b18da08dc3dd47f9940e22d43cd85370a56192c2ce887518da1eec05881f9053a1fe441989c68ff30b0c46947bb853a1eec73887f705861ee23ddc7f905861eea43acb7110e621d403383b3171a3be62228afa940f22d43cd85c10b7218cc28084ff140d39f643988751de9281e6368a0705823be2503c52b0c961fe43fb8e7d140e019a77cc5cd0a5616e4469826f00620b2443a80671dea281e2ce80b50605234e1648a06916b1e6c2e685c10c9616e442e84f918da0a8431a8c5f020a04041378bf104a6281c4e38303058e08cc45a485d8b8216e431881070c6520ce16688d28f3717042dc879b0c6a3c244198105184d20ce78485b90b821e6c31984ff0a0218d477e8ef9184e217429a852b0b3a323478280b300ce3a1401f8c8307162f841b788329e1316e42e0879b0c6618d477e8ef91e1a3c2c78785c10b7218d42188f089e1f123c6464f0b89fe140442ec4311e1e111c785885c9e1f2d8c2288ade9e1b16e42e0879b1e0710dc31a485d90b621740334e7d8ff21fdc77a479b9e0618bc64a84f309fe06e477e8ef90a6e14ac17982f1054231dc613859d189e12347858e7d0f36312410982010f311e6e32482a110f2192c7388eff0ff20bac3cd4f0b87663c26575844b16c51a0602386810de13c1e33f873b0dc13c166468035005e31ec5e9836510293c0e2958f0185e2166277fc5370a563a2c033803f043521e643b887900cd3bf62e0852b0b7213e42cc82f10c653bee08380669df32dc42268afa9def11ac58a4ef5846e08d403343e98af6085a154c2a91de6110a1f0c3e10b7a0fa273ac6491ce93bce36586d10df93bc632486150afa199a766c64505d23b32750c6471d413b7e76f86668dcf1d0c37346d98aca0e5c28e86d906f11b7e38086de9ddf1b443654eed8e5a1c4a775c4771c7d3a9e28e8ea70d8d3a9632282e91d493ba63aa86c10cbb190432e85af05493b9e73687488ca70b5c3294ee586363202754c4a71d513b8e30185690cb53b8618d84ca8ca315543284e618692019a15bc64b056d194e32586530caa16fc730471b8d02011a36cc71b0e9a1b62379c6f30d7f1bfc35f43f987860fe233dc67b0d393b7e2e382b29dbb158c32d4edb8af6167238ec71d0a391d2e03d8cfa8ccb185c33246738ce61d2a76cc3970b253b5e33d87490c993b5632581cf056d3b4e0e7853a9da302441c64ecf88360f8a330c6410cc119ae2bb866a9d9b181c32f4ecb8bde0f8a4edc3cf07a2009215dc64b0575105e4ed844d13f5104620b85c508213b262b886410c0e0bb432e4ec786b20d5c0124ec58d4a3b0e32086030ad21972267c4a7099d1bee33d87190a3919de33b86fa9d831d3437a43bb87761bd275fcead0eb53af625784b100493aee302846d0cb51b5e39686d69d731d2c3a687269d6f38ec3924eb58ac63ace320865c9d6312ac2f68559097d3abe6c48d41024e33ca746c091039e085a361c4ab0ab63a32355c21f0b251a9674f8754841f129c28e871b0ce61a943878759041e133c1bb86628ceb129c36186c70ce619d4352870f0e3a083c26783750a3919e633c86aa8d4f1a9c756c7430e213aae0e1820a9c87390c28e4ea98636133a374c7130e5a1ba274ec6631d3a082a753c72d0e39399673286629d4b09041524ea383860904156465b8c82196a750c5ef0c9d3a7e3ab87488d531cb43544e9d8d521cb43ae4e9b831616040c74e998086062c2c08e7e9d2f0a5402386bd0d031c8c3404e95860e0ca2749c033034e05a40bd426b84d616fc13a407d805e07b403e40c5818a030c2ea4e9184860aca269c03101fe019a205c4d30686102a747c4ab095e0c5a746c64b039614ea205c04308153a2e02181ab00cd3a2606080d69d0f030407f80d68817063c011832a880f102c20385d49d0b01141a180669d07365c2c68d8e9d0300bc03e4e7b808639ea73fc1a7008605a40c74e7d808606ac73dc18f001a019a73cc0430352064273bc6490c1e39d62c286669ce7191c2ac85ed0ca139c614f82a100cd33d603d8cf49cdf161c1c84e6d8eae1b02735c6410482181c1568e4f0cb90eee3398758876b0ed402f83ba9cd30c840124e678c96072c16a82b69c9715447254e659c9e0aa2722c4a50bc6152c7224e638c960b5c3288e618a4e0aca72fc6470aba17bc17086509cbb090c1394e5b895612f272cc68d0e761a1a72bc16f043a078a72ac5e51ca7191c3294e518bc2153c166864c9c9f1d64726c74d0d85392e03d81e69c9308fc1524e4788922dd232bc6470cad39160b884ba9c871d3438d4e418bb215343264e3f8c9219aa71ec241055538ee3ab87548a0b11841a8831b06f1140e28180650a09) (q (ReplayFast.packedGroup 6 0x1ccc58785eb053a09c4121880505ce3672587c4f310fe1f9c30584dd006a0e9443984a5006200bc005800d00661f142f1823d097216d42a583c10ef608cc0fb85e907ca072c31488d38496175241bc2ab03ce046c12e46e9841e13cc374887e8fc319140e182e705491f5e10784f310fe137401a83a510e61294377857b0f121dec2a582291cee225430185690fae1f142f1817109721c0c38487570e5a1c3435984cd03020bfc1808213057a0a240e7825910ea20123ebc29d06011eee12c879b8e121cb43594789805e00cc11181c903ed1bbe37780570092083c279800d031a1e9443f80330fce060c6d2473583c61c4638387430d3d1bbe10784f310fe1e94374c56d09ba00d41d28873094a00c401986ef0f8a17ac14e826b04e21f9c15e82dd05a608ec30581830ef6201426681bf0c8a0b9c37446ef841e13cc43f856d09ba00d41d28873094a00bc01981710ef608cc0fb81fd037a072c15e88050c8a08fc3f3860b03060b9c376c4cd0dd321a415246db8d521b1a33fc74307821cd2107c20f006630e41078035074a21cc63c84b5193d19d62bc83ab0b2d18f63ab86c10549173601780330b3214bc0fb420f8bd2083a2e5c033006a36646e884b51b9917062ba84d6841f0054107889509f3183c216c5770ccd083e10788350af2165c1d5881f10ca1114429420f841e119423688651082184c2168630841f083c1bac57b04521662107c56f0f4a083c3f38607046613e2107c035074a21cc024800d00ae1dec107887f0c2215d40c584d6841f152c004836d0092014c04987a5001a015c263818d06ea1f9c02c800f06da012426383290c0606fc2b78641005e00cc1768183041e3a740ed81dd19b10dd602b8049001a131c0c68059001e0db419486030a961e940df800900a6024c2b7864100660af43f382ed0306083c33a81711d4a1f141698804841f180c2b7864105da060c6808d9f06ea083a1d2c4ab074913e6017803303fa0af416e87c503ee19040de81cb100a0bac331823f0eb2393415244bd8e221d0c36d43a58bce13e425e4015874a00522dcc29d04e110be214840e874b00c401a85cb0b720f9a197c72d0e1109be21883e4845715a426540b38e7619fc0234029874a3c1c02340158dda16e42e087bb002a140429587890b3a1e6c11586e9016613cc26e84b30c7a17342e485370b1218746468c2701421bbc317823700ce10bc07d810117e200a43f08c83065e09bc119822902fe1f5c73c816c84df177c2a384a504e209bc0b782bd09721934413c7070e861d3a3f0cbf1005202841958023060e31ec19882290faf300c01c8c5f01e20634624827b03363a5a377cc8d0b7217040598c270142187464a833701e612441d286e10e761bbc21147d381f2019a376c36d0f36005411587890dd214ac2ce87bb0c9217042dc82371dea39c431a842f0876234a059c837016618d2345c6ed0e8e1a2a3e8ceed0df102ce08180b28dd314ac27984dd094a14d401f804507161ba431787d10fae1f4a3edc74d0e6616d23ebcc8d19060dbc5f047d38b96010402285c1082a209c64a83f319051f460208c028dd314d401f852b008a0e2c02086490b8216e431a86e918061f4413d8c5e8fa3010c62446e988361fb43eb87e10fa215a423587db085a1f4c1e1831b0dd11f6e22387da8f270dbc1f988268f1300543dd8b0f0b8216e43c486350b2a39c464a8c4f0b96170429b852b008200fc021804518062f8462482151906105410183f30f252c3e05880b5161d2c5e45d82c311b52c3e613812f17a51e263c483b3075e10a432488d28f1318bc2ca8501086e019c295803f0a6e010c10a804118be313c6018be1189209ec1018788961b02ec06e48d388fe327432488d3140f281c22d845d08be2c5a503ca071656119c5a84a0788d211ac58748d38c92234c5b689c7963211b459e48d38c921fa43fccb4908c22c8a3f4c46308ca2c32115c0150a021eec295822b0b3a1fe43f448b586560e42440c43b10130ecc03347e98b8216e431a8c770fd2202403381050601202605a83008ff314ac115859d0f7631dc3f485370a561fe410b80ab1ce11fe6324864b0ff2202455f82ed12a9202617482e7135d1fe6324864b143e1fe453447e98c92192c44b880905d21fa243ac23f048226ea35bc7430d6d20ce2f187fd8e861cd639a85b48d5f1d6412c874d0d5d1efe39d86ee8f4f1e9c77b8b468f4f11a42368b20845700543dd85c10b721efc31a82a10a0217042dc86350f4e08ac77f47a789e617042dc86350ffa192c77a8e79101222043d387e905d620ca434ceed0d8d1ff6324889705423bd23dfc0150b2a13cc28084dd0f3612943dd86490a6a14ac20d87bf170e225c5d8843117361ff422c8429086e2d8423f8067078602a4115838b135e0c642b686e890bb0b9c53446e98c120fdc37484ca8ffb19245c385350a56327422e845b16762d841c3838d085e02a474247bf8862192c3df87fd154d1efe00a84f30f761efc5c98869085e2d3c23486030ad2192c556821d0c7a08cc1148913132e0704175885d1d3921a64348ef490bb060c52947bf802a165427984dd0f3612943dd863d0a6a14ac32587bf086e3bd23fec7fd18ed20de08280b38166019a3fec2e905d608a44a147f985d6250a3dfc45f007e01144048881071615a430187e9106e) (ReplayFast.packedGroup 6 0x32362b484cc98f716ec2e18630842b00fc021821498bf152c0b881e29893190c3208b86987712c4299817b03ed22d62f48f02906f34541018dde8c771c6431d47fb8c2617a421486348fe315c42b489a28eab00741ac88b48e331194386c45f164118ee594846b16d509be2f4826e8c7318e42db863a8e130d041a3830e8d8310ec25046b3825604bc657463d894604fc24c42758bd210d4318420f8af20ebc2ce401580b2015c019803100a60154107801506ea13cc41b8275057a3234220c29d04d509d6376827486e7042c42c427580b2015c0298055002a0dd427988371cee083c01a83a51892153c13a87f70f721f744368877038217841748c5e84eb014c02b805506ea13cc02c8e7b045215ec41b84dd1cee086410981bd06e61acc22087af05d209d2220c5df094a153c31f8171047e18f461d82e90eae1f7c36087310c060aac2da84410fa91ace2ef84a50a9e18fc3f587c9110608f4305817118761d5c36087311c7a16d4220885886e7177c252854f0af618fc3d887fb10161f340b886030ad208f404884b918761fc438487570e5a1c3438c87550d6608ac266851d04b20dcc13b866284eb153c31f85df04ea070431e87c90f7a317e2b487d68c7b07040b8823f0c7a30ea13ac03304ea1ec2624c05900ae014c02a801506ea13cc41b8e770f12083c3b287730ed21df42f0876705d23b1401a83a518921dc241bc2290af6073c73d8212802b0054376c5eb092e174c37647138ece1d8c17387688d6b129c35a46ed806200d41f346b58ada182c64e40498ee61d9c3b18769094e15b4305818303861bb200ac015041e1ad401a83a5191a13e402487810f721ec43e485470b73177c0e187128093005427c820f0d6a323401a83a50bc201242a785b90f321fdc43b81bf0e270bac63d45b9841e005435a8c8d009213e40b885b90e261e2c3d482e918bd1c4e65b87128b73005410786b5191a01243c2801509f216e4389c03304eb05c46de404989f21ad431f8035074a01243cc87f70ee221dc11985cd05d615c441b84dd17e221b436384a70c061cb438984cd03061f72024c5e109f21ad40178049001a00cc02b854704ea062c2e08c950ec61e2c3d4879d046607dc1748569037a1f5a64ac6b5192a32de17382ed1015325635a802f0066325213ac78509f21ad413a85b98f9a0bac3f542758a8e178427c86b5005e00cc13a85b90ae208cc0fb81bd0fae1ad43e64ca182ca0c0264ac2750b7208cc0fb81bd180615c42a385e10fae325264ec1830999325622a87f4991b00bc01982bd19061dd43d882cd0ed1320e11981fc98f715c43ebc63f0fad31de0778e96980700c401a8c028cf719ec36045b98bc218fc01a83a50ec61da43b88bf10a8e16e213ac035074a21dc3be82330b9a20dc26e827511051ad635a85eb0486125a35ac04900ae00340c585c1006600bc6208035074a13e463b86b518f60b343c087c90f7a0bb40c18d9d03c2336a63dc03100661d8c3be87650ee60bb40c18d9d04ae34ca35ac04900ae00340c5802f006600d463d8c830c0e1ad43c087b90f7a15c40df82ed094a060c6eb8d9d19b612d40ee84cd0d4f1a9c10546b58092015c006818b006200bc01986b50f3221b417681831b3a374c66d8d3303ba09546e282f11b951ad60b8823d0bc2181c0248057001a062c0198c5f0d6a096413b8da48d6b129431f8031006a1ad436887390b6a0f042f483e6990700c401780330f521f2443b888302e2060c6ce8d9b1a56332c08d81271ad235f409d82f31a9e09e46cc4c7b806200bc3b1877d0ee60bb40c18cdb026a34ca63bc033005e31043ee87af0f0a1d9c2a38171037e0b3463b81e30f0a012402b800d031600cc62f82011b4931de31f86a30da21d4c7284c5f806636f2356c4a50e061ab425c825909ba0a243194c4f8bbe31262a3864d8c7e19322e0c4ad0b81310611981cb03ed30ee25287030d3a12e40f184dd043a1662615cdad1aa209ec6cd4c278d661a8639686a0980710c41f04bf1838639222e0c4f30c2217025f0c837030208741054bd39a52332408d8d6696a305c46db4b0f8af20eac2ce483789e615d42cc47d78c9a3a7c77446dd8e5a1b72399c4690cb51bbe3748cc10236358a374c113024e32da13ac547094a178431f880b04ea1ea40e1823f054a1b043ab8703096e0d7441145b99dae1b0213ac80b0f52070c11f82a50ada3a9a107c035074a21cc252820f09ba13cc43f82750b7617442998529092e1f142f186ef0f1208a473b877b112a152c0b886030ad212e438187570e1a13340c08212892f00c401985b884eb083c279887f09ba00d41d2887300aa014c018802f0066015c02c87d70dd215ec3c4877b045239dc2ce8895092e1ccc3e285eb053a09d43f38e7b05a6086440282e91b3a34b46688daf023609ec09e81411a951cce2b486030c82152c25285e309721c0c38387090eae1d0c39686c10e1a1a7c35984cd0302084c0de81cf100a08fc15f8836892f21fc73b88950ad2180c320805500a600c4019805700b205c43e285eb053a09ac13887e71cf60af416985c7042608644028635037a3a9417484970d96219436880910ec220d423286628dd3083c279887f09ba00d41d28873094a00c4024800d0066015c00a87a5031a15b437487e70c16060c61584cd0e1a1c3c3ab874d0e06))) (q (ReplayFast.packedGroup 6 0x199238fc1710e3e0cbc25c4f738df61a727b8c71d0e3d3dbe2398dde9b8b058c6e24f6d836605fa7b5c3df07c217141e88d9b0c693da62e283cf0c623d9e1a483169ecb07041524f618ac617ec2738f609ec717bc7294f619e963aca7afc1651ebb11d424f4f519ea21d727adc44f1eb3115c4ad4f5782ea156c0fa46e58dca1c9a796cf2d0eb53d561e6843c896f139c25b4f538dca1cfa397c6a30e5d3d4638385909e9f38ec32d4f4d8bc20b0c3264e998ab63a627a5ceb70b1d1eae7238b908f1b140400a80668c5b0ed41df80ab0721032e31686290ba9032606580c90ba913462c082128573091c0e982b8870b13441c283288037007c00d8110871f17d4262438987120e3a3c3c7ab0f1a0ba43c34f49892238da7a3c06108793d1605b83be9e87016c21e400581b600140c24f418b6e17141f14969820a10f222ec45d08b611844b5445d92ea11744b44f3f85320be2743c55d1d0d0abe0dc834f0c5e1432066c0cd00da0abc0884f3d819a175279dc1a703153ce620180e09e6f01b403f465d9c7639b432e45ab8b5616c479aceb31e67393c1524f2b80de02c403f4e6987a63cac20780df1cd13cc60d7817a9cc300d47304f2f88d2352a796c6ff0c45209e41384b699130cdc6444f2b87a6104a3a3c33d0e8d3ca637f875a83d707ac0bc4f2789ba18e2792c0ad01053c8e05280829e4315c43314f1f83421c6a78ec1cf05753c6e5008b8b02e2244278cca87072a29da78bc52f05753c562fb85d49e271574788c2e10cad3c3e2bf8619064a1352786c34f0a193c2e0b885e309713c2611e87fc9e0f146c1564f058b5e198a781c2c30e593bfe16a8e509d0f17c432b464985ae3a1c32486569dfb17f43fe4ef78be20b7c32b4ee98392085a770c4310c613b7e4ec839513cd3b5e26e86b49d8b183c3344ebb8b0a19b2753c2d31c7e14bc66c49a18ae226822f5c6110bd53a8e6cc82169d3f088417f4e9d83960bf417f82b305422fc42df8dd29d37183c2f5c5eb053a18d274cc175097d3a5e253860b0ff93a560ea82b69d23137426b4e8f839e38f2746c6850e913a2e18383e49d13090415346498a3e149c3244e878b6e16fc333852f056539f61e683e29cf7016c1df4e6b82ea39962ad84c49ca3072c1594e49848617524edc1d303aa276a720c06f1d0138f61698cd89bbf18542be866c8d4b1a943264dd78afa18541a0834f09a9374e21c84f50c6137460d6818a8d9f0c4c36780469b9b1f6c3ac4dcb8bca31041a786349b8b0eb42504daf872a38ca6d2c1b90a0d367e2ed84e10c45073610b8219039a063a6cdc0ff01ad365e0e782b28d5b05c43564d93818a035a6c1cd971b26187c6c14d7d8c121d746be875a9b33089c11280669afb3bb4373822b07ee137420d86389ad3161471f4505872a14126b1c2d71ce5354616b8e529a9f160c239866c991b17b42ac864e990706bc0bf4c418bca18ca61dc1b70a0d2fc6118822d00cd2c362f2864e9103070c1564757836e142a3aac60f0e9b160c33643898a5a0e223a3c30706551ab62f186ac80931c4c02442a98c8a0aa236cc3510db11d0e2558c3a8e8300443aa473b8762220239cc6091dc119263248ede8e6f0ba473545058ad61412398c4a719191ba609486e88e5b19145f8472b80722c32115c4a704551c8e2ab8c828e43155c620470585ce3a8a25bc4a5096d132e25384ca82e700ac0b94313805a0c4a06ec03901b9036e01c80da810f00dc04341878076061a0c2c03b03091c063228e3c8cbf190432f44cd894e1332372c74d0e091a163ab86848da31d5c37246998e461a62344c7230d111a5e39d86968d1b1cec34646bb8da21aea351c6d10d451bae38086ea8e3b1cb438e47078e5a1caa37fc7430e811ac63a186b08dab1d0c38346cf8d9e1b52371c6cf0dc51b3637f86cc8d371bfc34d46958dfe1a52337c7470cdd16d639c85b48e3f1cdc2da46858e6216d228ec7210a391a0e38f851c808f1a14023467d8d06011a338c67d008d001e33880069a970bac2b886410216070c73246cb8d961b443b086628deb1d643a686f508850a9632282a4855b191415642a78c8a0a9a155c645055534ce31f8e408cc7190433144438c86110a25cc4a5097112ee25284ba8e1312bc38444f98c9213e2216c6490859125e2f584968cd7192433546518c8e1942332c6490cc934b60d38e989a57010c74d407d815e01f268ac0451d2934062c38e8c99b715bc75d4cd98c963a42668c0311d0d102e0d6840a999700c4744418b8086062a0c6c0430319063e021818e8327010c0c9432b808a0caa194c04506510c9e02283268cd3192433446678c92199a336c6490cd90646021819082f300cc0bc4081805e020203fc02f00fd05b6258816c861f12bc18740d78062035a049c03f0125136e25684da81c301040704083805e020a25fc4ab097d130e25584c289b312b426c44d7895a135a26ac4ad09a905de019817682ff00cc0bf417b806605ea0bec03302f90c5e01a83168567192c15942b58c960ad215cc64b057132de31f8e50898312ac26044c58956131232ac6470ca9193e323864e989318fc62443a58aa60e923c4c5570f11327601a8e8e83b7077c0ed8cd48cdf19bc00343d58306138c6f2430d865612bc18685d481a317540688c9487a70f4c1ea8024992b14cc29880791d79) (q (ReplayFast.packedGroup 6 0x133282ec55b0981416e27185fd0c45407e253901e800f1a6c00348d38042008c4695059894e15ac38e503f8ad61bea397c06d02211b963978592819f033c08846cd8d9a1a420fcc6e50b1d05a60e481f9207e05a40fa501f8c121ff25ffc53f09ce2ffc80f50578d521c1c105859103023a4282ac57d0c2a135a829c033005e07ca828c3470935413e2d8871c9e13180478441e580f615440f2504d8aa21c72184c30906b5412e1aa84429db3159476c504989ce2eb2057c0af0105411e2b38590a08b13c4821c61109ad410626f8bb0973f138c5cf41f983f23f7c108503f83f23f7c7744b5f808200fc0aa4b39970a2ce42338b5ea07b01ec7b9503b8a8a079281cc4750122054a7d1c4c51f4605da768c5871da140de0368080a06b08cc2ab859ca067070c12086b983060a0410586a90d7140c66de81e119e540be26e8590a05b151c2ef84b886c714fc273832f0e0e12dc1b1858ea057139c814cf2d1f811a9e0c186a72021409e0e1856d0d1719143455025837214327a8c5630a7e3f042738f50a04715242528171037e0b2c37d869d1c95408627086b497c32f842e0501f8bc6139c14b501d8a3e16dc3334f73843e06fc7b981e4a0370bfc17e821d05123dee7bd8590a033152c2f184e7052e3d4c7854f8380f60b2c667406f810201bc7c1501789ce405617682971e523f02352c6a51d6520261d888089e073d347738f02a023137c35a500f82ca0bfa7b2c23f057e3d92804c28905f50a5e14586010c4503d607a82968f1b13fc3c64e6988f239a27ffc541201d0a4e07482929ed30f5c7b4430d808a0c3236cc5430db13e063038f809fc70cec7ff4fbf8bf63f8a7decfbf1f7916ae28985aaa00b09048084f978ac63e5a7fec0f920093d0e19d8ffc9d3f06d47a140e781e6039a5f2c02f17c908be2ab822e9b8b11d46e24dd38c22374a735c2d51d3d367e2fe8d9e9a5b03ec8044cd985b233623a1c5210e8512de29f84b6870b0d0c1c247398ad61ce20f5c1af03d51cc630187308e570394395422b8c0608aa382c6450e0917d62fa8e6a82d305a46964d15867a3452809c5870122086a7c0c2e91f023a92808c1c105d20a92807c6a51f2d40361e182a88a1f143c2888f349df706d477d500b836e1432804c40501c119c619b80a30ce102c60588082a00f17cc26150058546184c07040b3807203ac05950038bce12fa800c52507193ffe0d280f501653ff607a861f08453fee0578e809ff314bc29c83909fef147c29781f4802f005c18b4ff58156024a03bc07700ea14ea05bc0b7036e165411c40b5816a0efa79dc1691e753fce30b842c9c93192c7244ff18b7a171431a4f4383620bcc0f9421980be3d0a108c2190a5e0842106c5670419336666c85f10a4e195a7f7c5e11f213fb675e85e9060e1754123802487d308a41f44feb85820a9a740c06d1d013f8e2ec8f909e7b070c39b4b8b8aa612fa149c2931fc6036a067c0cf1e7907f65c587aa83e707cc29381fc9fd30d0c1954fe7815a01fa7f2c0e9034a036c14a8fe38d7e1a427f0c0c701c13f7e03580a500fd3f7605f80e09fb7160c71f40138016004c0334011801200440334fd986120c5a062c0d70bd203127e2c6130c220caa379c26519a10a5e21186f3052d3ebe1048086834f069c7d74f31879a106278fc5d90c993a1e1718e868ceb154c33a4f11805603ac01c833b1e3d31461e684290bd20f92374c6e91946045c6544c2d8aba16ec7884be79e6204b408b8bb897cb3d847e24bdb97ca30b4628825717cd025e04b8bda9e63303408a8bc083f700cc01781fa97d312ac2588f3097cb3f645f4825117c93f661298255185d00b6016802b18613d86008804b00fd099e1338fca97af00ec01b8bd697ff3de42c84beb8b2a3692345c71d0d8e0aaa076c53f1ec1039e07380ed17fe3edc5f540dd81ba1a2c2104fd78de2108a7dbc0f71f6d3f2e25584b11f9531565c58b8909ce2e425c5c4e109c62e2a629cc5518a60d945df4bfb807a00e45fd4fd58b86173c25684af082a104c1bf83289fa7022c1c6448f891e12346424fd1895612c40d9817a8e87014c02e80b1016e1d0a248cc93191612446124fcf868a0c5a117c22f037216627e3c0311f8d3f363ac8e4d054d2fb6611811902563f2460a8bed009a332a7e4c1191f913f2e0d8817a938f196450389c69f933054095812f17da2f3c7e3c0c11f8b01b475e4fc380c601842834fc18ac617ec7594e998bea3a627dfc46908be2a427deca8f08c62a727ddc68108413ee628f8527042d3ce607d8f389f6f02fc06b4fb587a203827d9c1ab031d3ec605f80f701c13ebe0b481769f5b02bc7404fab82f63a4c0d984d69f53091c0e982b29f4f03f406b4fa589b6374426a4fa3898a06cc72d4fa1873e0e6c4ac4f9f8202332a25bc5db096d3e7630786669f37010401f81569f3339c403385010c713e5e3038eb29e9f3d3c39e4f958aaa0b5c32a4f15895a18641e68f149f27155432a4f918d4a196a7c7c5551d41168677a859f8b42147c2cf4739894e1ce27c6c5e50ca111ce2398e3e9f1310947c44f8b864a18642074f8982ca1272399c6050e653e1e27386209f0b139c3114d518bca35427c1c06d056d3e0677787611d653dfe7a986209efb3acc28b82a49ef7188c7bcc6ff0e513dde30c84d49eeb155432746658aee) (ReplayFast.packedGroup 6 0x2c3c59746759db619d43f8467f8dfe19fa362c5db04820a2c0b88f65057e42f4362467f894a176c33f8f869fef177414b4f8b889a2bba367c0e51ec50e861748fc10eba0cbc3ad86010482191425285db1ea240ac07684b70ffa028c147828d07420c143674f87896e3cac188841b07bd3cae2ed8f869d270e6c1cf8ac49cff0e7c4e846d387563d72274c34707cd0c4e74985751cfd085633784b909761b4c274831281ab08cc22183c1078611344ee8ad912ca17dc212821501aa0f8a767c90b089a239a744c2e91d123a9408581c3116f43244c646af82de1aba2afc2c5058222da0cec23303e63fdc0fa8f2b2069039615e80e521c23b3c174855f033a43a422f90d71d99067615e82e90482180407285b50dfe1adc3588f350516177414b825b04b20a0c1408625033a10740b98f158d221caa505c0910442161c774417382ce05ca386cd150829157e15e80e521c218041208f3509023b3c0e090051f023bbc2b4856f0ec23b34231845f0e1a2d1c4c690ab16f109163f89079048a3c52072cecf057a180407290e10abe280c15e82411e6a265c16e8913038240147c08eef0ad215bc3b08b9316523b345b5846921562d3a2afc2bd21c2039476790d921d2042c2af491982ca40e22afcecf01ca0af487090e321b243a430082411e6a0ba41538eef0a2a1d847e08eb31d9a3b0c2af845921ce0f342128f8b14160b7448c50e993fa0b7448550d9857a401477787611d9a11640e08f810ad2158c2af90e321c218041208f351d9e436423490e7079a10947c587f1175202441148fb9214d439e4bf90e716b1436615e81c11f02157c0eb90e10c02090479a8ecf131a4364873c09104520eac7dc859ca1c70af430090e101ca3b3c87482bd05d2439c2b78eb321af1d647268e8921ae438a874c2bd05d2090430085b50d6e438476781c1200a3e0477785630ad215bc76d876116662cbc76684590f4e0f342128619082603641418289194308a465050e793d20b744794223839215ec11182128ceb13bc33a45159dde1d843648677078611a433185150885435e15e82dd21ad439630c8d148a273bbc3b086c5078611a428987fca1c7042c4fe50e18c02176472940e58bba03927e6c4e30e711a561e68f8a82e71a6c34a81871b3e05ca767c2bd05c20b7c76785dd1f993b3e16f82e1057a0ba412086010b6a1bfc35885ab078217bc7e6828b1d9e096a7e6c24105d23e3c87088b1116e042c7e68fc0a1c307047c0856313b211344fc4ecf8c4a034c76750df873e03b2072c2bd0c020ba412085ab0b6a1bfc35b86b105160a5c12d8625050602ec072833b07de0372192c325083143767e08eb30ade2cca4f3c56f13cd436e2aa8374a1b3242c5bf90d38382434a86bc2e91d124014085890aa1ab15bc23586629eef15bc23686629db715c476d4e5384820ba4287864d1ca63dda08bcd3d1a52045c0968d1f1e6e32ca869c5631f01434602e805b0545433e33d81e49db715bc4b842158392414c2ab857b1db60dd40fa8215219d403e110900ea19f06cc40450cd89ba20242cf50cb84821804864898d20ee3cd43ad82c50dfe242c311823305120c0a864c229201d431e85a890aa17f08840b481c905f2147c1098289217d3cf62b88f3ca18b0b2c861c1bf043e0792846d04d0eb940ee0e182c500f6087c152867b20753dde28786a49ca71d2428b8e6d1d4917c616f85f11ca516062c08f768aeb15d484650c18aba195285fc18105013ffe2b18ffea17b1ac412c50bb80b608e2593c5630ade2c9a85cc041007e053283bc2ed20ed42de1108f56a0e3185c838508fa11e3f0285ac2c5200905a61108168a16716dc32750b183823e02117c1b11fee08ba857c1830d8a1adc1404ead8b6e3dd2266c4e30c023ab437f84cd04ee188a855c479012242aa856c05d01120732855c5871e1e0c947fc8389042e0d341148f44a153138c38288690d69429e1ba8211035a0732852c2cd0d49428e07c80e0a11b154c8464f5783923d5a289c5130cc53dfe2738f7f096d428632281c1209b0d44826509f8bf63b721ddc3bb0e6542762b18732a09f0b140e08545209d426e2568503193d426629f821f1e161c463888c5e9fcf01b47f35097843a0a24180479b82e23c2c3cd825c9db708a476d4f3585d615c40e18f34a12b087c7a850938a8a150c471471f8bf6190425284e70e3d42467368702a11f1d647268f64a11b13bc2cc508b8ae60d4437d506186aa4182844c09102a9421e1a88e42a10b138478550838ad2133a5c4c4e717113a3611f8e8d1e99409e2539026a0ff41fc4ea508180f6339283fca01072e279283ec0b1015e167283dce3b0d3909ce019803104e541e619286190afe3e922d5c6410b5541de2b88eb2a0eb158c2a086a48b6b1b1483a45ab8b5616d43fe8eef20eb1d6c7be45ab8a3216aa839c15502a201cc0494ed38af63b4a81fc4a706aa40fa838c47b0cd10aa608582a88e9b0ac429d40cf88fa1d3203bc077019d32d60998cb489ab15f426a506f8ab21312836c47d1bbd41ae01a8033098941a6069825a9dfb129c2b583550e39395e2538efc897f395c25f506789c22c02827d04f055516c628c85b1054941962f38fa29cb713741888e5aa0c70d4438e50618ae61c7282fc043008a136a82ed05d0f3117f60c286990d1d13362b084e30bfa)))) (q (q (ReplayFast.packedGroup 6 0x40225b4c3c320951b962a18567043e1b940f24af195e22da2754c6091d513e1e301866286b3182c2ac408f86b2023c1c84f33843e0a32578c44d15e11f5e25684ab0a11168e3eb85a30b523cca2d1ceb30b461f5a7bec5410c991b263af86c904823de63038f7c862b0c542f981771f46401c29285530a160d0c18746db85ce0c140c186db04153dde2fb8f3b031606ac1364f57836605e2754c56b1d5112fe2f984be999f05c4667406d80da0092365c5b30b5a0bac36588809e5b054403981549e5317dc019803104e11fe650387f89e2b116c2308a329d7711dc75d4f0b85ba09aa783c34306513c1616982fc9df337dc25a8daa9dbb028c5204edb9466028c5404ed99c763b22769c2ed0d493b3e1758f50813f079c04f81e2969f139c5a74ecd954e3a760518a4c945f028c5174e9b8bf6427c7948f2a9ca70b1c729494192820ba44a946d382ca1b4a74cc5390706086a744c1c320c1396e30386629a4b11ac6a54cdd8c8215bc1a8871d0d8e1d7478282a4998b0bb452546618ac619825d4c4df0e712e8e3038e52972f0c8420c4a1985da28625c9c2d305692e3623b8668969f17ec796909e965315942b3897295f7138c26f8ba2954310c42f4863494eb10c474d49dd94ea1134550499d8b063baa3aac47d0ea9265e23186051db925962bb8eea923b02447688e6f07520caa473c5fb0cb522de1a68da491530f3421484128d2f02441c5468d9e521cca002c68d0d2e0012433c069010d218e0f68ffa85b70b6c860485581fa332a40ec01900b6035a3f8c07b19d113be270818319b912fe2a9857509de12fa3f0c3530e391eee75881a709ad1cde2a590848d9f12ac84d46c58c8640fa359c64b1da51abe16e90b68d3718147bb46958c06420a33fc54b1e1519d62aa8ef68ce30b5474e466f808a3fb2332c54b1e1605c43dd463b89c22e82054d073015205522dac6b31a4a04d46624559848242bc18245198382249226ac61509a9144e37b86fd0ffa3bbc28c82aa8a23161477544b7843a07921e5c55920d50f2627784c0874319ec725439d89ce3cac7bc836b8aca0e6c2c7432585ce24d2182c2410fc10a5e2378664851f070c152428d8a863b6212dc619064908be35b85b4833b0c1c18b41699c9a3b0411740eb89ba3a645b840e5872a0ed470e40a385d2180436780a3090206740728ecd1d8603ac22f871908c62de48558b4681cb1b3c051819d0eb203947268449218d03b62a188e681cb090430086cf01460674076819d01461b3c14680e50482180417486cf0146067414783050eb61adc12d836b052e155c0b4436b833a028c36782e921be20741d043059df22dc214bc44916fd0a3e12086010d9e028c0ce828f01db0a5c0768f3c852f11244c6428f833a028c36780e5216e0a3c22489fc851f156c07281c9044207d40b782e90c020904145828f0bba1ac41608258851f0b042da428d9d9a282c38c40eb9d9a41dc22f898c81bb03ac06e4287873a0de212dc03b00720a1a0b9c58f1cb60daa06ac69b030d028e17480d502e6096c05180d505d21b3c07286010482042c79e8fc10eb23934122828d0bee1d74197875b0c8a19fc2268afb216e2592146c44d13b9096e17480d502e603541748fc10eb2393436790b51d9d028e17480d5014605ce2ec82c91ffd028e12d80d502e617dc1748fc10eb61d7419786cf01ca18041208645014603b44c690b70cfe2dc2076c1251e69028e12d80d502e60ba47e087591c9a1d6c37f875d065e1b3c07286010482191479e82ad0a32071c0e2885510a2263485b8b710bb63d4481580ed096e3cac3fe80a3051e0a3418283331f7619c41e3866e84b703541748fc10eb2393436790c682e70ba47e087591c9a42d41e485dd05d23f043ad86b704821804145828105061bfc14b84ed0eb61bfc31286b105823cd412c85ab04b605cc1f78f1487931b3c4fe424582163faa117cf07088503560ce80d4842b1534831419d8592438206ac6cf01aa2e5c3678b7f02163cf44d380e505d218041208165033a247450590dd0eb61adc85f419d82160ba40e090b50e6e14542b4856f16b22ea4599842508e21a5206ac19d01aa1b3c07286010482042c79e8997045208545c68553045e244c7ab81c90a26280c0fa8ecd0516177416086ae845f042c79e899705d2070485a87370a2a08ba10ac6cf02163cf44cb822910ce218c07282e90c02090432284a50bb609144898557039207d40b785131d9a1d743ad8759065e1ff472683cb07920ab428881c7038a113410a4513941618ea122c10b1e7a265c17482410c8a070485a87370a2608be2b4856f169e2e4c8558b2881ab067436780e5045e0914864855704662c3c36780e505d2180476d8eb30eb23b04726867512e2042c74482c108d60d5406a467582163cf2117c19d0d9e0ba4300822f1f0e19d2122c10b1e7a4324454422f8d9e0394864822f038203941748601133a042c85a82c50d8a145439b8c6d126625fc1228eda845f180412082c51e690676367907916d6180417486cf045e19d43ac8e4d0aa603944858e89058227f40ba819c845f1b3c07288b70eb239345b8885310ae059448585db1d1208cc160830313fa08bc14d90cd219519d62a98eb31d8615bc33a82290fe141e63678b6b116e3e1e3ac8e4d216922de36780e50c0241dc45b47f18aea) (q (ReplayFast.packedGroup 6 0x8cc11a88c702f20b3413689bc8eff12b452f84ab14b6412c533463b8b8612ac25685bb187618ca0d4c4ad096206a40c7459d806212c42578073018200921bac0290b8614842dd84dd06ea18cc31d42b3895a12c40fac1ad031d065e16782c1157d00b60c98c46805300a464f8847074e00a429485330956148425681970b3a00b42cc863b1756298c14e81831f9630a40fa883a805b16740cb8847051214cc2e884ad043a0acc3d6802d1756298c55c860b0ada0b9c819402d836a00b408382a30ba2211c29982b3043a16ec290865700520a2429484ab0b2e08cc11b801506963bd443c88970efe41f43e547ad836a211c0168107005214a42e884ab0a4212b42dd829d04e618ec2cb823706963bd444888788b3b065c423802d020e00a429485d10a4216ec45b81b50b3a0a74139863b0b2e0dd411b834b0f5a019a2cec5d1108e14cc15981b5043a16ec2908657005a041c14484ab17d216741518917174226a455c8a0f04420b0c613891e922f16ec29088470cae00b401485290b2e0dd411b801506961eb473848b7832e16ec29088470cae0e9c01485290a6612ac25885990c76248c4d4829f053a245c0bd8a0f157207d4161883b185d065e5cf829d141212ac2dd8521108e195c0cb85330ba212b415988b7058633ac55a48b798d6211e0148c9f074e22dc17880291e02211c4cfcc47141a31d2491c1971765211e25584ad134a26a426f899e805b00a42e185bb0c6200b442348b78a5214cc45b49178a5214cc2e88d97116f0bc4109402d8ba200a478085330a4214a42cc82b3046616ec32885c30c62410464f8917124601ec0168bc0910b12ac2578fce908f18ec64f478d8a423a8231dcb9f095612b4581863b17551d0e3a1833b067232123a1cc8919210e9e25684b11f65065e25584ad1e0d011e086810f1d7900a62568197005218bc25583a71b4a0d3402382f30945065e3a18029053a3f4429985210b76195c0fa878d032e31aa41dcba120ee283a0cbc4ab032d1e3629985d105651d0e1d38029095612b46d2834d008e18bc17b84a2864b0c944e746e394d226f41618a208b3b12ac4d78a11157e08845fe43a7805218bc29085bb074e1b8c2ce82a1046e420c3c6459d8b8614a429885cf095a010401f8045110a0e2c20a883b1dca211a1d3c02909fe011c31784ad096206e40c785290a4216745878ba5074e1d0c25680410fda22143d68fd50306211c6228bf707e6310a3a1c029095612bc27f80470a520c5c290859d076606e42e784d304dd0e9e29484ad096206e40c785330425011e29480470a6612b425881b9031e084c1d38a5509562e3c01484dd0512174429085bb053a0bc41108a050cae0acc48a823d0bc62e6c58b86648dc712ac25686e2874f0e9c02346e3869a2faa1d3c4ad096206e40c785290a6612ac10983a7045222da023c0290c5e12b425881b9031e12ac14e82a11fa21b8c1d3834d1b4a1d0c0238b9518e9011e255899f0f52011c61c4b95895612b41a68da50b2a28361008c4c8f1b195c3c64743895a12c40dc818f188d1b8e2e884ab095a2e545c7899914aa28140c18c3f18520b9c0b88aaf1dfe24521d3c029053a3f4431785330ba212ac29085bb09220bcc17b8657056607d46358197941a30e2023c9350f5a05c47cc8743115500a625684ab0a0606e481f850900c6420c1518675069e0d0c196858920f212c40c785290a66174429090350b3a3d5c17b8491056600a401689250592236a016c2c505a22afa014c02d1832319c6328c2f187a318c07980a10076065c02380290dc60dbc1d38bd91e46318248dc6a303cd203633f90911ec91f2e3e58c2710191f5e0db87d6922f12ac256891b122d248e25584ad12462bf2618cc35177a0d9461850838a521484178859c9e0314a42908f00941b2c5c5068a10962f2c5c83ec2cd058e273a83cc4ab095a06e483c4c61978231841b28c64a0f30d2428450678f121df2820c5290a4241f2491d0671611246e49184e11235224644284e111213c1e8208ba697fb283449282bf185d28365d381711249282625584ad1412137c5064b318ac215945984bf9976e2ff41b28bf8975f017c02e8506974b12b42578f06973f12b45cf84e709be2eba5cfc4ab095a2e7c5d241e9895612c40f481af02f141de0b8891e984f08fc2f181c102e2317c6138258a0c7173c2dd9061868e0f8a825c4e10d9d30ee31a834f187541160df9098a07f0d343eb502b88de19a2801d0032013359c0918cc8a00704640978cbe9fff3ffc694812f19653ffe0958ffea0033b8c75f86949fff04d46644dc39bf2370c0ee8cf69fdb147c8004d7f806200bc0198d3119aa049c6bf4feb85961f127e0c55b09e2400a765c3cd1d953e8e21486308a0313fc28080669c5b0ddc7164f3b99ee35e408d8d4491cf15bc4734ceb89be277263bc34106960e1a5c9c2cf1ef92d365a6846308d22d9a5a6cb4d08be2d0a5bec041008a106225dd0450ab613c479d900284bb434417c424584862e4a0d1c23f0489027e3ac8e4d0eb61ac43ae86a1065e152c0e0823f057e178c0b8867f1d4a078c12c809f04ba12ec19a81a318ed1b6e2b686da8b4715c42d145158c0a1452581cb7d089a2c0a25bc1c1096d145e0938cea82d311a41e1851502d20ab43ac85170cc53aae17382411d560c14140821d057a) (ReplayFast.packedGroup 6 0x203c234881083d7129437d869d18bd06860d0884908ca20a20d2c81308be20420d0c45f08d620b20cec67f057e1c420bdc83d08da20a20acc15908d2119c41c4159908a11ac41240f58442414a079c031006a10941f040f18bda0f2a073cd331021037619e819c812f04341248f1c80db0f641ee85d4807b095469d4039883600de1c98498805717f406d402798f2122463c8885005601b4013812f1795009e0368037014231e425584af00560c5c19e8349065a018c1bb8027025e04640988bc717722f0401e8ccb04d21232013c06d006e31e425584af00560c5c19e8349065a0194031805106ee00d47e48027034a06840978bbd04ce2efa013c3eb012e123c25584b10072009c269826702f62efc126861f01e9025e7ee8bfa807303cc050848f0e361bc42118039012e0fcc5f385c904ca3edc6004039892200e404bc12f178d00e6247815907e60fc401c8149025e2eda01cc5310a520e2c24d8bdd07461af201bc02b00da04bc5e4402b80da31e4442802b1fbe025a015c5cf0b760f8c0158f611f8d00ae63c888501ba00dc13380f11f6e01b40738743091e056463c803517da04642568c13180e2fcc01581a100723eec1f583f30e8e303a078c03700da099408c8734806f07c406e8c79110a14a42e884ab0a4212c42dd80370b3607ac136806b83da02ba01bc06d023207c403680f10b8603742dd863718f222143a1848f182a304c6088c0b06e204c40d28b03181a16341348c09180e01f4015806b17aa00dc3408f4283e301b407880dd18f222143a1848f095612c47db86350dc205f40f8873582623032370c11900d918d6036815918f200d45f685c90232304c603863517e5172608c83708b73178c3cd448d89a62f3c5e58bbd01e612340d08fba8b3b00f401d8c4281e303cc0788c5689a700ac0138bbc812f028404b43719826305430f8c0a81372b642278ad080db01b404d8c2486df06e4269409b98f20dbc244809b093205145ef409b81362f7c0a285210a52165c63d8c9f06e216745784489895612bc24444ff8a960b1c2dc436f910a31e206ecc7901370d2464e4079a0c20c5a036cc7900da01e404d8885183a02142948531095612bc18b805f067a020c1c58c1b185a0dba04dcc0502462eea03cc06d18f2026c0428035095a01e468a8c9d00a20cb41a2834720c6325405c80bf09fe120429085bb0c9e17240918bb7178e2f2c1f980dc89ff173c2e184150a4216ec32785c902460a545db8bc717960fcc27f45c9981e30441b7c36f0d3101e604285290a6212ac25780791f9e0e2a068c44909fd01e6299853100f200d42e185cf0ba2172425684b10b7601143a38c9501be39a41ed80d08137021463c85290a6212b4442809b1a2a1d1c23c838c8d3f396439546998d322b342278ac08d33113422b8b20813714c463c88850a5202141c5809b015a1a6407e807f00321a7c06b469998f20dde25584af06ee12261a383168137221464584ad06da34541b78c8080db026c0368fe717de04d45e844198fd2271a1d1cc8706de31fa1b8cc8b19361224649406d8746026c0428c790a5214c46108885071a30741b884ad1a2a2f8c4428c1d184204d42428bbb00da414464e406d8b86173c39a882f0832031c03643a3827e30921bbc5cf0b760f8a04dc08518f2170c2948531095612bc2dd83db06ee221404d813f183e30741d18fc717760c5c09c836706920cf460c8c230716306c379836f182e18dc30f8aca8747307460f80850a5214c402080450d322fd41c587931835026e44280c107b600dc04285290a6212ac25684af191e321c1c6848b066e026c68a8c7f06de0c5c5f28349179a325c013836702720e8c63486e10de63f8c62c437798f212ac2578fcf06ed1cd622c85c30a52271c336802886ef11642988c79010a14a425584ad095e0e3468a831700c6332c1bb869e8d7b2b0c2268b1886ef0dc41bb8c7c8d3f1a7c56084570be22c8234fc521089a113c7508acc8d33170c2e78041008a105231acf111fad167625584ad18a90a562278449089a2bca0c2c0e904f6061414a86990d791666229845515cd13fe59e8455168d124601f859c86eb23e403d8ad280db12c4257802f00d909c6035807c830b066c13d81848353086c0d4821682f31374319402d807e010c10d4029805231740bc8c7504ee12b4258827100590ace2c88eb91ef909c60148375193e07a62948533095612b41598213045218ec28141798956296c0bc8c2d118e152c3e58599043a14842dd86571dee0af416b84ff137a288433f81c10e6905e62cc87eb0fda00a42e885bb02f21dfc0f482370d3e26f413884910b8616ec319863502021402248c7cb0b3205e43bf82f50fd61fb439b85950fae0d3c24884a314a91cde7e48c228d3f20ec4a2859914d21dfc11988c7037e05e415e821d095a297c2558a5b0052170c2dd817118be1a7c36a902d0e6e13743d6483b8b3208a43bfc599005218ec3bf47cb895a297c2558a5b0052170c2dd84dd09c21eb63198a668b3312b425885990326267c4a245998052170c29485330a4216ec10982b30c6616643bf44ff8956296c61682df118e05c44de41798fd61fb401485c30ba212ac25885bb0f5a18cc31a863b036e13fc119823700ce05e4080826d17b626f23d6c5bb0a42195c53484ab005217442588c6b0efe))) (q (ReplayFast.packedGroup 6 0x13fc3b3453b84b200c4019877705ba1f8c13584ff853a172212cc259103217f4073868509fe1e643c587850bbe14ea27fc5fd102a13fc3f742598a9e039c3e7860704b21e7c3e082ed0ae21784852425980ae039c006818b006600d412c85c1074a1e3c3d98815102e0bb40b881831b3909660738033006a1b4440d87b3196e08f414582cd0e9e1d2435886ff1c7609647fb8ec902e2137480387988da317642f087c28793154c1e44441806200cc15e84410ee91a3601980350aa613041e484dd0d6a21f2342c031006617dc1698e5c879300cc01a83c88cbf155c3b545c98bee00c401780330b92028c31a8e5d0ed21c8c3ff463585ba0b4c3b445c9805e00cc581877905ba1c8a2cfd0b10f5d15263bd80f10ee114ee3038e5289a7158c2c8443f8aaa2c32211c033006a108a1fcc031006617221e5c7cf08961f521adc1810b810cb601a8873074a221a073c0e704fb300c0ec42678c2213cc31841d983b22124226881283b3112422988108343073c809417b8bd23b820acc5411f2103d60178033006a36c467381dd1bd1039e07a80e702b21bc42f9835b10e605c42fb817b00f60154017803300ae0a8c1348ccc82b3115c0bd40e786b609f407381d90f8a17741ad80e704fa07643e281a110a60f6442083c304ce05642fd864100aa015c3f3826905463fdc11e873f18b61f6a0ecc3cb04cd039e07a827d02f6176422581d9196e039c3da82c71d1e1fca0ecc15904ce09f42fd8031006a1d3c37f86210c46106c14483e50ba63ca4196415983420f640bd80f50aa2099c13e85fb0c8200cc01a84dd200e0fe42ec844b0c6a212c41e8229094a167c77c83ab105205642b78cdb1f221d740ec904c87f30d6c0bd844d10a50f660188035079a10941f240f581ea1e243b6835b01ea1e243bd844b02f503d61ad817b006600d407a85f3098a156c3bd844b0ed903d613e83d90eda03d413387f301461f521ecc05700b214341ad817b07f20f64225887287f3112c44343d982f60d6c133827d034200c401a84d309ce158c2a485db0bf600bc74d8f2b1efe11a43a287070b1e112c1b28841084a33e21adc27d04ce00c40058009006a015c02c80f11f1e14341f0841b07b2397c32987770eda1dc4088835a87b3099c13e817b0aa200d401885ef07ce0f047c780f10be2194c226884b109a1ed43f985db047e1c7a1adc4e71d3610fc6bd427d82f61134427417b903606841338033006a05ec40a80f1200e17f440f84dd103217642b181a58bf600c401a83e101e6106c40786210d1a20420bdc1a50341056632c815902f506962ed84a504ce17ec388841b084a069439e87491e56189440c82890f123e3c3b5881f196e126c3d941a5901e099c3208e3b0da220440f683c307f2197c342827d0f9d0686018803500ae01641ec84b30dc206840d284dd0a1a1e243b583e10bb6099c2fd841b0c421d143e7832f014619fc3f78e8f0f6506960d08813034a115440f41a58dc206843e7826701461fbc74787b305160f642ed81a521b62d3c40c41a18dc20f6425981a10a7613741ad90db0c690d6e1ad81a108a2214a29dc3d9096614ec029805700b21e2428683bf005e00d467e8e2b06ca38d229dc1a10dc20f64133876d0faa028c3f98e8f0f6a19fc7a98ff687971f9c0518e8f10090d6e42481a187b2152437085db04ce17ec25286410012003c1a984450e22106c1e581a106b620b474d856f11ce112c430875d0eb621942bd85550e3a1bfc32381bd0c4214ec27084ad10bd0f2e02a805907b21b842228711087a0f3420d85490bb6099c2fd84b300ae1c6c31087450e7a0cbc7768e3b0972112c43285ef0796217c2568f0f0c3214343ec878901461dbc3fa81711c921eda1e5c2671dc608ac3988459063206041e5471b89ba1384787885e8e2300c401a83e08de317dc2f787c48dc32bc440d85c308a222322e1c5ef0b851a060b88cd487b30f64340885a87b30f64340c5f30b850f6637088150d021e243b8802f0016002422888730bde194442582d700f61fdc08883d88d032054029805700b21434340886e8dc3099c02a8053006600d402b805909ba401c40a885b10e21b8443783bf073e1f7405187f71d1e1ee4151828b1c151b8601a8033200e216c40a845121b621ca31bc4e310d918d642684e71095134e20d83e084cf134c13388228b870154018803500b218da133c4d304ce222402b85c300b218d4078850d111e1af4370824d111e015402b87eb05460a2c70746e18c6a134c2f887c88c6b134c31a88948d7b01540298033006a015c02c84dd09ce401c43c4681877e0e7c71a426789a6099c411463787c23d541f3426789a6419c2e1888f00aa015c31b88950fd619d43e482a30516099a31bc4d30c6b112c42c45fd806600d42f985ed8aa613122e1c4d30b86208a2e4c2df0881170e2698859180616ee222886a8b371294419453182e23e0a258c055006200d402c85b7096103d616a80f489a7123473a44b18b8a185c21e83e4893700c401a85f71e52123e2e983e6891b00c401a84898b6e17141f344238bce39921ecc10b197d04566548d21022a346a1e5c0911ff2404a1d1c1e10ec90dde3fb80f110090dc63ee80f10fcd0d262a3854f0ee10cb63ea87b50516213a134c7e70f8a0a2c4464267805e00cc078887702e207c603d8ccc83db) (q (ReplayFast.packedGroup 6 0x36ac69a8ce5074609546f78deb05e6049c6c0403d8416075c07881eb0b46039c02a8053005e00cc02b861d007a0a8c0d2823905b20b5c07a886f0ee21ee410f828b1bce369c0f08cde81eb07ac2d185db01ea077c10f90170ec9077e02b80550c3a0a8c01780330f821ddc0b8828b1b5a077c66640f580a607ac07380570472168c764875b0dfe015430e82a305da17ec7a887c10eee0a2c07a41a5807a028c2d182ed0416075c0d2855d05c2414c0fd821d03960b8c7a88376807b075c01e82d704a2157429d4251807a075c0d285a30ae2082c2fd805703d60164078861d0a1a0b5c129805301ce08e41fc825106e10e8e018802f03c2095c6534251805e00cc2ed853f09ce36a47bd8ce31bda09441d143f983d61f8a129c1eb0fc6075c10e84ff0b46087c3b3403d80ae07ac02c81d701e2187428685fb0416168c0d2803100660b8c01e821d043e13fc2a487690eca176c27382eb06b640a412882531a5d0b8e2fd81eb0b461ffc1af87c0807b075c07885fb0416168c0d282e305c200f41bb87b906bf0b041ad403d80ae07ac02c81d701e2187428685fb0b4615c401885db0a7e139c7a885911ef60bac39487b10daa00f425c42e383d6168c0d280e700a6015c11c82e30a923b3c3b442e380ae07ac02c81d701e2187428685a3034a0b8c1bb87b905d6423a171c03309ce3d446d482eb02e21ec2105c1d703d6168c2b881a5006200cc16f8e870d0a09ac144820b0bf60b643f183710ece176c29f84e7043e3dea16cc1eb0b46069417680a30ffe1da484a83768417075c3428e8707f2168c2b887790fca200416290b083af082c0d281eb110e168c018803503ae087410f877b20a60af416a82dd100a1f14171835b111a1814628884083af0b642d18571034a00c401981d70f8a1a1414e87e7100a09ac0e182bd1f01075e16c81a503d6221c2d180e7001a015c0eb877b084621cc29f835f037a070c40282d503f6062c3f3851f1d921d7477687072022134c43f84dd20850d7e0d281eb110e0b640eb877b084621cc29f8031006a0d7c2cf872509a612d46a1825704aa384c1788e0686bf06940f5888705b2075c3bd842310e614fc2d18571006200cc01a8d3520a63be412b82d50b22201439282eb0cb9075e16c81a503d6221c2d185710c82039c029802f006a015c0eb81bf0a8a05c411c88731bee339462585e70d461c9c40f835f1c850b660d281eb110e168c2b88031005e00cc01a888d0bf6131469a8ce50d720b643bd81bf03c2175c3e285dd04aa05c47bd887309ba401a2ebc65f0b450b660d2888d20a60b8c16c44c5834a07ac44385a3098a21cc33a8f50898b014c0f580e700ae08e40d288870b4600cc01a855b0bea131426087c50bae137480a87e68d7306940f588870a86207a351c033006a41ac261853d205d167e0d285a31db21f9a16cc2d5100907ae0d282d90b3e07ac35187c5041605c42fe88728ceb0bb43f3420b806200bc0198d31026a33520f5c1eb04160b622cfc1eb05b2168c0d2802f0cea082c35c81dd19da0b5c2cf817106ee0bac679459f8b4615c42cf87b08d730b640f5832d841600cc6db826985ae00bc0198cd5006234c40058009023604446b5420b805e00cc0ed41eb83d609a415e820b1f1a19d402a80570d720a8c19646b9806200cc12882531a610cb601880331b66095c69b426983d6082c33a85a305b200bc01987af05da40c2105c1eb057a0694018803304161f142fb826b1cba1f9c14e880501462232105c1a503d60b641268fea83d7168c16c81bf0b12069436881eb04160cb443983c904d221fa1adc23f1e6909a60d2888d0bf61f142b887e704d20bb411e86b8841706940f586d10f8a0b640198171041636ac17a8d7e841700cc6db41eb9f26168c2b882d9037e1b4407881a505ae07ac3dc837705d63d9411f86c71e6a1aa42fd8603041621c41ad886c83d719042d1857105b206fc36882d7005e00cc01a854b0de21b840b881eb19aa0d7c6df46e18b4606fc2b887b10dc20792378c5a3037e15c43d987ef18be1b86175865d0d391b4633a86a38b460b640df865f8ae2069434287e71f02201207ac5db006603d46d384b50c450b660d282d91f2600bc01987230ef50b660d282d90ef6155c32f80151119197e0d2802f00660b8c390880485c717ec15e85a3034a3cd411f82dd0f890b6617082d90aaa0af42d185710eca0b5c3b482eb038608fc3968f350d8e17ec30186a90ef22f843b942d9857a168c2b882e305b217263b481c31f021d9a2d1c0e70a3b1e54226878e89ff0b84829403d84a200f2225c5e51e250f6607384ff0ec50d8617585a284b30b540f941ed873e38c20d2c1ed034a112c228884883db069422a8812834b00c401a83e10836115c1b083d903da300c12c85630066206c2ec81a51d361374803881486c317a422b8259006200d41f080f3083607b440d85f31d3620521aec44b1099079e166854d094a05c40f38e4506ba0da448d851c83cf0b342a687030e161bec351836103cd13fe764876684b3115c073802f0066096427f88190f1e1ecc3b5865f05d6172232fc5fd102a151c073878f005e00cc78185c98e421fba223c4470f6914ee0e581fa89ff096401980350a76197c1c780e70d0a13fc15e82dd0c6a0d243b187130b47070c2d144ff806200bc019872304d6) (ReplayFast.packedGroup 6 0x62c3d2803d112a415443f84df0306371a004c00f01e6039c005818d019e00243c7418d806600d4261901d09810026005800d00ae039c0798ef1031a07c4004400b81e63bc4005800d006a015c02c85070a16072c7ce851f20c907c671082091bc9033e0798ef103f6003c40b84df10290026004805301ce033c0498d13001a015c07380f31de206340048053019e024c0f880310066341c6828cff0402095c12a8d0b1a1e0bc468641fb801e002c40c41cb806600d402b80590846156c28584c0801f03c4067800f08ae20d2007c05300b2002c06783b901ce00bc019805703f61e7c1cb800f0472370c3b1400f81ce002c0fd879f072e159407887a50a9a0d440298059019e0ee407981f1001a00cc02b800f08b209640e587510dba1c1c1bc858f0632137410384d5031a1e742648da084b300d471341cb8a9a178432683690395081e0738033006a137425a905c801f039c00581fb0f3e0e5c0298059019e0ee4079800f1bbe0ca41038e2d1c65081e073800900a6033c0498d1683f707ec00580f106ba221a0fdc05300b2002c06783b90012039c0498033072e07ec6198c371a0636e42a18205040e0a34845872483f700c46a281f104aa382c0f882571c2a00bc1798cf7024e363a0e5c031005e00cc656825719a503ce078803d112a07ec01e800b111207c40e5874f0dfe03c401e88950bc200f40188035180603cc1f0888f108a106c35e85ff0c41072e01e800b111203c444a81f101eb17845c940cf807a039c06787a901ea202c0e180f1112a07c4161823f001622242a082ab1e9903d601e800b019e22240788895039603d40fdc86b08a2208a0e5c03d01ce1ea410e821f04b21df207ac03d019e208c01e800b019e222407387a90ace07c402a805300ae016407a888f059a0c9c11c81cb03f61fac2ad8bff10f10c9e01880331b5634d412b8dee859b00f40738053005e015c16a823921021df207ac0f1007a22542f080e70f522e4c3a886a1218a03d43be4259805e00cc12c40cf8b0611cc067860f09610a5e305903283e307c43db80f1088e1f120f8c1f1007a2e343e441f180161f040738781007a1f24006805700b21854307818d0f7a1f0c28583d50f5d079e3078b8c801707c407880150aae147c01a83a5001600f4073805500a6003402b8059031617047ce87a9112a1df443c882303ce220a0f8c00b059a015402b829705aa0a8c0f8848d085907c62fe803d00aa014c017803300ae016444787eb0efa21e4145817103e2208a14bc29700160b3415e8327065a039c3d0880110e20c14434868c865b00f4073805500a6015c02c828b0c0217f43cc87f705ce156443688790c2a10b2193c5fd0fb90a5e16680f1052e0c9a155c7491cda0dcc155432781e200f444a845710450b8e01e80e70f52137427090550f390a5e17285770966039c029800d001e015c02c8557206a08cc2e685090c2a3e946ef837f064e0a5c1db400b80ae015401e87c9065a0a8c3e187af01ce00340c5878100160b8c7788ff30f7a03840c183710f72154c835437180ae016425984e10a1235542e582791bb90cb601e8370859b00f419682cd06e313e43e442cd81e2005428f802f00661c8c01e8371059a3e7444a42cd807a0b341bb41e78c7e06fc2b681e686e303c400a851f005e00cc391803d06e20dde7ce877c86e3015c07880150a3e00d41d2803d00aa014c02c83711f3a21e21b8c03316a10cb601780330e4603c401e80e700aa002c0068057065a223c3e18779111a0b340c582a30fca17f44388171185641c4070432d805e00cc391805500ae0cb415187af0eca03c43e282d100ae039c006818b1bfe375413b8e10865b0cb41b884b108590dc64b2832d805e00cc391803d0efa03c401e8895059a039c3d4805500a60034019805700b2062c3f582a3051636b46e48171030621e41e4888285c716dc01e842d0f9107866f78ce503c236aa129c1c30db5082e105863681e303c412982d98c1e1794154c66704d3147c32740f181e2170a129c03d10b2208c07885ba84a3060c75440f198063e3c078825101ce1e6401e805700aa014c02c8879005e21bc40a8ea1091a15746a782390ee220c41dc821f00f60e5c670425181ce14747c78251094a2c0c29f8567109e190c7508f631036157415e8353207a1de2128c03d1f1e094444485ef1ec617c42738f13057a1f24822877c84a33a84246851f08ee19b2105c4e709c221ea0f5c0e7001a003c02c8f6f0afa18546ef846f064e3e920efc2eb03860aa20ebc2c502e20e847b241a585d61cb207ac031006a09bc2e98efe807b075c07a844b007a082c3e182e10aba07ec0e588010582168c0eb80f5089600f4170855d03f6072c40082eb01e221c40f58b030a7e14bc0de9053043a082c3e1857106b61cb42fc86030d8e415c43e40f5807a075c0f585a30ae209443bc80f5034a0b5c2e441a580a600bc01a805919da384c3b583651c2a300c1df40f584a6075c12885a303d6082c07a87770a7e06940ef8571006200bc01a82571966350c25a876b07b20d947a54253806200bc0198d3119aa094c0998db684a709a40eb42518b4607ac10581a503be075c07a81710659077e3e0821f0ec906960f5805301ce015c11c8031005e34d409a8ce481eb014c0738057047203c4018802f006621bc3b887b9043e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d72002c36706d2386c1d18e188007179473140018332001434380870002000c01541fb85d63c820d7c2fb035e07ea156c24102160ab21fcc99b07f2295a13ac61109ea09d2204c16106010fe62b88e5a87b315a47c343d59d42147c33643af875e3f4a1a6c387069a18b21e9c34d077d0f2e0b0815d00cd0f2610f9046876f190c3f043a7807e02941b743a580663b6434e43a3868a0ee21d0c7391d7e336a1c7c16508ea37141c784a0873b059423a849c871f0ea401d42ab85da0aaa14ad07b0cc5011e14a827316d50026004804687170024280437f801216821bbc00910110dce0048efa86e30024337436b8012276a1aec0090ce10d6600483d2869300246cc434180123252196c00917e10cae004873a864f002477a42ef80123b1a171c0091d090096004802480cf002403342ab83060aaa166c8cb059223ca163cced03ba36da161c94105da0bac50e42ab9d523afc34d4297894a178c11e87da82bf057c36041eb88ea24720ebc56703d5066e0e081d6830b066c0c241698c0a05a2148c4810ff10a1e3218e8884fb152c2dc403d872e00f20cec1c1033909ce224859884db0ba4364426b8ae21b2a12cc5871d31095e1738358801b0d0400642158c2e40aa105c5631651082604a8866840f17dc72441fb8bee09b2020c3cd008107c6322904e83d715147b941e38ac21a9a0ecc565050d072e31f8214831b178c33241878bba3c220bcc5bd1ed105ae1e6842900a5049e28f85250715010602280410852184c20a40f389163632078c027178a0d94638403b801239c2003c03b000e061a005c00b17061134583400b88ae002a077c009035603e41d3804302a603bc0c5818f1a56184406480e1081a10242ea8581049613d40e78ea281df0e9c07c81ab003e05ac7fe80e108121752050c0ef04aa0a4204ec09d014233da06dc0db0d9a0bba073c3cd0c2610ba02cc5ff0aca0c6c2718057899612f41bc40558bf6180c5bb40538bd20f8a024c53f0bfe10741ce403d86a215941bc40358c2617a47d140338a8a06fc10f81e2806334f40938cec805f00740108110802b0e7c1cb8a82801f002402087d2801b100c79c80210655002e2278ae4801300f40788015001203cc40540098012005411d8f290bee09cc178805701ce00340c5827d001e12cc078802f006601647788509001609043c588010c6a2774270818309de368c0ee8dc680170f2c0054015806200540fd8289001e002c01e8c4f0e9e1d2437f8e6d03b200d46cf804900a607ac3f54053802a003c0058c4f0e9239b401a874f0dfe07ec144805701ce00340c585df060a180417186228093039c3ce83050fbd00d613e80e70f420c143f24015801e002c00a8c4f006300242fb8031006a0af42478272802b002407887cd04fa200430080e70f1600f440581fb0512015c006818b0016003c2ef84a50c7e17dc01880350ea21d3c77686ff0ffa40841e089dd20aa1374313841b07c9003e07880090bee039c029802f001a00cc01a8057001e1e2c3fb838f098617d42a9818b0f9a1fbc3b482390ffe087c00a880109e2277403d818319ad005607880e7001e1e2c01a80090fee17d43b48033071e154c3ff821f0ace17dc26184dd0a7a1f3400585d90c023dec144849a801f002401e80e700aa014c018802f001a00cc01a805700b207c400a85f510f20b74007818b0fba09ac391821d05ce0a2414e902510de41542b3829710d900560f8800b001200cc01a81cb00920e3c3b882c70fba0c143638eef0e0e1d4c0c68871002a21bc2b3821f02f1063678f800a809307c4005818d0ee21d9c3b580490ef20b241828ee71a6501260048767048200cc01a85f709861374078800b0c7e039c22084f1009106360e580090dda06320bcc009092e171c14e85f702f216420fdc49b0011063600582c703e2039c0068057031607ec393820704120b9c1828eef0ea619342ec818d10e108263ee85530fc5081e00485f7007a0154029805700b216242b3821f0b221a8c26e887910e2415410541fb8016393433983050c9a17643f241f1801217dc0738033006a1e641c784c30bea147c29e85530f1e1d8c073879f09ba00f43d4805700b207c43a887071dd63e743cb850b06d641b43c841f180160b1c073803d0f52002469984510f4229d43cb41cb8016002401980350a7a0e3c1a4418d806600d400485f7098613741c78553001616a42ec828f16061b1c2788eed0fc61ad443d40f384821faa078c6850011002e0048685001603c440f80e70f4a20140e187e701e60c1436386a1001e1dec0f280f10016003c3bd80e70f4a20143f380f3060a1b1c776803d112a087c44385fd10e6063430a860f10fe4084446418d81e200f444a80e70f4a002c007877b043e10b4443400f801e0022079c0f1100a002c0178033057a07cc162877a8017002407980f1006a17d40058233110d03ce10e80f1103e039c3d280090ef61a1440287e7019f06fc16281e50cf60c1200ac0f10029002e07880e70f4a0024005821d043e1dec007c2dd20a5002e07888730b12015c02c800b0a1a03c407387a50ace00f444a8009001a015c342880503161f9c0e182e720aa1a9c43f400b8b1200240738053006200cc02b800b04720a74785400b81e200f444a88730b12015c02c800b0a0e15f47ce400b81e21f9c02b80e7001a) (q (ReplayFast.packedGroup 6 0xa8416f80270c8e173c06283e08ab3291c5248a3906c628ca259ce5505be274c4ad8a2505ce000a1d2caa3129628541d28aa8896312cc2e584b1048211344db44b1938a111425844b38b0208fc2ac84450965172e4d98241137d160611f85808b5f16bc15e823f0482249c4de8d4b136d0d966b98d7506ca32e22c1c5e508623daa27ac39f09e9130e4ef89bf05d624aa013ce55191a3d9c010817905be0c4401382d7087e179432384c30b06032c3088fc301ae3d022e1c5771caa0b7c2e185c912ce08ec49545c985ce0bac51845c39caa0b5c2e18946813f111c04f82e9088a263a2ddc5bb0b87395416f82d7057a10fc22584e90b82170c23290451569170e27782ed208a286a2e0c45b11b516ee17382eb089a293a24dc1ff04220514048816709920e5424d45b983fe08440a281848aef395416f82d7057a10fc22585768b47087c12945a18382154485083b71631093672a82df05ae275457a824d14e1166e79681108b330ed415e859b0b3226fc2648cf51159166e4ef874b117516662cc859b137226cc2cfc445136d166e12082e90c0e198c3ac8e4d216a0a9c08588b08b33158c4f345958b2a32bc08f8cbc8b2b048c09a8d1c8aef000c4578577137d164672a82df05ae17943238613079a00d43fd82a10b1e314464685828b1f10a41e686131f6e0314454841508f22e922c1c3111ece009c46940a79f36055c0a880a700cd15de2bb89d88b0308f450b44098692102403340ef842203bc0a6457793be158c85889b28adb158c2b888a6852b431430382948ab711bc54f8a4516de0afc8694559847e12c22a6c00313a115262258003115d14ee2b385650ac225ba28ec13d05fd145e1d683a900cd1236246845f08c627aa246c9f508d227b2067c98f17022ba44868a4f043e033a217cac11636278c29888ea825304a46618d850266348a094c48d025210ba284cf491c6514064ca839712d9049e23f8145024d13fe2268a4289f319ec38044f5872e23b2277ca19129d13a619289b080bf017c032823889bf0a44265c6131151132600a8f191555005600a8a71073629aa262cd6d1af216346bd409f8f062514493893d127e24dc04f89968937125c56784451645125e1748a23089a28ca232c6531571082668b820919ed059e6f08e091b82059c6af402d8a4e147c016445b91360bb445e4447892e126a211c423155e295417389988847108c4a682ed142d108e17582e9127508ee11d824d80060ba45138449144908ee72a82d714e205fe2248a6e82df112c0b78653119105be22588bf05d20b9c2624003889605bc3ac8e4d00063d9411f817f057a0a9c08588e082ff0b04708400382de1d74001823b047a05fc509832f087e179416b8d970cae39cc516851f1452108c2238a2a82ff112c45f40038896000c6a888c8800705bc0bf80030eba0cbc6a889dd088e32345394003887e29dc16b824d0b8e000a126ce7315f238ec2f282cb09a905fe646817f0ca629ca0bfc61102de1d74197824d089605c433f84dd18820a7c0bf8dbc8503181c14041e38ca629f473b894682df116c0b784650ca6078c264875514f91326225824d0afe132c30885e5047e0afc7b28e6d09aa1d5457e41e388ca116c0f1823f0991078e329843f14fa29dc4ee8e77128e087c0df8c8d1426078c53944c988ca116c21f85e5057e3d9473684c916022bfc30785450d5a323457b44c988ca05bc21f84c90eaa2c12264c45b08ca05bc3aa84c909be2032264cc8d15f911960b7845b087e112c232823f057e3d9473684c915de15142748ec315d913a612685e50c2215fc35684cb15d513267b28e6d057e08fc126843f089617942648ae308be0f6472386110afe132c57c84d58a961ab2265c61109a9132615f85632162132a232c465087e132430384cb945a289422f8660899310fc75a865314ed119622d824d089629c416b8e7315d605c4001824702fa0b2c6da416f88b605bc5618465144e181c86a8adc88cb10fc57785450bca194c57a8a710c1e08fc15f8f651cda1ab46468aea82df10fc1da845b0bca132411f82bf03823d943638e6d0d421194564854509962b3c73b860f12b21ab410f8033158a05bc75884f1158e1b6c51144cb887e2b242b190b11445119622d843f076a1324232843f0996112457144cb899613862248ae889970e6c2b28e77099611244ad44d589e21eea265c5451eca1b1c38386aa899310fc264865314ee0e6c70e44658ade119433086630c0e28b2264c65314d5116e225845b11c513164748e771139116e225844911c102f64f289e313c2116c0858353201902ee05e80bb1a990a46503829089870084011824a8983181c6a544bd8022004c08844b583823d9475289b6883315bc331869b07b2181c51d429188320a445b644b3942608f44df44b1938608f450a41859b76376c7018d5d02cf059c0c2449b918e0b9c455449785d60ba444c448f888a2432246c5171a71122e1d983b1007618e42ca830088df11bc48144738baa0f7c188802688df11344724451889a2db2223c4df0cfd11060948cc88493092408682b4885f348c0968caa88471844197867f1d22108c0d581ad0c65108e7d4818a883706fc372440d80c639ea1f1c23f0b350da627483e286cf15a42b189a0864b0c9417482ed12510d8e253831b0db100ae2b1873306c6) (ReplayFast.packedGroup 6 0x18440028011042e07348568211037a14e414f80830302069c34b8319002636e467781dd1be1004e2bb8e5505ae0af421f8013019202ec05e85630ad22e4205ec4ff0cc6393c80240bba0022772009c5770b22395416b843f073e1eac0098aa315722a541ec83c31af9004e2bb843f01b6129c2bb8551018a0f642b483b70eb9004617882f5044a089c31c8437086a004c1a48011022242e2047c0910b0e164472a83891da214e41ab8259042e102c1788c410c7210d47e2400d801a000c73b85911caa0b7c16b82bd087e0ed470e84c908fe15dc14881c118e602f47b286c708a62cac59385a0801b000c73b85911caa0af421f836d076a00340e08e1d08fe15dc1488c73072a154466e80c8801b10fc1b683b51caa0b5c05d40039caa0b5c21f808f001a0ed400180bb89923872001c0cb011e003472a82df0176000c229854c800710fc1da85911caa0b7c07280f102fe000c495417f8ad6129c0e086450aa20d4485086830d8e1b7c7b28505125903c622980f081cb07043228e5505be0af42b980e501e215441a8839518de1c743638f65060a167a078ce5505be0af421f8003136627644eb90d31de2277a072c5911caa0b7c15e843f01ca000c4d985a313b103962538573038219142a8835121421a0c36386df1eca0c1428289b48177191421f808f0196164472a82df057a112c06980bb01ca03c41a8817f03861cb436386dd20b214142a188fa82ff111445140f1801a112c078889e801b023c0658755001903c604780d30196112c0788167888a2302078ce55057a023c22582df01a602ec072872d0d8e3bb406582570d6a0a2426e8c410c1e0032072c44d1161034e72a82df0a9102ee05d808f0196112c0068ef10eaa23ba05dc08f019610fc1b680e4811f032c72a82d70896023c0b7809f05b2111a04fc445119d023e04f80cb1caa0b5c0bf82d9013e032c72a82df05ae13a464680bb1caa0b5c21f844b011e255c2328ab50c860d4c2b390228177395416f82d709d20af421f84ef02e211141d2409f8196164472a82df05ae10fc225861d01a61d5407880bb191a027a05dc2eb017503c672a82df05ae03c2069c0cb0382164472a82df05ae10fc225861d01a611140b38c8d1de2023c175809e82cf19140b382e714723c542ac4167931225d422e896b06c6261a069ce5505be0b5c15e843f0966034c77880f18b92130c11d896681a70704069895f125625644b084a7047e0d5408585450ac21a2a069c2e7144628ac51689b306aa042c2a2823f204d032e72a82d701960b6421140cf953a113453840cb81960b64064c0c915e9032e32c80cb089610fc72a82bd05ae1644069865905be15dc067848d169a3ef42c0903a81a7230c45288f911a215b430383051dde1d8433184691201033e4bb84691305032e2bb800d0192395416f82d7087e112c065894d138a285c55588d10ace0a52065c577001a032472a82df057a112c2d780cb1186240426088a48197395415e81c1054a3bbc3b086c70d420b7c21f844b1c96323478d80cb207605c449840cb87f240ec4c840c99caa0b7c16b844b191a2e3c5028aaf03362452062c5771caa0b7c16b82bd087e112c25a8eef0ec219844fc8c8d0336156a05dc445011f033c554400d88a615da002ce5505be009c2c184dd087e00146468baf0b86395416f8027191a160c21f83d3001900a600f80d6801b112c72a82df1eda07fc0138583000a15dc0b781b71e4a0bd421f82d709620f8415e85e50c3a00340478629086a141c0d682110282051404884df02ce1664264823b03822bf45748acf1602152c36284d4801b10fc7e18e5505be009c2c180050aee05bc22581b71e4a0bd416b84dd09620af40698fb701ae007c0fa8211028a024426f8599047609f457e400587c2009c2f280051fe20f7a002c005089639540db8f2505ea10fc16b82df09ba009c2c184b107c216442f2861d0c8e18a421b8435191a141c7b6805d032a06b41e9800d0052035c06280bb08b20a44750851f0a4a0d341f385d3061902ee0648e5505ae10fc30e80cb01e20e7c70d8e011b7234fc6ec8d5b027e095405d827b052503c62c88e5505ae0af421f80f1024f113455140f1851e036c77785cb0ec207ea065c185027e0d94065839f1312042c4a8409f8f0e027a062c21101220a4424d85b8805339541e885e5004e10dc16f86290c8e0f8422581b71e4a00142c18c8d087e10d428381ad00ba0f4c26e8f6d001a00a406283e681b711145c040cb9a7e046c67740c9887e164472a82df05ae112c30e85bb0f0e027c222894a805316440108fe90172137472a82df087e112c30e81e901e2314c5fc859d0b76027c13c80e901b500362258e551e4a0bd42c882df05ae10fc2f2861d0c8e03840a18141001a03241088bd7071200a40788c31052216642dd809f09de05c422d4005889639540db82f507c20b7c01385830b220b5c21f85e5049a032c002808f9fe20f92002cf250b0617943238629086a32342838f6d009e01740d683d30c9e0f9c28f85270ba60f441e78213061a108c093800502da023c01240058522001467845cb8c0e180c3028a3a8197395416f8027036e03f43c680d707a2030c2f2864701960f7a0dbc3e1004e10fc2f28301036e171431483de836f06dc6468dcb0a0d0f8601385e50c5e0f7c317862b1caa))) (q (ReplayFast.packedGroup 6 0x17410b41f9879a17bc1f38647191a17c418c842702ae0ffc0fc432b884e0efa18cc427080a080a186c5ef191a193c1f38fd90a3e03741c341f98c8e17bc64685f104060f9a024c049027a0c02024c0491fce0c02024c0470c8e17bc646864f0a3e1484292830d009211e41c84049808e191c2f78c8d0c9e14841868429085616241da8049027604fc79886190a0607e42f88cca861b0f3420080dd00da0f9a024c0470bde193c2908c8d0c8e10a42c483b5061a01b430c8503052a04bc024430d884e011c64685ef079a0f9c18b82d7005d07e60898135009106b60fc84b880bb1434281805d035a134404942c385860c3455e82e714cd0c3616189ac86072ce4181846b08d22c4a181cb1f08da2d1216cceb51d6e134a163cfb702a10afe28f852704250aa67fd827e85233edc0a641b58a7e151423741018492091406b40e99cce390415b401581d200547ed40e981d20f7408080150b1235a47d88e3f0a3e193c0da827b82ca011a0dac15520e606d410cc34b0551085e0248123098904c614e8302824304840988d28824304ac1484001842e0002082c1210cd100c60188d8681d300547ed80151ad204042c486690b6e17140748369020a0954839821902a904160a88153057e09ea074c0150cd217142db8101020a059407441ff83fe2f4a15fc49f055302ac1dc4219815606d624f8218824338fc2e38f16820300547624079836a048200ac477002a01e408080c101ae17c4023429985aa0bfa03cc477002a011c14c802f0bde3234327851f0cce171403c8488853311dc3248046826304c469e4291826e361a130c26105f909de087824700490986431830083bb077406981191a3d07fe0958119025e328a0eec12b01a7034c6b3411d8236047467640e986d210f200bc58d1c4100066fc8de31c16358468b809901d2000200ac477002a3d8c023401583ba0a642c482d9002e11f423b82f5020210f46eb806b008e323472f85f105ae00548048119025e32ea0eec47703b9078e1ee806c83bb005c14c83dd008e193c2ae858905b204040ee84c50432020c091804999ca33f42c68cf6802b16240b7822703c60a4400a816709ea0122089c2c71a69005e23b829904c2162400b82f505b211f403580470bde32343278f0d0aba07fc73a861504ee078c089401785320afc2f78c8d0c9e147c18684770432098415485c50632005a154c2bf0bde0aa2186c30d068e12243334319820e0c02186c49512d10b661a58493081a10f2163cd490b1a351215fc477008d0ace77c8dfc854b0d2c1df41139b1e35140898d78853310c414bc003008d0a567418d808353081c13e417f9f5209240bf41798a6606a2023c273008e115c2278adc8243041c151411582f204540908cb51a310a4e16082cf143d09860328f4680db01b4130827c849b093422a81e885233a4c5928e93072e2baa13fc29104fe04dc09c8ca4852304c4018427f998204d4690427784ee349c663811b1ac909f60808d9284f703ec21e8fb506d109de095812f1961097e7f0815484b3158c598420387ae080c18b416f82de2bc2024c8dd11c6012446f425581f63f82076c5410a8a03b2126cafb20922e7211dc5e11ef9089e2c4907f073639fa10bc2171c02356c13d8dd8842f085c6ab82771aa5085e13c827f1b9d080e25788d283ff017c013843c8367142c28181b320dd05260a4841483c716240f181e983d22bc200bc3e706d2005c03341f585de39ba052c03f014a019a0f4c4e31711078e0b784e71d2507860e0836283bb0d3c21e41db8a82176415941cd989e177c41341b78b123e84280895c835f011419e806681f303e47f0419d9db62c7a0cdc299035d065617482eb127105260a4840e830b27044f982eb12590606124813f02ff3a540124179822a04b4374416f96060e7c1cd8aca82d3186420a4167847e0afc0ce90970319048608e81211949045637781148003080c00040f183c2076c16340ef853a2a82070c0e10299039614e82fc81b7097c66840d3823e34a2065c2970eb1032624583b107660cac01d8235060103167368e3b04820ba47bc40bd879a109c1f240bb868a3d1203ac07300ea085a04fc04506860dba03bc63f1d19009e03090ba802708741804011821605a2006c8fb200a2d6a002c4470b81000e72a82df000632342188583004e05e431c805305e6366c25180211f9d000e2c88e5505ae10fc00181ff1cee003464680110026001423f829100ee027c05d84c91c6502ee17484971b5e13fa04fc44d08a62db203bc5911caa0b7c21f807715b62b3c5828a3103c6277c57e8ae9078615942a2860d0c8a070412084a50bc60d547b840779caa0b7c16b823b137e0ba44d94013800639dc72a82d7087e0ed42c3809100ee184405d4011801a39540b780031cee0b5c2258011091e2452008c01105d2059c4614011813e2342006c43f089600340698005076a387427a8911072a23c2002c0031cee395416b809100ee184400280111f722c32006c0031cee395416b843f001a161c04880770c22004c05dc00500220734856808f80ca0efa03bc0910b0e395416f82d70bca191c04784ad04ea417c03b8c41116a13dc204407785e20bcc0778fb900ed023e04885871cee395416b80050022310414f81cc8027000c006808f08b239dc04885871caa0b7c16b844b0bf2) (q (ReplayFast.packedGroup 6 0x2922065c2c90a82158c2278a3308da3efc5254077889e2aa2037c44f149d001e30884c700ee16b42d983c3078e0f1403780cb01de17a42188aa10c620a245c38aa713fa2c845bf885109ba15bc17482c106be3e0428782d9045e071c0e28199000d032e30880ef078616cc2d685a70782032a067c56f08da3e42065c6110bd210c4550863105120c641ba84dd09e2032c2b7846d17463e442a38a9e81972dcc4ff8c4f02f21d3c18886b120d209ba03bc0cf0c1a18440b285e9086203bc55082750c620a8462484f100ee113c1a2835508ce032c085826d08860af416082c50dee0bfc3e3832d0629032e3068abf1566032c4e6426d8216110c37b867704da2e9c19e8a10868b2cec54589e9165a0ba412082c1068901de624860d00ee2e1c59089fd16e2032e0658cda80ef0c641ba807713f22e041d88aa286eb0b3c16489c280ef15942a0860d00ee2aa44e1846d1fdd01de2a0832f13fe2dcc2528076865f0ba4095431993c62c8c54082cf0761033e03786110bd210c4077863109e2113c50f8a3714d226ec43a8a5902160d5423386050582178c067406f8c2217a421880ef0c6213c45278a15146626dc522860508da29242b18a4d0592178418c405980de011c324806f008e0164173cead085901660378059057711f47ed405980b22cf42268ad280b30cbc023839f05ce277454182bb06aa2a0c555800315e2132402c42e780de011c197839f00062bc47c582e7075e042c1e18d6908b20dd42268ac2875f113457642e782160f0c17383af08ce0dd61aa8374875f28d4854896c85cf264c52885ef05ce09047898aed2076243a1cfca9d16ce2d9458c84a70ac2000c57883b70e1e17bc3228f131202424c56e81c1210d0dd622187d11f990cbe778806e83af12940eb42c78c121adc37f901f05060fbc31242079c7a0dac10342bb875e2a42115cf270455033e1b2844280df033c32982bb00de0e7c067406f819e011c66c82c7019e011c16d89ed11f20b2c16b8d631f5201bc5a5817d06ea333a163c0cf058e011c16d891114020b5c6b18fa900de3c6c0be8f8315dd0b1e1dc8047019e158c00182d71ac63ea4578806f02fa0b1c1df87330eba0cbc22689d515d6139c33f43bf93ea2b742988b628773033c16d8046852f178476940cf852e033a157c119088508fe11f85dd06c90a5e14b82ae86cb19142894297852e2bc40518a43089a0d921dbcb3d16ca3f3458c428182162da2117c241045e0a021d9c5410bb2158c7be8f910ea21d3c77686ff09c608ac1f8862080ef178403b43b18bc22e8a1d7ca9d08ce2a0a1d2c3550de90e7e7ca8046872b193c2ae8082825f3edc0ee412b9b12384408c812b025e35dc6a08cf30de609821c6c133088106a632581a883c70bac0f1872c85530b9415482fe86d30da4676435783f6393c1ab437f9e46400a12fc25f02a507f61248fa91dfe0bbc0fe802481f3054c07c815486e315e4107837118ee0dfa1b8c5250a5a165a0fec5d30e1107a657881e903f9005e00b8df482ef06c40bb436f93f610744f5406789fa13ec033436d9f162d9a1b1c363059e0b44459424d849a2bc215dc2bb1735093612682bb089e2a740518a4286d304bc6c3436594e22bd40518a2686c7244c1658a0286bb3a6c237435785d6220214ac55f11aa0b2c4e442938dc60a4c14a82eb124d0a5614989b08093012414a408f881a434404782a280bf017c7a24353839e0fa21a7c23302610d3616888ac869728bc58343478bf63d3c31143458bc616aa1a0d0d314490cf632283e2865701245cc43198a8e3e42079c3190a1203cc6c843198906121c2428d8a862f1bd486a431588de0f8c45c42bb889e2db2126c24d1559002629985d100120aea132c44908aa0992186c9af10ba2afa038cf23010202c4038838c85bf233c03d8a6e849b09345cd42c79202113447142af88a22bd2152c44908a62b8a14acb05072a2cd213bc57b214d09965c18ecd170d09360518a52841f00fc022838884130d448114203951628dc79e897082e705cc292820e83c7393c0fd401d803a078c25584ad0b120bc431d86cf0f1a09320f1c0470c8e08241fe83ff0bde078c1f385ef084e0ffc32382df05ae323410142179e460532104c0470856007417a82df00d63ffc66582c680930824024839b159d08261cf8048840b20dc10082051a1107e66a282090d3e35820e6cd4119e6046c6bb41b3821a09da0cfc6431df905e62a381cc82e715e41d741138a8a0f22050c19f0141041e294817881bb150c0b940a58c220d72036c3cf0629015e2b5805680bb192c1b8404996560e5c57a4017802e387200ec01d00ba0bcc13283dd1f6e1bcc0a883ff0091017600e82f3003a109c02e810700da06e40528ffe80db017406e858901560a9202ec01d05e6017400e858900da037614a812b022502fe8688e8080db0abc646804680bb162402383cd191a17bc32783b507ce147c292847901ba0e42025c15516be031c0124049808e191c3c6806c803b007418080ad008e0b84041401d808e012400e804b07b60f7421484270b12191c3c6806d0c3206cc10b404b803a01242c4834b016a0a941da804b015611e40a78405017e100c1a083dd00da14ac29a8390803b011c2c48049060205841958429084e0f342f78c8d05ae193c1f38527062e00740fc8145061a) (ReplayFast.packedGroup 6 0x113c06585d914960ba414140cb889e18140b282c908ea3df483a8ba30ea2065435090892072282c0638111144a230425b8074819310c41ce4099889e02ca033c5fb0c0a2a5a01bc54106c2004630289870766262a003c059000e25940038059006e019c0088b6116762afc5c384670502042c37e8eef14d2432411482bd01320b7428c8700802300440cb8011219208a46508099053a01de226834a80232d1c55390c90452328404c829d00222932033c119089e0714227807702ca43241148ca1013217dc14e829b04c6019c06482d880cf15ec2a98575171642b413b803f00cd0326236856f059204ac1748a4b148a151c7df40998af60b942ab81c904463ba47ef831303ed01de415857b02ca43246508edb163e0a74064903505c900de01b823f006e01dc4d78b6116762e1c0f8810b0dfa3bbc3828a6880ef001c02c87a700ee042c04c80cb162a25fc5ae835505d609ac2fd831681971e9c065409982161e9c0658b15108625fc1aa82eb04d6077c22182bd05820b1433b89f111fa1d7c0b280990831032e30280cb03e219dc3af869b03f60ba44a140cb92e203ac6a540778f4e01645a3898d0c0a032c1508077057a0b144858165069d01de30281fb0eb239340e18ea5149900de01b8119089e0714227819d05b23d6423686050ade0b240e182eb03f61d743ac8e4d060a16c40e58a24806f0164003803700ee00dc1888037067a113c50a894b05562774279861102f500de01b817502c6113c1648a4f131e0c142f484310d8e099c776825116f500de2f4843104ce172c01b8699054e0b2469280b388ae2b4201bc5e90862099c34c80371eb5026e3028ac11e5e2562043c943014626aa01ecacb0146288a01bc2c90c0a0bac236869b03c61d647268305051e16cc22b8a2b13660c6c14e8d7c800f01640038477007a021c54c8a8b156e2a9c2b280150786119c1aa803712aa3aec6ef85f90c1e277455d831b1f9a1c3c38a8ec10dbe1bac221837d07f6042404280d902ad00de1aa8467156e159423b8ddf13ba287c18d81831d521c5436f803706f1021e0438b3316b22dfc0f886fd1dde026c28889a68137042c3828a60810f144423b81e71bbe021c5ae8b4712fe2d5c0598a40810f14ec04d8199010e067c2ff8fcd0e1e1c5c7608e4d0cf21aec0f88a4d03063aaa0cfcb7914ba042c0f88ef30e09021e4458b83010e2eb20cccb3716422cbc51b80b3821642a204dc98d12e21e8c04389a2807b0164003803d01360c5201ec059000e00f4077809b88ee059404d403d80b2001c0f382c908ee05947758b8d0afa16142fc809b160617640bc8241063200f40598199131102ce129909704ad026e00a849c807b113c5ba4007800e068c003803d168e113404d403d800e016418882c902ca0cbc2278a38800f001c01e820317622cec4498abf17662e1c043c31b0ad6182425383c308ce0d540f886f90dee1b7477686e706fa0de40ec873907ee0fec2c5839909ca02cc143819f0d0e071c0434203807a08ba0b1c44f1645031624c8163074500f6062803d166615bc55b8b7f077607c201ec059000e031411f8259007903ae16282bd16420b34085900f12e228dc1208356807b1e9c302865b0eba1d647768ec1007a0b04162820303e22de44fe890b07422ea40754203858a0af459082cd0216403c101403d8f4e181432d87591d821d7436e828503e22de418d803d15cd0a16302865b0eb23b0459083c30216110c28d8f81146d031600380c513ba03bc2b482850eba1b7419e846d0636113c01e8a6e867b113c54040c5818a016218cc44f163903160b282c9089e115c1978a24800f016400380c503472d840bac44f169103160ba8b4715321e9c0628edd16b9031658a856f1532290417486070cc61d6472681a3018a27c20bac175062b113c5a1417582ea0c462278a8e82eb05d422782d9968a09be0518a3882eb0b242b1844f14722e8c858826f0bbe23dc0ba8b3e854f113c4ba4007800e0162150ce9d17050a163998cdb15010a0e2a085630d4a1764005417582ea3f02137c2c917461784136c45713a507c6233828081971e9c4fe80cb131904c64fe835f131903be2278aa2818b184407740998bee17ac6e9813108760cb2037c46d03c5001e003806f013203141368abf176a2cec5d985650c1a05945c3810b06aa119c14086f90dee1bf437f8eef0e0a07c44d7892504420b7435782f9174e0a242ed8f8484db004411fcaa7032f113453d40c5845e05940628119889e115c53740c58146090416482e916063e5c3ac8e4d054e042408f81190246348c6c28cc31f620b7410b409980de183400380c501322cec55f8a11176a065c5c380d58786042c233823f0501026630684c70c820044401880715162adc4e68abb0ade11b42ee823d0516196c1a3875d0eb613b427586dd0e0e1adc37f8625083e29ec1a88397051a00f41bd83ed07e602640c38283050a19f425482ed01a90046051824105d200445c140c5800e01bc062822f889e071622b8ae8818b031422781c519b61d643398aa301ea270a0e2c44f0631031630680a304820b2406282e9089e143c3a48f4d13f5032e16081e280df01bc0658a6883330f0c08584670331032e0658a1e83330d9414040cb946e336c23687591d820a04526406f800e01bc065844f1429032e0658179889e)))) (q (q (ReplayFast.packedGroup 6 0x36c5bc831b00ae137431c86311b363d0206dc5e908621844550863105121374278818d16e101fe5a38b2115ce0d444c689fd170e15bc42b8c49149a0bb4155869b16f21d74350807f12160b2c81181bf0aa243145b884bf16fd01fe0b282d51cce3bfc05282fd00e2043c06d807f0251042e2b7869b17864232067c3090d6502ce02c80070166090c0b28e3d05a63bfc0ea82ff1f5a033c1b440b38166071207bc9ff196e2434076c2d51cce0bf466881208167001c02c869902ca03b407b80b319b61d6433980e081f332dc11d890681ef15bc16a8e6b12720bfc4ba892f0c0e08cc23682cf0bc205644c440ed81ee03e44f588f7196e1d2471d80ec81f303dc03b816519b61d64339812b05da230465b89b681ef059401840ed9d9228e2070c45713a632dc470403185aa399c72882ff05fa043c06d823100fe00c2064c0c908ae2b8a064c0f504d9031e30286a481372844165892480ef0b4416788b080df01dc1e1806f01360d5423384430df219dc383875f19b6113c5d98925135e3ccc585409b818e0b44599809b1675031e478809b11e901be063809b0192113c492806f161503262278b3a80ef01dc06480e119b62e1c168890c81c31d7438380cf121626345738f3316fd033e168845711c1032659082d111d501de067820b019201dc07686050d3211b466d8f911f7e1d742d281cb15c9016e04080831e46006402d80e08137158c04d406f80de26ba067cb03120e2dfc5c08b1d0bfe17642a780ce8193263c5918ae900de2432059c0b3168d031e2278b33176615bc04dc3c30e6611a41d2869880ef242c4c68b2100de2b9a038c23104b9019e16a8fa5063a0c2c3618fab03e608b4805818b09ad00e67ef8f3700b6097a005cae715d2274c4ad8a250a8218141678296800f002c003805908ea3a8428f855d00e217c423a816500571274006cfff1f3e400a005c00700b2002c01584770a22377c4ee800d00ce19ac5438a9512a2286c2b5831b06aa119c30483c303063aa438a86df0dd60de401c83f680cf003423b866b154500362c4801508ee17bc1ea85c5001900ae005800700b23e3c015812714ed00ae00185f11cbe3234750853d00ee026c7b182bd02ca3e3c06384590056035407b8a9b00ce032207bc0030be2397c6468ea10a7a026c2ff80f7089a29f207bce5f0be2059406440d5889a29e204dc56514de2a9454f89c3119e0e5c2f1817109ce06b2015c0770416026c06a89571292254c4a3802b129d03561aa864301aa03dc07c8a6d119a2a4c81189c081f30d5432183c3089a110c09188c903ae29ca07bc6f90cee1a843af909f14fa273c86288da81ab29e455889cb2046235a063c49d093e08640588155018b3edc7ff409b9552252c53782df153e233c320835103ad01de5448a81151a29fc535802b1509002e003805900163bac5c6851f216500361ef80c50939002e02c8007001617c47c7800d16b62cd4507800305822c0c2ff80d5170100367c7800316063234750855d02ca031c22c800d11ce15bc3ae87591d8201dc140844d15a901de571890716de1294850400d963a1134564400b80b2001c0058165000617c47b18e5f191a0af407b800d01362d4c47f807713e5026e226809a81ef2e145b989ff00ee2432005c059000e002c7c78165000617c472f80c701ee021c06440f79f1e05940638e5f0be21814064c459191a06d475085630cb61d7438380c9200603660ee8fdf052103260a590371f723ffc10e8f9f0b260e4c31e40c7893a127c219821904bd021e2fd8607147d01be1cb841a80173e3c0b280030be23d8c72f8c8d057a002c581806f166a26a45828573018d01be2fd806f162225ec6928b4280df17ec043844d163a262403789f8810f2b244ec80d515c5002e105800b001a021c4c080c715b5021e10585ff0136031c4b9893501aa021a063c645089a2c8c4ff890d04122dca04dc5ff159e2ba406a89de801b2c242268b8480170034005812b05d606144bc80771141002e1818b1315ae25f40058b4506a216b40ef400d8c0a002c006812b05d61134043c92f1146261403bc4e702cd003604d8cdb0eb23b0472681f112b606944e9400b8606105c0f18963089a262a003c00d047e001c02c899d001500c608b838d0061002e02c8007001a002a03ac2c1058a22e2005c00b0b0e024423a816514162464844807116be042400d802f018e012c177807521463b440f5821d044a145c04c80f700ee0bf415e808714d22c2c06c8924810f3abc2da82e908d2290203bc10b1705002e064800b010e26ba005c00b0386042c03b8b6114d20c3407c82ac80ef01dc085ce9d170d03e6085851501df1134585400d80b2001c4ce8007001a1b4c02c40eb875611d40b284a1041e057c1c58370801b003411740d9838213e40f24037894218e405b8300801b001c02c803701de059423a82c901b228f40518b0301d625ec0488a0b01f22b5418088fb001a08740e090ce81d70b2418286c71dda20fc2188099071e18e476b8b5481b3059423a80d90bb22c0c21880eb01321284048858712320ea40aa80c70e820442075c605059203642d48f35089e262206cc2c9174605e201bc059006e001a065c919211209541ce4037806e046204cc4310c2215fc550905f071d00de06482c90132113c06585870afe00da065c2c90c0a) (q (ReplayFast.packedGroup 6 0xe4037801100fe01ec0088081010e11241378a8e810f11245a240818102358c16b805b1f5205f42248ad10a622cfa040c44911ed01ee03d801080df0044037803980ea012c040803901160044224808d08c622c44fd836f058a021c4e1408d85960b0404b84490119025e15e8f92811b118c48488cf120e10746b1835c8117012c03a808100723e3c008846308a61124572841d010e112422982a511c20d0453740879ac60b5c7c9844908a60a9474d8ade810b11542248b8281070b241a640818022114c270407f889227aa03dc449169101d672f803880e30354552406f8902034202dd0371e4a016a033c05500ea273202cccfb025a04cc6ca8fa71a8d015616582c1059e2362025c003007309cc008403782622a9a019c09b05a20b3c45d403188aa11245c3402b8102207404140118022004e32980068023016402b899d001701640038057001611d40b28b5f05a6092471e81d503a6009407285390a6614bc1218eff1d1e3ddc008861b040d00465af832309b613641c883870b8a022c05b830f1e7e0be414d8e608017015c003805900161b4c0b28475019600dc23a8165002200ac0188012805727c44dd893313fa11a41768e1e802701fc624801312fe250c4c689a713560f0c234823d213a177464c8dcc802701fc2b8804b00262c0c5308b590bba08f417683c308d2198c6398dcc802701fc02a85dd00560b2c10f8033148200e417680128067087c1e18469213a326470b8dfb0eba1d6c17886a10ffa00cc70640558ae201fc5ae8a65124211a417681bf043e198c6f9875d004e1aa412f80850419012e5bf8b83149a242c14582ed0596087c009ce111bea0bc470240118022004a01ccb5d05162902015c57111fa248446283c308d21ccc1768c73005500ce1278032806f03bc5c34013886211d40b28b5f002500ae0c3875a80270e3c01b401188ea05945af82d505fa0bfc1c7823108720dca005c059000e015c36980870026002c18a8b030bb2059431f8475089e27e452482cf047a0a2c0088b75005601ec04b8d01141642240578ae3120e428c3f8402b85da3b24163875a80232c0c2ec816508ea012c01c898900de241a005c059000e015c36980870026002c227806700fe2d1451c89eb059e03d483a874f05da13344ba804b1681002e02c80570da6021c2b18541002601fc0b2844f001600444fd89f70bb2138c1d982bd2035004602c8563089e1504003816508ea0b3c07a87510e0e00ac25083930b2600c410e8d01002100ae167844f08ea05945af802b00e2004602a801080e3059423a891904aa4222015ce6705aa043c03882fd05fe07f41b9401380b2015c369802b062a015c2a080130e4e1c943398e3b089e0232015c059000e015c01585cb0da611d40b28b5f0132113c4fc8b751492178411e80c90ad218fc3a8874f0e923bb474b8e3b0cb610c41fa838f0455026602b854100261c9c39286731c764274046c0f5136e3b247ad8a0b01c1004e2b1805900ae11d40b28b5f011a0e4c1d683a90b2600ec009408d80b23d7c02b4087889e021a005c057000e002c02c4087810e0164003816500ae2e045a489ff170a03dc52785e105161d3c37f905b16f6002e025800a810f016402b8475010e03ac11b8172810f113c043402b88ea05945af80a51eba02c401540879702001c02c816501ee1d44776874f13fe2d2402b8475149e021c4c78d011416422405780c4810f08f430685e10c7e11d42b3809916f6060c80f84cf07ea0fb42188e3680ff1814043405586ce015407c87491c76196c759874f0ea21c1c77686a10bc218fc03f808d0166241c5a18ae3037e1bfc0f28e4b04021a541fa83f11cae093c31240b389c60ecc08988f6811b03e43a886a1160624248628ae480ff2dd45bb8905043e01fa03dc989002225d2037c2ed0ae2153c06340678bb217844f7404b88ea05945af80970122068481c8189021e012c19181f4801701640b2858900ae11d4003803900ce113c7ac85410bb201dc32687491c761d44350800b1d9227fc48690c515d1002e2b385410bb201dc32687510d4226dc46090c50015019e227806e80732d7c2bf8e671dfe00e42e3824700ce06ca037c541170a262c4fd8563059e178466280c680af015c02c851100b2001c02b807b00dd01fe2ec8f7d03b61d4427186a115c22414861898680f711dc753406f88ee079c082847702ca127412a80a920e64344180405780ae01ec077800700de3a3c03f406f80f6015c0038059011a01bc226824302ca38f41698f0505fe14e40ea81d30336092414d882106d6009419383770e12128a037c44d15b2090c0b28e3d05a6091477f81bd01ca0424037408d80f6015c077807f80f6015c03f844d15b101fe02b807b000e016434c807f0f4e05941aa83c319b61d647608443055e042406990031f6e085a03fc16501d901ee2278057800e016405980571d1e015c5c38b47164231244c6824302ca38f41698eff037a075417f890b149a3eb41768ae700f6042a02bcb8700fe1e9c5a381651cd6242c573807b13fa293404b81cf10ae0024590805716fe15ec114835304263c8c04681a70d022dc42f98553019e17b202bc07b06a227f411e86050ade0e5c02b8b832032427c5b8875d0be61b5c36e870706f603741468085043a3ee202bc39706a227f416584310bd2) (ReplayFast.packedGroup 6 0xac00082f302060094080801d0002366c00f8177002211c417982f7028a040c23c847b054606ac108802d0caa155404780f1007a001470e402d8092384407880048057400c012c00100560bcc012801a80570774012c01d00550086086805b18a10076010800100220074668816a8043007409f800119a2008401282e104fd0096010801d027e0004668801108e211ec13f82d50109008600090d11e6e00760088479000200840a18e6702c200740128029808200a413a803a804b397c012401d800200440b08143079a00743098429006a027c20a401d8022397c00e40219cbe04bc01040298c260f3462884290e19008601081dc804f0f340294021829a42e400884790002366c07f83cd0042007c0128613006a10a420a858f0686027c19483850a4614dc1d3832d011212ec04d4025802211c4733847b0109008e0118139026e32ca00dc01b024a04dc68f402399da04d469e401b9ae2047c69e4001803600447c4800100460bd40b0815d0022006c01f907107d6009c018813b027a00a47fd8077006600b4086810f1f5200947b18058804b00940278043034208e2012c025005e109c1a4832100be0e22017c3cd00f63a2c208402d85ea00448388049005e01fc0168654806737fc6888d5919da34f404a806904f21cac348868f0d7e1a240508faf1b6e069c6ea4029827600040b0815d00220f3400d822d005201445be85c71dfe12f2018c0270002008c17a8161003600448388037028200c401c80e9056e020c2ca80130a4e195401940398062008c000801b004e00dc0a08f9b05ea057401f801120e200e400981cd009201fc2f78655069202f405d8f3b1fda01ba01cc031015e0002018c0010046009c17a80110ff641c41108e670062004c0e680391cbe021a018c1ef0caa00c201bcf9b05ea05840ae801102ae00a47918013010200be008815d02c200a417a8f63009100a61e6822d065a109c03d8411035e0f92013c00100460bd40b0815d0022006c7db88551f3604040ab80271ec63c8c05440279f6e0884049832c8047004400d8001007e0bf401180b303fe09c40a9402385fa1fec1e683eb1f6e3cb40aa815100fa03047cf8ccb0822104c02b806300c2038c30c80f30eae2bc46c1809d02b61a4c3df802905aa009c844802306523454036805503d2108471c40298b36054200dc001005201ac17a8fff002200fc0558001005217bc1e682e105ae191c7db808d006e052c665802f0182006c030804d004e0094125810703a2101c0b4818f04d2086a01bc001005201ac17a900280533d8c055401da0e211c40424001807e0c040b2801105f6007405180011d96004200ac1650089000600080110602028c32385ef02ba035c0618f1302c221547db8165007e0bec0ab80150122025c00ec01d0095005642a8fb702ae191c2f7801501ae007c3fd80290126029c646817d0a0606ea000c301014617bc0a280011f72193a00ac4ad0c320052000c03f01460c040b2801108f20ed40a2808d02ba035c06185ef1cc602e400f87fb1f6e41c401e8e311c3a00047058d61006e374471a40a9809233b40918d70805306440c980610051023632383dd0f1a0232022c099002100fe01f80450276098409d80c4808b3e3c0088045084a011a02cc03300b101de6a08cf302663842022c0b7007e00440458411008a2154060830105fa055479683cd045208cc054849108260b942bc825b07060c842e382b100ee39e40128553190605b205bcf8f015502ce1308ffe815700442388046807f00440558235045208cc11b80b7007e3c8c06382f502ba05140a083cb0102024c7c980b28127035c213801908220c7c04940c7815602dc119837e816f02ac05882f51f2609ec05840b38092004a058c12f029902ae7c780a2814b399c04240a384f60c0204dcfab03ed02668388084812f0f3423983df21ca1042046c3ff04f9022e03d8e7c81030ad42e382b703aa3b547cd81570102024a042c265049900c6018824c806f09e430f8fe48063021422a8449006217ec01b408785860a4c145832480ef192c3a6403386c600cc38c845f00ed02067d482490101020e7cd817f056e0c847fc4081804a0d645cb407b8b6e16f420940578156051c02b841080eb05540a980df0e5d015602a80751c5e0cd471140679e6e03a202ac33700f5012603380550105008e011801f0652018c06b403d809200f2037c06f007901fe03f800480af0e0402b407f858a0b2c274407b86620ce4714407586660cec712404982de012426485fb05820d6c05181b7127d01c6027804d054501be16082cb11a20a541cd88ca80bb0b8c20a404980920caa02dc429079a184c0a4810f00b900f601e907e80af0cfc1de404b854a0db201ec481044e3b7a01ccd371ade046c6744013802635c200ac0fd1b25004e08e8d3c8023004c008845308922b42008c04b002600f401c801105ce3bc40018b030c92000c23085ef1e2601c4322844916ee2b940f089088023012c01c8013007a0044173841d09020ed4152839b002a38c201ec04b007a17bc00180130022015c20e8449009600447ba8ac109022c741da801503d9015e58f8445159500f600984490096015c00180130022114c567803d14d5015e02580111ac60b5c7d482db02fa016c21740138026012e008827300ad004615d80750096))) (q (q (ReplayFast.packedGroup 4 0xe009800d0036000400190d1003b17bc1ca401b8022006c214801280370004009801100f2109400d800d0025006e00080110036434406f9071003a007c0528f22803f006c00880df000243440048153003b1cbc14c8e808037004c006801b1e4600740ee851d0022033477f8098803b00240008cd102a1006e00481548027000400d8cd100263ffa00dd0030027004c0048011003603640a3808a803700440098001003602c4740802721a1006e0088009002601d416a8120802700240008fb719a23f7c0a740098012000400d813f0025006e004801b00220004668801d1d020084868401b8036002409f800119a2007400182a88037002409f801d000202fc009ccd11ffd002600880090852009400880010012004c325801b003e0bcc7ff401f8022000400480130c96006c3098025022a040c0a182b5053e05842df85d300ba18c200dc0ff0b1e00d2009c0130012009400e801108f2000400182e5022a050c0b0802880270044004801d000203fc01a858f0c8e0b940248c6c801300940088001003e004c03883fd07fe0024015801b05e607fa015c3dd0351007e00880010056050c179801f00260ae415a8071030216fc2e385d31d161052009c01f000200ac00882f305ee05140818025003a11ec15181ab0422004c03f81cc803f) (ReplayFast.packedGroup 3 0x11a002c0fb02a900062f88000800700040028cd90005001623b8004800f01cc7fa4005890211c40054003890211c4003400180220024001800502c2000414f84cb006a039c1a1800e800b0014000800305e6004c00682491b36008a002c0010006040c15181b1035606e40098e9f00ca01c41798e7305ee0594004801107d617bc32a86510a4e0afc05a80050492398c15b8d9b0b8e06cc09d851d01e23cc4190830708de0acc10288a5114e3e840fc40058006059400081030546019405a81ab05ee0afc0d881b900263a7c179801120e203c40028e11002e0a52009c003015a0074001800105e602b4033800d802a)) (q (ReplayFast.packedGroup 1 0x12740048481000a109400040058a22085423b8669133a059424e849f000e001412f4007800e3fd40a880191a59002e0b280088003000400540098002) (ReplayFast.packedGroup 0 0x580090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23254 : (runProg 6 (evenMask 217) (s23254,get4 s23254 0) p23254).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h14 h46 h64 h78 h79 h91 h95 h96 h102 h106 h109 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23254 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4410,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1134,Z5399,Z1134,Z1134⟩,⟨Z2223,(R (R Z6230 u64 64) u128 128),Z2223,Z2223⟩,⟨(R u57 Z3003 57),(R Z7699 u95 95),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4704,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1363,(R Z5534 u109 109),Z1363,Z1363⟩,⟨Z2454,(R (R Z6650 u64 64) u128 128),Z2454,Z2454⟩,Z3355⟩,⟨⟨(R u68 Z587 68),(R Z5165 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5701 u102 102),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2710,Z6946,Z2710,Z2710⟩,Z3763⟩,⟨⟨Z917,Z5284,Z917,Z917⟩,⟨Z2010,(R Z5834 u109 109),Z2010,Z2010⟩,⟨(R u117 Z2845 117),(R (R Z7433 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4508 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1210 96),(R Z5430 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2264 u42 42),Z6338,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3073 u64 64),(R (R (R Z7796 u64 64) u95 95) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),Z5064,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1439 96),(R Z5561 u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2505 u128 128),(R (R Z6712 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3531⟩,⟨⟨(R u14 Z660 14),Z5190,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1802,(R Z5730 u109 109),Z1802,Z1802⟩,⟨(R u117 Z2738 117),Z7072,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3809⟩,⟨⟨(R u4 Z986 4),Z5303,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2047,Z5859,Z2047,Z2047⟩,⟨(R Z2911 u128 128),Z7495,(R Z2911 u128 128),(R Z2911 u128 128)⟩,Z4242⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4614,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1248 57),(R Z5479 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2302 46),(R Z6416 u95 95),(R u46 Z2302 46),(R u46 Z2302 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z5094 u91 91) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u14 Z1506 14),(R (R Z5655 u102 102) u109 109),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2609,Z6783,Z2609,Z2609⟩,Z3589⟩,⟨⟨(R u79 Z736 79),(R Z5219 u91 91),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u68 Z1853 68),(R Z5791 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3860⟩,⟨⟨(R u53 Z1032 53),Z5331,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2083,Z5990,Z2083,Z2083⟩,⟨(R u121 Z2935 121),Z7554,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4298⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4658,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1320,(R Z5504 u91 91),Z1320,Z1320⟩,⟨Z2406,Z6538,Z2406,Z2406⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z543 u91 91),(R (R Z5130 u102 102) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1541 96),(R (R Z5682 u102 102) u109 109),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2668,Z6823,Z2668,Z2668⟩,Z3691⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5254 u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u46 Z1933 46),Z5816,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2807 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3886⟩,⟨⟨Z1093,Z5364,Z1093,Z1093⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z6100 u64 64) u128 128),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z2953 57),Z7620,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4416,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1146,Z5407,Z1146,Z1146⟩,⟨Z2228,Z6246,Z2228,Z2228⟩,⟨(R u57 Z3013 57),Z7720,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z315 79),Z4718,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1394,Z5539,Z1394,Z1394⟩,⟨Z2459,Z6666,Z2459,Z2459⟩,Z3386⟩,⟨⟨Z599,(R Z5169 u109 109),Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z5706 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2716,(R (R Z6970 u64 64) u128 128),Z2716,Z2716⟩,Z3780⟩,⟨⟨Z956,(R Z5288 u109 109),Z956,Z956⟩,⟨Z2025,Z5838,Z2025,Z2025⟩,⟨Z2859,(R (R (R Z7460 u64 64) u95 95) u128 128),Z2859,Z2859⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4522 u109 109),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u96 Z1217 96),(R (R Z5448 u91 91) u102 102),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2271 106),Z6350,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3086,Z7810,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z366 68),Z5071,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1471,(R Z5565 u109 109),Z1471,Z1471⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6738,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3540⟩,⟨⟨(R u14 Z664 14),Z5194,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1814,Z5736,Z1814,Z1814⟩,⟨(R u117 Z2742 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3828⟩,⟨⟨(R u68 Z1002 68),Z5309,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2061,Z5864,Z2061,Z2061⟩,⟨(R u57 Z2918 57),Z7510,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4250⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4622 u109 109),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u121 Z1280 121),(R (R Z5484 u91 91) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 (R u14 Z2352 14) 46),(R (R Z6448 u64 64) u128 128),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z427 65),(R Z5103 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u14 Z1510 14),(R Z5659 u102 102),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2623,(R (R Z6792 u64 64) u128 128),Z2623,Z2623⟩,Z3595⟩,⟨⟨(R u79 Z744 79),Z5226,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u68 Z1860 68),(R Z5795 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3873⟩,⟨⟨(R u117 Z1053 117),Z5336,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2100 57),Z6006,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2939 121),Z7578,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4310⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4668,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1331,(R Z5508 u91 91),Z1331,Z1331⟩,⟨Z2413,Z6558,Z2413,Z2413⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R u4 Z554 4),(R Z5137 u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1566,(R (R Z5686 u102 102) u109 109),Z1566,Z1566⟩,⟨Z2680,(R (R Z6838 u64 64) u128 128),Z2680,Z2680⟩,Z3721⟩,⟨⟨(R u65 Z840 65),Z5259,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u46 Z1942 46),(R Z5820 u109 109),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2817 53),Z7307,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4134⟩,⟨⟨Z1113,Z5371,Z1113,Z1113⟩,⟨(R (R u106 Z2188 106) u110 110),Z6130,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7635,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,(R Z4364 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4482 u102 102) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1176 u95 95),Z5417,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2237,Z6270,Z2237,Z2237⟩,⟨(R u121 Z3027 121),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u79 Z327 79),Z4728,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R Z1415 u32 32),Z5552,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2472,Z6682,Z2472,Z2472⟩,Z3428⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5174,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1712,Z5721,Z1712,Z1712⟩,⟨(R u53 Z2725 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3787⟩,⟨⟨(R Z968 u91 91),Z5292,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2029,Z5843,Z2029,Z2029⟩,⟨(R Z2881 u64 64),Z7480,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4210⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4530,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z1222 96),(R (R Z5453 u91 91) u102 102),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2280 106),Z6370,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3099 u128 128),(R (R Z7836 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z373 68),(R Z5080 u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1481,Z5574,Z1481,Z1481⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6746,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3566⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z5201,(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨(R u4 Z1831 4),Z5746,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3833⟩,⟨⟨(R u68 Z1010 68),(R Z5313 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2073,Z5868,Z2073,Z2073⟩,⟨(R u57 Z2927 57),Z7514,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4258⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4641 u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1299,(R Z5489 u91 91),Z1299,Z1299⟩,⟨(R u46 Z2362 46),Z6494,(R u46 Z2362 46),(R u46 Z2362 46)⟩,(R Z3206 u128 128)⟩,⟨⟨Z436,Z5108,Z436,Z436⟩,⟨(R u14 Z1520 14),(R (R Z5672 u102 102) u109 109),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2645,(R Z6797 u95 95),Z2645,Z2645⟩,Z3620⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z5231,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u53 Z1874 53),Z5801,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),Z7205,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3877⟩,⟨⟨(R u117 Z1065 117),(R Z5352 u102 102),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6026 u64 64) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2943 121),Z7586,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4682,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1338,(R Z5525 u102 102),Z1338,Z1338⟩,⟨(R u79 Z2434 79),(R Z6578 u95 95),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3325⟩,⟨⟨(R u4 Z563 4),Z5144,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1643 96),(R Z5690 u102 102),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2694,(R Z6853 u95 95),Z2694,Z2694⟩,Z3729⟩,⟨⟨Z882,Z5266,Z882,Z882⟩,⟨Z1986,(R Z5826 u109 109),Z1986,Z1986⟩,⟨(R u53 Z2821 53),(R (R Z7361 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4166⟩,⟨⟨Z1119,Z5388,Z1119,Z1119⟩,⟨Z2194,(R (R Z6168 u64 64) u128 128),Z2194,Z2194⟩,⟨(R u121 Z2979 121),(R Z7654 u95 95),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4498 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1180 u95 95),(R Z5425 u91 91),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2241,Z6310,Z2241,Z2241⟩,⟨(R u121 Z3039 121),(R Z7773 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z5058 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1431 96),Z5557,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z6705 u64 64) u128 128),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3503⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z5185,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1765,(R Z5725 u109 109),Z1765,Z1765⟩,⟨(R u53 Z2732 53),Z7053,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3801⟩,⟨⟨(R u4 Z976 4),Z5297,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2036,Z5849,Z2036,Z2036⟩,⟨(R Z2907 u128 128),Z7490,(R Z2907 u128 128),(R Z2907 u128 128)⟩,Z4230⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4550,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1231,(R (R Z5473 u91 91) u109 109),Z1231,Z1231⟩,⟨Z2285,(R (R Z6398 u64 64) u128 128),Z2285,Z2285⟩,⟨(R Z3103 u128 128),(R (R Z7848 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z387,Z5086,Z387,Z387⟩,⟨Z1498,Z5583,Z1498,Z1498⟩,⟨Z2582,(R Z6770 u95 95),Z2582,Z2582⟩,Z3577⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R (R Z5214 u91 91) u109 109),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R u4 Z1837 4),Z5751,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),(R Z7128 u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3841⟩,⟨⟨(R u68 Z1016 68),(R Z5320 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2079 u102 102),Z5966,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2931 121),(R Z7533 u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4290⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4646 u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1310,(R Z5497 u91 91),Z1310,Z1310⟩,⟨Z2401,Z6522,Z2401,Z2401⟩,Z3211⟩,⟨⟨Z493,Z5113,Z493,Z493⟩,⟨Z1533,(R Z5678 u102 102),Z1533,Z1533⟩,⟨Z2662,Z6808,Z2662,Z2662⟩,Z3682⟩,⟨⟨Z758,(R Z5247 u102 102),Z758,Z758⟩,⟨(R u117 Z1913 117),Z5812,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2784 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3882⟩,⟨⟨Z1078,(R Z5359 u102 102),Z1078,Z1078⟩,⟨(R u106 Z2166 106),Z6062,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2947 57),(R Z7599 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4342 u91 91)⟩⟩,⟨⟨⟨Z225,Z4692,Z225,Z225⟩,⟨Z1347,(R Z5529 u102 102),Z1347,Z1347⟩,⟨(R u79 Z2445 79),(R (R Z6626 u64 64) u128 128),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3339⟩,⟨⟨(R u68 Z580 68),Z5158,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5694 u102 102),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2703,Z6876,Z2703,Z2703⟩,Z3738⟩,⟨⟨Z913,Z5279,Z913,Z913⟩,⟨Z1998,(R Z5830 u109 109),Z1998,Z1998⟩,⟨(R u117 Z2835 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z4178⟩,⟨⟨Z1126,(R Z5393 u109 109),Z1126,Z1126⟩,⟨Z2212,Z6202,Z2212,Z2212⟩,⟨Z2999,(R (R Z7677 u64 64) u128 128),Z2999,Z2999⟩,Z4400⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4413,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1135,Z5401,Z1135,Z1135⟩,⟨Z2224,(R (R Z6232 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u57 Z3010 57),(R Z7702 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4706,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1364,Z5535,Z1364,Z1364⟩,⟨(R u46 Z2455 46),(R (R Z6652 u64 64) u128 128),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3357⟩,⟨⟨(R u68 Z589 68),(R Z5166 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5702 u102 102),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2713,Z6953,Z2713,Z2713⟩,Z3775⟩,⟨⟨Z935,(R Z5285 u109 109),Z935,Z935⟩,⟨Z2016,(R Z5835 u109 109),Z2016,Z2016⟩,⟨(R u117 Z2846 117),(R (R Z7443 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4193 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4510 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1212,(R (R Z5443 u91 91) u102 102),Z1212,Z1212⟩,⟨(R Z2268 u42 42),Z6342,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3074 u64 64),Z7803,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z5065 u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1444 u91 91),(R Z5562 u109 109),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6732,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3534⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z5191,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1803,(R Z5731 u109 109),Z1803,Z1803⟩,⟨(R u117 Z2739 117),(R Z7073 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3823⟩,⟨⟨(R u4 Z989 4),Z5305,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2052,Z5860,Z2052,Z2052⟩,⟨(R u57 Z2914 57),Z7499,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4245⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4616,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1268 121),(R (R Z5481 u91 91) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2321,Z6422,Z2321,Z2321⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z421 65),(R Z5095 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1507,(R Z5656 u102 102),Z1507,Z1507⟩,⟨Z2610,(R Z6784 u95 95),Z2610,Z2610⟩,Z3591⟩,⟨⟨(R u79 Z738 79),(R Z5220 u91 91),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u68 Z1854 68),(R Z5792 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3861⟩,⟨⟨(R u53 Z1038 53),(R Z5332 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2095 57),(R Z5993 u95 95),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),(R (R Z7556 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4302⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4665,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1325,(R Z5505 u91 91),Z1325,Z1325⟩,⟨Z2407,Z6542,Z2407,Z2407⟩,Z3237⟩,⟨⟨Z546,(R Z5131 u102 102),Z546,Z546⟩,⟨Z1544,(R (R Z5683 u102 102) u109 109),Z1544,Z1544⟩,⟨Z2671,Z6827,Z2671,Z2671⟩,Z3696⟩,⟨⟨(R u79 Z793 79),(R Z5255 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u46 Z1935 46),(R Z5817 u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2808 53),Z7297,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4122⟩,⟨⟨Z1098,(R Z5365 u109 109),Z1098,Z1098⟩,⟨(R (R u106 Z2185 106) u110 110),Z6110,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z2955 57),(R (R Z7622 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4354 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4418,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1151,Z5410,Z1151,Z1151⟩,⟨Z2232,Z6250,Z2232,Z2232⟩,⟨(R u57 Z3014 57),(R (R Z7722 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z316 79),Z4721,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1398,Z5540,Z1398,Z1398⟩,⟨(R u46 Z2465 46),(R (R Z6670 u64 64) u128 128),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3422⟩,⟨⟨(R u14 Z609 14),(R Z5170 u109 109),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1698 65),(R Z5707 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2717,Z6980,Z2717,Z2717⟩,Z3783⟩,⟨⟨(R Z964 u91 91),(R Z5289 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2026,Z5839,Z2026,Z2026⟩,⟨Z2871,Z7474,Z2871,Z2871⟩,Z4198⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4524 u109 109),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1218,(R (R Z5449 u91 91) u102 102),Z1218,Z1218⟩,⟨(R u106 Z2272 106),Z6351,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3087,(R (R Z7817 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u68 Z367 68),Z5072,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1472,Z5568,Z1472,Z1472⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6739 u95 95),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3543⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R Z5196 u102 102),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1815,Z5737,Z1815,Z1815⟩,⟨(R u117 Z2743 117),Z7082,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3829⟩,⟨⟨(R u68 Z1004 68),Z5310,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2064,Z5865,Z2064,Z2064⟩,⟨(R u57 Z2920 57),(R (R Z7511 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4251⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4626 u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1282 u91 91),(R (R Z5485 u91 91) u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u46 Z2356 46),(R (R Z6489 u64 64) u128 128),(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z428 65),Z5104,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u14 Z1517 14),(R Z5660 u102 102),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2634,Z6793,Z2634,Z2634⟩,Z3596⟩,⟨⟨(R u79 Z746 79),(R Z5227 u109 109),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u68 Z1862 68),Z5796,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2760 53),Z7174,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3874⟩,⟨⟨(R u117 Z1058 117),Z5337,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2102 57),Z6010,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2940 121),(R Z7579 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4312⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4670,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1335,(R Z5521 u102 102),Z1335,Z1335⟩,⟨Z2415,(R (R Z6566 u64 64) u128 128),Z2415,Z2415⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R u4 Z555 4),(R Z5140 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1568,(R Z5687 u102 102),Z1568,Z1568⟩,⟨Z2683,(R Z6839 u95 95),Z2683,Z2683⟩,Z3722⟩,⟨⟨(R u65 Z851 65),(R Z5260 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1947,(R Z5821 u109 109),Z1947,Z1947⟩,⟨(R u53 Z2818 53),(R (R Z7319 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4142 u102 102)⟩,⟨⟨Z1114,(R Z5382 u109 109),Z1114,Z1114⟩,⟨Z2189,Z6150,Z2189,Z2189⟩,⟨(R u121 Z2976 121),(R (R Z7642 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R Z4366 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4486 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1177 u95 95),(R (R Z5419 u91 91) u102 102),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2238,Z6274,Z2238,Z2238⟩,⟨(R u121 Z3028 121),(R (R Z7747 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z330,Z4729,Z330,Z330⟩,⟨Z1418,Z5553,Z1418,Z1418⟩,⟨Z2485,(R (R Z6686 u64 64) u128 128),Z2485,Z2485⟩,Z3471⟩,⟨⟨(R u14 Z653 14),Z5176,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1734 u42 42),Z5722,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2726 53),(R Z7007 u95 95),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3789⟩,⟨⟨(R Z969 u91 91),Z5293,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2030,Z5845,Z2030,Z2030⟩,⟨(R Z2883 u64 64),(R (R Z7482 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4220⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4532,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z1223 96),(R (R Z5456 u91 91) u109 109),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2281 106),Z6377,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3100 u128 128),(R (R Z7841 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z377 68),Z5081,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1495 u95 95),Z5575,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2560,(R (R Z6747 u64 64) u128 128),Z2560,Z2560⟩,Z3568⟩,⟨⟨(R u14 Z669 14),Z5206,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u4 Z1833 4),Z5748,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),(R Z7098 u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3835⟩,⟨⟨(R u68 Z1012 68),(R (R Z5315 u91 91) u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2076,Z5871,Z2076,Z2076⟩,⟨(R u57 Z2928 57),(R (R Z7521 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4266 u102 102)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4642 u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1300,(R Z5492 u91 91),Z1300,Z1300⟩,⟨(R u46 (R u14 Z2363 14) 46),Z6502,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z440,Z5109,Z440,Z440⟩,⟨(R u96 Z1527 96),(R Z5673 u102 102),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2649,Z6800,Z2649,Z2649⟩,Z3632⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z5232,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u53 Z1879 53),Z5806,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2780 117),Z7221,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3879⟩,⟨⟨(R u117 Z1067 117),(R (R Z5355 u102 102) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2123 121),(R (R Z6028 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),(R Z7588 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4336 u91 91)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4686,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1339,(R Z5526 u102 102),Z1339,Z1339⟩,⟨Z2435,(R Z6589 u95 95),Z2435,Z2435⟩,Z3331⟩,⟨⟨(R u4 Z564 4),Z5146,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1644 96),(R Z5691 u102 102),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2697,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2697,Z2697⟩,Z3730⟩,⟨⟨Z887,Z5267,Z887,Z887⟩,⟨Z1988,(R Z5827 u109 109),Z1988,Z1988⟩,⟨(R u53 Z2822 53),(R Z7362 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4170⟩,⟨⟨Z1123,Z5389,Z1123,Z1123⟩,⟨Z2198,Z6170,Z2198,Z2198⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7657 u95 95),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,(R Z4390 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4502 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1181 u95 95),(R Z5427 u91 91),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2242,Z6322,Z2242,Z2242⟩,⟨(R Z3050 u91 91),(R Z7784 u95 95),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u4 Z341 4),Z5059,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1432 96),Z5558,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2502 u110 110),(R (R Z6706 u64 64) u128 128),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3505⟩,⟨⟨(R u14 Z657 14),Z5186,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1782,(R Z5726 u109 109),Z1782,Z1782⟩,⟨(R u53 Z2735 53),Z7058,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3803⟩,⟨⟨(R u4 Z978 4),Z5299,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2038,Z5852,Z2038,Z2038⟩,⟨Z2908,Z7491,Z2908,Z2908⟩,Z4232⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4552,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1235,(R Z5476 u91 91),Z1235,Z1235⟩,⟨Z2287,(R (R Z6400 u64 64) u128 128),Z2287,Z2287⟩,(R Z3104 u128 128)⟩,⟨⟨(R u1 Z389 1),Z5087,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1499 u95 95),Z5584,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2585,Z6773,Z2585,Z2585⟩,Z3579⟩,⟨⟨(R u79 Z732 79),(R Z5215 u91 91),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u4 Z1838 4),Z5752,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2752 117),Z7135,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3854⟩,⟨⟨Z1018,(R Z5325 u91 91),Z1018,Z1018⟩,⟨(R Z2080 u102 102),Z5970,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2932 121),(R Z7536 u95 95),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4292⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4650,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1311,(R Z5498 u91 91),Z1311,Z1311⟩,⟨Z2402,(R (R Z6529 u64 64) u128 128),Z2402,Z2402⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z514 u15 15),Z5114,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1535,(R Z5679 u102 102),Z1535,Z1535⟩,⟨Z2665,(R Z6809 u95 95),Z2665,Z2665⟩,Z3683⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5250 u102 102) u109 109),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R Z1919 u102 102) u109 109),Z5813,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u117 Z2786 117),(R Z7259 u95 95),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3883⟩,⟨⟨Z1087,(R Z5360 u102 102),Z1087,Z1087⟩,⟨(R u106 Z2177 106),Z6078,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2948 57),(R Z7602 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u14 Z248 14),Z4694,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1349,(R Z5530 u102 102),Z1349,Z1349⟩,⟨(R u79 Z2446 79),(R (R Z6628 u64 64) u128 128),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3341⟩,⟨⟨(R u68 Z581 68),Z5161,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5696 u102 102),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2704,(R (R Z6882 u64 64) u128 128),Z2704,Z2704⟩,Z3739⟩,⟨⟨Z914,Z5281,Z914,Z914⟩,⟨Z2001,(R Z5831 u109 109),Z2001,Z2001⟩,⟨(R u117 Z2836 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z4182⟩,⟨⟨Z1127,(R Z5394 u109 109),Z1127,Z1127⟩,⟨Z2215,Z6206,Z2215,Z2215⟩,⟨(R u57 Z3000 57),(R (R Z7686 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4402⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4414,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1137,Z5402,Z1137,Z1137⟩,⟨Z2225,Z6234,Z2225,Z2225⟩,⟨(R u57 Z3011 57),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z281,Z4708,Z281,Z281⟩,⟨Z1365,Z5536,Z1365,Z1365⟩,⟨(R u46 Z2456 46),Z6654,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3359⟩,⟨⟨(R u68 Z590 68),(R Z5167 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1668 1),(R Z5704 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2714,Z6957,Z2714,Z2714⟩,Z3776⟩,⟨⟨Z938,(R Z5286 u109 109),Z938,Z938⟩,⟨Z2022,(R Z5836 u109 109),Z2022,Z2022⟩,⟨(R u117 Z2847 117),(R Z7444 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4518,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 Z1213 96),(R (R (R Z5446 u91 91) u102 102) u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2269 106),(R (R Z6346 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3075 u64 64),Z7806,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z5066,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1469,(R Z5563 u109 109),Z1469,Z1469⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6733,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3538⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z5192,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨Z1808,Z5732,Z1808,Z1808⟩,⟨(R u117 Z2740 117),Z7079,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3826⟩,⟨⟨(R u4 Z990 4),Z5306,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2055,Z5861,Z2055,Z2055⟩,⟨(R u57 Z2916 57),(R (R Z7500 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4246⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4618,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1270 121),(R (R Z5482 u91 91) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2350 46),Z6430,(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z422 65),(R Z5100 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u14 Z1508 14),(R Z5657 u102 102),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2611,Z6790,Z2611,Z2611⟩,Z3593⟩,⟨⟨(R u79 Z740 79),(R Z5221 u91 91),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u68 Z1857 68),(R Z5793 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2757 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3862⟩,⟨⟨(R u53 Z1041 53),Z5333,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 Z2097 57),(R Z5994 u95 95),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2937 121),(R Z7569 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4306⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4666,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1326,(R Z5506 u91 91),Z1326,Z1326⟩,⟨Z2409,Z6546,Z2409,Z2409⟩,(R Z3258 u128 128)⟩,⟨⟨(R u4 Z548 4),(R Z5132 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1551 u78 78),(R (R Z5684 u102 102) u109 109),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2673,(R (R Z6828 u64 64) u128 128),Z2673,Z2673⟩,Z3716⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5256 u102 102),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1937,(R Z5818 u109 109),Z1937,Z1937⟩,⟨(R u53 Z2809 53),Z7305,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4126⟩,⟨⟨Z1100,Z5366,Z1100,Z1100⟩,⟨(R u106 Z2186 106),Z6114,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2973 121),(R (R Z7632 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4358 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4420,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1153,Z5411,Z1153,Z1153⟩,⟨Z2233,Z6254,Z2233,Z2233⟩,⟨(R u57 Z3015 57),(R (R Z7731 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z321 79),Z4722,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1403,Z5541,Z1403,Z1403⟩,⟨(R u46 Z2467 46),(R (R Z6672 u64 64) u128 128),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3425⟩,⟨⟨(R u79 Z637 79),(R Z5171 u109 109),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1700 65),(R Z5717 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2718,Z6990,Z2718,Z2718⟩,Z3784⟩,⟨⟨Z966,(R Z5290 u109 109),Z966,Z966⟩,⟨Z2027,Z5841,Z2027,Z2027⟩,⟨Z2878,Z7476,Z2878,Z2878⟩,Z4199⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4526,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z1219 96),(R (R Z5450 u91 91) u102 102),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2274,Z6358,Z2274,Z2274⟩,⟨Z3092,(R (R Z7822 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z371 68),Z5074,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1473,Z5570,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6742,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3563⟩,⟨⟨(R u14 Z666 14),Z5199,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1818,Z5741,Z1818,Z1818⟩,⟨(R u117 Z2744 117),(R Z7086 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3830⟩,⟨⟨(R u68 Z1006 68),Z5311,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2065,Z5866,Z2065,Z2065⟩,⟨(R u57 Z2921 57),Z7512,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4252⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4634 u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1288,(R (R Z5486 u91 91) u109 109),Z1288,Z1288⟩,⟨(R u46 (R u14 Z2357 14) 46),(R (R Z6490 u64 64) u128 128),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z430 65),Z5106,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1518,(R Z5661 u102 102),Z1518,Z1518⟩,⟨Z2635,Z6795,Z2635,Z2635⟩,Z3611⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z5228,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u68 Z1863 68),Z5798,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2761 53),(R Z7179 u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3875⟩,⟨⟨(R u117 Z1062 117),Z5338,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6018,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2941 121),Z7580,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4674,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1336,(R Z5523 u102 102),Z1336,Z1336⟩,⟨Z2418,(R (R Z6568 u64 64) u128 128),Z2418,Z2418⟩,(R Z3263 u95 95)⟩,⟨⟨(R u4 Z557 4),Z5141,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1571,(R Z5688 u102 102),Z1571,Z1571⟩,⟨Z2684,(R (R Z6847 u64 64) u128 128),Z2684,Z2684⟩,Z3725⟩,⟨⟨Z859,Z5261,Z859,Z859⟩,⟨Z1977,(R Z5822 u109 109),Z1977,Z1977⟩,⟨(R u53 Z2819 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4158 u109 109)⟩,⟨⟨Z1116,Z5383,Z1116,Z1116⟩,⟨Z2191,Z6162,Z2191,Z2191⟩,⟨(R u121 Z2977 121),Z7650,(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4368 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4490 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1178,(R (R Z5423 u91 91) u109 109),Z1178,Z1178⟩,⟨Z2239,Z6286,Z2239,Z2239⟩,⟨(R u121 Z3036 121),(R (R Z7758 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4730,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1419 u32 32),Z5555,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2487,(R (R Z6688 u64 64) u128 128),Z2487,Z2487⟩,Z3495⟩,⟨⟨(R u14 Z654 14),Z5177,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u106 Z1746 106),Z5723,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2728 53),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3791⟩,⟨⟨Z970,Z5294,Z970,Z970⟩,⟨Z2032,Z5846,Z2032,Z2032⟩,⟨Z2904,(R (R Z7487 u64 64) u128 128),Z2904,Z2904⟩,(R Z4222 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4546,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 Z1226 96),(R Z5457 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2282 106),Z6378,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3101 u128 128),(R (R Z7842 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z378 68),Z5082,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1496 u95 95),Z5576,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2576,Z6764,Z2576,Z2576⟩,Z3570⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z5207,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u4 Z1834 4),Z5749,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3837⟩,⟨⟨(R u68 Z1013 68),(R Z5318 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2077 u102 102),Z5872,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z2929 57),(R Z7522 u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4282 u109 109)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4643 u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1302,(R Z5493 u91 91),Z1302,Z1302⟩,⟨(R u46 (R u14 Z2364 14) 46),Z6510,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u106 Z482 106),Z5111,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 Z1528 96),(R Z5676 u102 102),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2660,(R (R Z6805 u64 64) u128 128),Z2660,Z2660⟩,Z3641⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z5233,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u53 Z1885 53),Z5807,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2781 117),Z7225,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3880⟩,⟨⟨(R u117 Z1069 117),(R Z5356 u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2125 121),Z6038,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2945 121),(R (R Z7596 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4338 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4688,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1340,(R Z5527 u102 102),Z1340,Z1340⟩,⟨(R u79 Z2436 79),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3335⟩,⟨⟨(R u4 Z566 4),Z5147,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1646 96),(R Z5692 u102 102),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2700,Z6871,Z2700,Z2700⟩,Z3735⟩,⟨⟨Z908,(R Z5277 u109 109),Z908,Z908⟩,⟨Z1990,(R Z5828 u109 109),Z1990,Z1990⟩,⟨(R u117 Z2833 117),(R Z7364 u95 95),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4172⟩,⟨⟨Z1124,(R Z5390 u109 109),Z1124,Z1124⟩,⟨Z2200,Z6174,Z2200,Z2200⟩,⟨(R u121 Z2981 121),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4505 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,(R Z5428 u91 91),Z1182,Z1182⟩,⟨Z2248,Z6326,Z2248,Z2248⟩,⟨Z3052,(R (R (R Z7786 u64 64) u95 95) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z345 4),(R Z5061 u102 102),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1433 96),(R Z5559 u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6708 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3527⟩,⟨⟨(R u14 Z658 14),Z5188,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1794,(R Z5728 u109 109),Z1794,Z1794⟩,⟨(R u53 Z2736 53),Z7065,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3806⟩,⟨⟨(R u4 Z980 4),Z5301,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2040,Z5855,Z2040,Z2040⟩,⟨(R Z2909 u128 128),(R Z7492 u95 95),(R Z2909 u128 128),(R Z2909 u128 128)⟩,Z4234⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4590 u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1239 57),(R Z5477 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2293,Z6410,Z2293,Z2293⟩,Z3105⟩,⟨⟨(R u1 Z392 1),(R Z5088 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1500,Z5585,Z1500,Z1500⟩,⟨Z2607,Z6776,Z2607,Z2607⟩,Z3585⟩,⟨⟨(R u79 Z733 79),(R Z5216 u91 91),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u68 Z1848 68),(R Z5789 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,(R (R Z7136 u64 64) u128 128),Z2753,Z2753⟩,Z3858⟩,⟨⟨Z1023,(R Z5326 u91 91),Z1023,Z1023⟩,⟨Z2081,Z5974,Z2081,Z2081⟩,⟨(R u121 Z2933 121),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4294⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4652,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1313,(R Z5501 u91 91),Z1313,Z1313⟩,⟨Z2403,(R (R Z6530 u64 64) u128 128),Z2403,Z2403⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z515 u15 15),(R Z5127 u102 102),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1537 96),(R (R Z5680 u102 102) u109 109),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2666,Z6816,Z2666,Z2666⟩,Z3684⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5251 u102 102),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u46 Z1929 46),Z5814,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2788 117),(R Z7262 u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3884⟩,⟨⟨Z1088,(R Z5361 u102 102),Z1088,Z1088⟩,⟨(R u106 Z2178 106),Z6090,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2950 57),(R Z7603 u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R Z275 u78 78),Z4698,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1353,(R Z5531 u102 102),Z1353,Z1353⟩,⟨(R u79 Z2447 79),Z6630,(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3351⟩,⟨⟨(R u68 Z583 68),Z5163,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5697 u102 102),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2705,(R (R Z6883 u64 64) u128 128),Z2705,Z2705⟩,Z3741⟩,⟨⟨Z915,Z5282,Z915,Z915⟩,⟨Z2003,(R Z5832 u109 109),Z2003,Z2003⟩,⟨(R u117 Z2843 117),Z7398,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4186⟩,⟨⟨Z1128,(R Z5395 u109 109),Z1128,Z1128⟩,⟨Z2216,Z6210,Z2216,Z2216⟩,⟨(R u57 Z3001 57),(R (R Z7687 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩,Z4404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4415,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1143,Z5406,Z1143,Z1143⟩,⟨Z2226,Z6238,Z2226,Z2226⟩,⟨(R u57 Z3012 57),(R (R Z7711 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4714,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1367,Z5538,Z1367,Z1367⟩,⟨(R u46 Z2458 46),Z6662,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3385⟩,⟨⟨(R u68 Z592 68),(R Z5168 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1689 65),(R Z5705 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2715,Z6969,Z2715,Z2715⟩,Z3778⟩,⟨⟨Z940,(R Z5287 u109 109),Z940,Z940⟩,⟨Z2024,(R Z5837 u109 109),Z2024,Z2024⟩,⟨(R u117 Z2848 117),(R (R Z7452 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4520,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 Z1216 96),(R (R Z5447 u91 91) u102 102),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2270 106),(R (R Z6348 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3076,(R (R Z7807 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u68 Z365 68),Z5069,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1470,(R Z5564 u109 109),Z1470,Z1470⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6736,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3539⟩,⟨⟨(R u14 Z663 14),(R Z5193 u91 91),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1813,Z5734,Z1813,Z1813⟩,⟨(R u117 Z2741 117),Z7080,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3827⟩,⟨⟨(R u68 Z999 68),Z5308,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2056,Z5862,Z2056,Z2056⟩,⟨(R u57 Z2917 57),Z7501,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4248⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4620,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1279 121),(R (R Z5483 u91 91) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2351 46),(R (R Z6446 u64 64) u128 128),(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z424 65),(R Z5101 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1509,(R Z5658 u102 102),Z1509,Z1509⟩,⟨Z2613,Z6791,Z2613,Z2613⟩,Z3594⟩,⟨⟨(R u79 Z742 79),(R Z5223 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u68 Z1859 68),(R Z5794 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),(R (R Z7171 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3866⟩,⟨⟨(R u53 Z1043 53),Z5334,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u57 Z2099 57),Z6002,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2938 121),Z7576,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4308⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4667,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1328,(R Z5507 u91 91),Z1328,Z1328⟩,⟨Z2412,Z6550,Z2412,Z2412⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u4 Z551 4),(R Z5136 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1564,(R (R Z5685 u102 102) u109 109),Z1564,Z1564⟩,⟨Z2677,Z6831,Z2677,Z2677⟩,Z3719⟩,⟨⟨(R u1 Z814 1),(R Z5257 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u46 Z1939 46),(R Z5819 u109 109),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2810 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4130 u91 91)⟩,⟨⟨Z1101,Z5369,Z1101,Z1101⟩,⟨(R (R u106 Z2187 106) u110 110),Z6126,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2974 121),Z7633,(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4478 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1155,Z5414,Z1155,Z1155⟩,⟨Z2236,Z6266,Z2236,Z2236⟩,⟨(R u121 Z3026 121),(R (R Z7732 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u79 Z322 79),Z4726,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1404,(R Z5551 u109 109),Z1404,Z1404⟩,⟨(R u46 Z2469 46),Z6678,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3427⟩,⟨⟨(R u79 Z639 79),Z5173,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1706,Z5718,Z1706,Z1706⟩,⟨(R u53 Z2721 53),Z6999,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3786⟩,⟨⟨(R Z967 u91 91),(R Z5291 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2028,Z5842,Z2028,Z2028⟩,⟨(R Z2880 u64 64),(R (R Z7478 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4206 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4528,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1221,(R (R Z5452 u91 91) u102 102),Z1221,Z1221⟩,⟨Z2278,Z6362,Z2278,Z2278⟩,⟨Z3098,Z7835,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z372 68),(R Z5076 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1479,Z5571,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6745,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3564⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R Z5200 u109 109),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u4 Z1825 4),Z5745,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),Z7093,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3832⟩,⟨⟨(R u68 Z1008 68),Z5312,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2066,Z5867,Z2066,Z2066⟩,⟨(R u57 Z2922 57),(R Z7513 u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4638 u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1290,(R (R Z5487 u91 91) u109 109),Z1290,Z1290⟩,⟨(R u46 (R u14 Z2358 14) 46),(R (R Z6492 u64 64) u128 128),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u65 Z431 65),(R Z5107 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u14 Z1519 14),(R Z5662 u102 102),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2639,Z6796,Z2639,Z2639⟩,Z3613⟩,⟨⟨(R u79 Z753 79),Z5229,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u68 Z1864 68),Z5800,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2762 53),Z7202,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3876⟩,⟨⟨(R u117 Z1064 117),Z5339,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6022,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2942 121),Z7582,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4322 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4678,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1337,(R (R Z5524 u102 102) u109 109),Z1337,Z1337⟩,⟨Z2433,(R Z6577 u95 95),Z2433,Z2433⟩,Z3317⟩,⟨⟨(R u4 Z560 4),Z5143,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5689 u102 102),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2693,(R Z6850 u95 95),Z2693,Z2693⟩,Z3727⟩,⟨⟨Z864,Z5263,Z864,Z864⟩,⟨Z1984,(R Z5824 u109 109),Z1984,Z1984⟩,⟨(R u53 Z2820 53),(R (R Z7352 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4162⟩,⟨⟨Z1118,Z5387,Z1118,Z1118⟩,⟨Z2193,(R (R Z6166 u64 64) u128 128),Z2193,Z2193⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7651 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,(R Z4374 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4494 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1179 u95 95),(R Z5424 u91 91),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2240,Z6306,Z2240,Z2240⟩,⟨(R u121 Z3037 121),(R (R Z7767 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4732,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1420 u32 32),Z5556,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2498,Z6702,Z2498,Z2498⟩,Z3501⟩,⟨⟨(R u14 Z655 14),Z5182,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1761 u102 102),Z5724,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2729 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3792⟩,⟨⟨(R u4 Z973 4),Z5296,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2033,Z5848,Z2033,Z2033⟩,⟨(R Z2906 u128 128),(R (R Z7488 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z4226⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4548,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z1228 96),(R Z5462 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2284 106),Z6379,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3102,(R (R Z7847 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z379 68),Z5084,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1497 u95 95),Z5582,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2581,Z6769,Z2581,Z2581⟩,Z3575⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z5213 u91 91),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R u4 Z1836 4),Z5750,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2750 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3839⟩,⟨⟨(R u68 Z1015 68),(R (R Z5319 u91 91) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2078 u102 102),Z5962,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2930 121),(R (R Z7530 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4286⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4644 u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1305,(R Z5495 u91 91),Z1305,Z1305⟩,⟨(R u46 (R u14 Z2368 14) 46),Z6514,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z487 u78 78),Z5112,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1530 96),(R Z5677 u102 102),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2661,Z6806,Z2661,Z2661⟩,Z3675⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5234,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u117 Z1909 117),Z5809,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2783 117),Z7242,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3881⟩,⟨⟨Z1076,(R Z5358 u102 102),Z1076,Z1076⟩,⟨(R u106 Z2164 106),Z6050,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2946,(R Z7597 u95 95),Z2946,Z2946⟩,(R (R Z4340 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4690,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1346,(R Z5528 u102 102),Z1346,Z1346⟩,⟨(R u79 Z2437 79),(R (R (R Z6600 u64 64) u95 95) u128 128),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3337⟩,⟨⟨(R u68 Z574 68),(R Z5157 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1649 96),(R Z5693 u102 102),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2701,(R (R Z6873 u64 64) u128 128),Z2701,Z2701⟩,Z3737⟩,⟨⟨Z911,Z5278,Z911,Z911⟩,⟨Z1995,(R Z5829 u109 109),Z1995,Z1995⟩,⟨(R u117 Z2834 117),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z4174⟩,⟨⟨Z1125,(R Z5392 u109 109),Z1125,Z1125⟩,⟨Z2210,Z6182,Z2210,Z2210⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7666 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4506 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1186,(R Z5429 u91 91),Z1186,Z1186⟩,⟨Z2252,Z6330,Z2252,Z2252⟩,⟨Z3072,(R (R (R Z7795 u64 64) u95 95) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z346 4),Z5062,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1438 96),(R Z5560 u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6710 u64 64) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3530⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z5189,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1796,(R Z5729 u109 109),Z1796,Z1796⟩,⟨(R u117 Z2737 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3808⟩,⟨⟨(R u4 Z984 4),Z5302,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2044,Z5856,Z2044,Z2044⟩,⟨(R Z2910 u128 128),Z7494,(R Z2910 u128 128),(R Z2910 u128 128)⟩,Z4238⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4608,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1242 57),(R Z5478 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2299 46),(R Z6414 u95 95),(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z5090 u91 91) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1505,Z5586,Z1505,Z1505⟩,⟨Z2608,(R (R Z6778 u64 64) u128 128),Z2608,Z2608⟩,Z3586⟩,⟨⟨(R u79 Z735 79),(R Z5218 u91 91),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u68 Z1851 68),(R Z5790 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2754 53),(R Z7139 u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3859⟩,⟨⟨(R u53 Z1027 53),(R Z5328 u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2082 u102 102),Z5986,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z2934 121),(R (R Z7545 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4296⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4654,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1317,(R Z5502 u91 91),Z1317,Z1317⟩,⟨Z2404,(R (R Z6532 u64 64) u128 128),Z2404,Z2404⟩,(R Z3234 u64 64)⟩,⟨⟨(R u79 Z532 79),(R Z5129 u102 102),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 Z1539 96),(R (R Z5681 u102 102) u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2667,Z6818,Z2667,Z2667⟩,Z3686⟩,⟨⟨(R u79 Z791 79),(R Z5253 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1931,Z5815,Z1931,Z1931⟩,⟨Z2806,Z7280,Z2806,Z2806⟩,Z3885⟩,⟨⟨Z1090,(R Z5362 u102 102),Z1090,Z1090⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z6098 u64 64) u128 128),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2951 57),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R (R Z276 u78 78) u102 102),Z4702,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1358,Z5533,Z1358,Z1358⟩,⟨(R Z2448 u109 109),Z6642,(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3353⟩,⟨⟨(R u68 Z586 68),Z5164,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5698 u102 102),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2709,Z6899,Z2709,Z2709⟩,Z3756⟩,⟨⟨Z916,Z5283,Z916,Z916⟩,⟨Z2008,(R Z5833 u109 109),Z2008,Z2008⟩,⟨(R u117 Z2844 117),(R (R Z7410 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4188⟩,⟨⟨Z1129,(R Z5396 u109 109),Z1129,Z1129⟩,⟨Z2221,Z6214,Z2221,Z2221⟩,⟨(R u57 Z3002 57),(R (R Z7696 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4406⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23254 ok23254)
