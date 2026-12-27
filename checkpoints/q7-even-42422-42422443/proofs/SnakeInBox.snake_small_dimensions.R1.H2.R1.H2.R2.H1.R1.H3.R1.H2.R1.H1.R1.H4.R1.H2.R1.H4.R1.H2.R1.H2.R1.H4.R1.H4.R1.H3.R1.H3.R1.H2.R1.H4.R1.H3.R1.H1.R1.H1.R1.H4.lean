import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s37089 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 1153003977374351372) (lf 90117)) (node (lf 56628540203047) (lf 126450683084805) (lf 1153030368069730352) (lf 56628540203047)) (node (lf 14027415751) (lf 963865983540887598) (lf 14027415751) (lf 14027415751)) (node (lf 13577312605488510795824) (lf 1035953265466703962) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1253521) (lf 102265185689658) (lf 1153043559927758862) (lf 1253521)) (node (lf 1433647) (lf 1116988375703683118) (lf 1433647) (lf 1433647)) (node (lf 135804250415303) (lf 136351522422860) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800631) (lf 1022439170599796748) (lf 8523800631) (lf 8523800631))) (node (node (lf 7674638256168252850316) (lf 1035923580733145134) (lf 140751984590868) (lf 7674638256168252850316)) (node (lf 34638307581975) (lf 10604216416) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859747) (lf 6443188278) (lf 1859747) (lf 1859747)) (node (lf 141304291852528) (lf 1022431474957811738) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 88521357582479) (lf 1080966172666970117) (lf 999887084515196960) (lf 88521357582479)) (node (lf 13356277955) (lf 963864884700430380) (lf 13356277955) (lf 13356277955)) (node (lf 909421) (lf 1035930177198932026) (lf 909421) (lf 909421)) (node (lf 3408175) (lf 124807320944700) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335429) (lf 3359083) (lf 7674728317161321299980) (lf 1335429)) (node (lf 7046832169) (lf 125352647884805) (lf 972891874627551292) (lf 7046832169)) (node (lf 1071978771065127054) (lf 1116988373153300526) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8892402629997261095088) (lf 1117018059967332448) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11476770955) (lf 131951999639664) (lf 747685501624123412) (lf 11476770955)) (node (lf 97318524477583) (lf 10603823158) (lf 97318524477583) (lf 97318524477583)) (node (lf 66526963769431) (lf 139650057355354) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264484952) (lf 140754333843470) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1237015) (lf 12080685146) (lf 891795194289553430) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 783720896786710572) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9003074083391570215076) (lf 125352647884854) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293449) (lf 1022424878290599968) (lf 3293449) (lf 3293449))) (node (node (lf 7010483411371519295630) (lf 125353251864652) (lf 8560226086891635212320) (lf 7010483411371519295630)) (node (lf 12027664485213765386246) (lf 94566322274348) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1941675) (lf 131948912263244) (lf 1941675) (lf 1941675)) (node (lf 3506491) (lf 1130522266477199422) (lf 3506491) (lf 3506491)))) (node (node (node (lf 565253) (lf 3252619) (lf 140747017977870) (lf 565253)) (node (lf 3154468875) (lf 131950456045680) (lf 1153043563148984382) (lf 3154468875)) (node (lf 5839151171) (lf 9150666020136072118318) (lf 5839151171) (lf 5839151171)) (node (lf 2056437) (lf 9371981942711529554020) (lf 2056437) (lf 2056437))) (node (node (lf 1171471) (lf 963864887317676076) (lf 1044926379994693652) (lf 1171471)) (node (lf 62125695672337) (lf 1080966175754420282) (lf 62125695672337) (lf 62125695672337)) (node (lf 50033349713947) (lf 131953475944560) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302812360920) (lf 124808529051668) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5972893719) (lf 8926101558) (lf 1153009475872096282) (lf 5972893719)) (node (lf 34638576148527) (lf 1080962878159061036) (lf 34638576148527) (lf 34638576148527)) (node (lf 66527500755045) (lf 1035930175722324026) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227925) (lf 1022421580024102948) (lf 3227925) (lf 3227925))) (node (node (lf 1335331) (lf 117656670437462) (lf 1153049058962374692) (lf 1335331)) (node (lf 7047028807) (lf 1144008871808827436) (lf 7047028807) (lf 7047028807)) (node (lf 8389501029) (lf 1117024657037197388) (lf 8389501029) (lf 8389501029)) (node (lf 3227975) (lf 1022435876628267088) (lf 3227975) (lf 3227975)))) (node (node (node (lf 204817) (lf 3383707) (lf 8560009904213916385294) (lf 204817)) (node (lf 33538124849165) (lf 94568603975724) (lf 33538124849165) (lf 33538124849165)) (node (lf 134154915823812) (lf 102266661601338) (lf 134154915823812) (lf 134154915823812)) (node (lf 8389599349) (lf 1144050653250683000) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214731789) (lf 1144008872278605868) (lf 972881979022753812) (lf 2214731789)) (node (lf 132503030833297) (lf 1035945572643422294) (lf 132503030833297) (lf 132503030833297)) (node (lf 139652943757470) (lf 6040420406) (lf 139652943757470) (lf 139652943757470)) (node (lf 14093884496544902529086) (lf 1022425977131155478) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1270064576834265098) (lf 9060712502) (lf 7305658338692754096160) (lf 1270064576834265098)) (node (lf 1144019321196232862) (lf 837764095133827116) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 132506789404873) (lf 1116994970223067194) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277089) (lf 1044959919260631078) (lf 3277089) (lf 3277089))) (node (node (lf 99517413499043) (lf 125353251864666) (lf 1153040263003439142) (lf 99517413499043)) (node (lf 15638143177) (lf 1026916379263418414) (lf 15638143177) (lf 15638143177)) (node (lf 8523735087) (lf 8855464093750886432854) (lf 8523735087) (lf 8523735087)) (node (lf 3424599) (lf 140753059471464) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155655) (lf 3391845) (lf 8560009903114404757516) (lf 155655)) (node (lf 127005338427555) (lf 136348368306272) (lf 8191327243009885143088) (lf 127005338427555)) (node (lf 16040730823) (lf 95665833738286) (lf 16040730823) (lf 16040730823)) (node (lf 141303419363537) (lf 1080990361923141722) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1646745) (lf 117658348077063) (lf 792716001010696212) (lf 1646745)) (node (lf 26941189316623) (lf 102266662273082) (lf 26941189316623) (lf 26941189316623)) (node (lf 118211661586583) (lf 117659824554070) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114800375) (lf 1022399588314824718) (lf 17114800375) (lf 17114800375))) (node (node (lf 1812127763) (lf 95665833492485) (lf 5903651740395191353366) (lf 1812127763)) (node (lf 1482921) (lf 1117018062517633124) (lf 1482921) (lf 1482921)) (node (lf 107598678076773038304280644) (lf 136347495645238) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260675) (lf 1044959918455324698) (lf 3260675) (lf 3260675))) (node (node (lf 122606352326799) (lf 1116994971095728186) (lf 7969849211738563002400) (lf 122606352326799)) (node (lf 8338874188302428700867) (lf 9150548925446248644652) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909411) (lf 9372026955618059157562) (lf 909411) (lf 909411)) (node (lf 3211569) (lf 114355853721660) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335431) (lf 3539307) (lf 1153035863212032012) (lf 1335431)) (node (lf 15637749927) (lf 1144039658738401380) (lf 1044953867785797692) (lf 15637749927)) (node (lf 62128917192781) (lf 1116988373153349678) (lf 62128917192781) (lf 62128917192781)) (node (lf 974965) (lf 1117019159478976608) (lf 974965) (lf 974965))) (node (node (lf 13624270987) (lf 10604290172) (lf 882793492458504212) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 125354929586230) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12691792317210438467608) (lf 136351522422880) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136905775456473) (lf 137999446966292) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10256777044238889312262) (lf 126455917625349) (lf 140747555176470) (lf 10256777044238889312262)) (node (lf 94905178124557991190806554) (lf 783720899202629676) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 108203214782563847118798886) (lf 126452159529014) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244301) (lf 1022435873407041568) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843072142) (lf 126452897726540) (lf 8560289137286418513952) (lf 8191210140627843072142)) (node (lf 14430052551) (lf 9150611975841031946284) (lf 14430052551) (lf 14430052551)) (node (lf 1958059) (lf 125351037239372) (lf 1958059) (lf 1958059)) (node (lf 3244349) (lf 140752723623998) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1105927) (lf 3449251) (lf 7231799294908138962958) (lf 1105927)) (node (lf 12550774955) (lf 136348502556792) (lf 1153035867104346182) (lf 12550774955)) (node (lf 1761491) (lf 9372062977818008420398) (lf 1761491) (lf 1761491)) (node (lf 2056439) (lf 1117018060235931748) (lf 2056439) (lf 2056439))) (node (node (lf 96216999387275) (lf 94566926254124) (lf 882802288551657492) (lf 96216999387275)) (node (lf 11216124826914660876304) (lf 117658348077132) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12765696388194831515674) (lf 139650057355388) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007675) (lf 138003608223764) (lf 1007675) (lf 1007675))) (node (node (lf 10805780631) (lf 8926216246) (lf 7674638252865355120666) (lf 10805780631)) (node (lf 1432213954964701238) (lf 837764092583657516) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 66527500754985) (lf 1144016568389828666) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162391) (lf 1022439172210409508) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 1035945570965700694) (lf 855775192826740774) (lf 11476967587)) (node (lf 5973352521) (lf 963869287981432878) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 1144050653250650188) (lf 8389500973) (lf 8389500973)) (node (lf 3375437) (lf 1044959922079203408) (lf 3375437) (lf 3375437)))) (node (node (node (lf 598041) (lf 3506559) (lf 1153012773601722382) (lf 598041)) (node (lf 97318390292645) (lf 1116987276192055340) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 1026922981702271034) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040053) (lf 124803965157388) (lf 2040053) (lf 2040053))) (node (node (lf 5436088337) (lf 837765197128482862) (lf 936856480001851412) (lf 5436088337)) (node (lf 1466419) (lf 1144031963700510806) (lf 1466419) (lf 1466419)) (node (lf 53332287299617) (lf 131948912148534) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304358953183) (lf 1130525562327777302) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12550627475) (lf 102263641702458) (lf 792721499374354464) (lf 12550627475)) (node (lf 12819243169) (lf 837764097012875308) (lf 12819243169) (lf 12819243169)) (node (lf 132506789388489) (lf 1035930175722487866) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424547) (lf 96763667513392) (lf 3424547) (lf 3424547))) (node (node (lf 125905692598437) (lf 131950321729626) (lf 855780690384879664) (lf 125905692598437)) (node (lf 5167996939) (lf 95665833558062) (lf 5167996939) (lf 5167996939)) (node (lf 16175194287) (lf 1035945570361720918) (lf 16175194287) (lf 16175194287)) (node (lf 3277145) (lf 7674485122781442850828) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286731) (lf 3408231) (lf 7305649320498383061004) (lf 286731)) (node (lf 1035923583082487942) (lf 9060712544) (lf 936853181466918972) (lf 1035923583082487942)) (node (lf 16040730767) (lf 8855401021365870575662) (lf 16040730767) (lf 16040730767)) (node (lf 141303419347121) (lf 1117024657037197402) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1006739467) (lf 10604290144) (lf 972859988789870612) (lf 1006739467)) (node (lf 34637770711055) (lf 12080889952) (lf 34637770711055) (lf 34637770711055)) (node (lf 9076798002144061571270) (lf 117659824783446) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 1022413881966198798) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161207443) (lf 1144009971924451374) (lf 7969714098252183502870) (lf 14161207443)) (node (lf 16711590041) (lf 126454441410662) (lf 16711590041) (lf 16711590041)) (node (lf 130307766132901) (lf 126450683084854) (lf 130307766132901) (lf 130307766132901)) (node (lf 3449251) (lf 1022407286104293408) (lf 3449251) (lf 3449251))) (node (node (lf 122606218076311) (lf 102262903357447) (lf 7674728328156437577760) (lf 122606218076311)) (node (lf 97926681079912863791333380) (lf 1035922479141044268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811083) (lf 117653784674380) (lf 811083) (lf 811083)) (node (lf 3408183) (lf 138003205521468) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3441009) (lf 1153049057351761932) (lf 1597579)) (node (lf 1450153) (lf 1117019160485757030) (lf 1153029269497610302) (lf 1450153)) (node (lf 62128917192721) (lf 8855464071760653877294) (lf 62128917192721) (lf 62128917192721)) (node (lf 974947) (lf 131949717749856) (lf 974947) (lf 974947))) (node (node (lf 1155085) (lf 139648581034110) (lf 999887084514967572) (lf 1155085)) (node (lf 8781505959783715618958) (lf 10604216374) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711885015) (lf 1080989266974998628) (lf 16711885015) (lf 16711885015)) (node (lf 17249018101) (lf 6644269076) (lf 17249018101) (lf 17249018101))) (node (node (lf 711652314142883974) (lf 131953476034672) (lf 1153035863883120662) (lf 711652314142883974)) (node (lf 1126004372998013082) (lf 9371729710346070769708) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 135805189808295) (lf 1144046255204073526) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162383) (lf 1044959918857977888) (lf 3162383) (lf 3162383))) (node (node (lf 1297089471455625232) (lf 136348502523980) (lf 1153012775078117412) (lf 1297089471455625232)) (node (lf 15503777987) (lf 9150620983040286703660) (lf 15503777987) (lf 15503777987)) (node (lf 2056363) (lf 139646433230924) (lf 2056363) (lf 2056363)) (node (lf 3547567) (lf 1044959921273897028) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3375485) (lf 6493947546356924235790) (lf 581639)) (node (lf 11745452171) (lf 139647037456508) (lf 1153040265822011472) (lf 11745452171)) (node (lf 14430134419) (lf 12080332854) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 1080990362728530022) (lf 2056419) (lf 2056419))) (node (node (lf 10671480971) (lf 1035922481221517356) (lf 999895880608120852) (lf 10671480971)) (node (lf 132503030849705) (lf 126454441230412) (lf 132503030849705) (lf 132503030849705)) (node (lf 69825498701915) (lf 102261024309302) (lf 69825498701915) (lf 69825498701915)) (node (lf 14020088513050675347516) (lf 1022401787874983958) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563942553) (lf 125353251864630) (lf 1153040262198132762) (lf 14563942553)) (node (lf 17114325179) (lf 94564442882092) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642313) (lf 8855401027962940342330) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326231) (lf 1022413883576811558) (lf 3326231) (lf 3326231))) (node (node (lf 12013887651) (lf 1117010364392734806) (lf 7969849215037097885734) (lf 12013887651)) (node (lf 14027399367) (lf 1080962878293278766) (lf 14027399367) (lf 14027399367)) (node (lf 15906676909) (lf 1117010363385856086) (lf 15906676909) (lf 15906676909)) (node (lf 3211601) (lf 1022439175700070488) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1187975) (lf 94568604295212) (lf 7969786151448175050766) (lf 1187975)) (node (lf 130304007577741) (lf 95668115259438) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511432038939215151126) (lf 102266661994554) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007221) (lf 1022408384273760268) (lf 2007221) (lf 2007221))) (node (node (lf 11879456911) (lf 963865983540641797) (lf 936857579513495572) (lf 11879456911)) (node (lf 12148170915) (lf 131951999451226) (lf 12148170915) (lf 12148170915)) (node (lf 1859683) (lf 117653784674358) (lf 1859683) (lf 1859683)) (node (lf 9445881521099734106302) (lf 1022405086678351898) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 837756402512576650) (lf 102263641817146) (lf 7674638256163890004000) (lf 837756402512576650)) (node (lf 2105505) (lf 94564443062316) (lf 2105505) (lf 2105505)) (node (lf 136905372803273) (lf 1144016568389992506) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309861) (lf 1022425978875985968) (lf 3309861) (lf 3309861))) (node (node (lf 8412490009117514285188) (lf 8322236421) (lf 972874282441343024) (lf 8412490009117514285188)) (node (lf 44535388921869) (lf 837765194242801710) (lf 44535388921869) (lf 44535388921869)) (node (lf 2089199) (lf 1117010363654537302) (lf 2089199) (lf 2089199)) (node (lf 3440987) (lf 792710503452540940) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548899) (lf 3178857) (lf 7674638245168773726220) (lf 548899)) (node (lf 3288670247) (lf 1035953267681312868) (lf 140750642249788) (lf 3288670247)) (node (lf 1071978771065159878) (lf 95663954804782) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132506789224625) (lf 1144050653250650202) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2885902347) (lf 126454441230341) (lf 792718200033984532) (lf 2885902347)) (node (lf 91277957943849737030778894) (lf 136351522734200) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061472918) (lf 126455917625434) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466164312) (lf 1022431474152505358) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1243006692703223812) (lf 12080685132) (lf 1153012774138593302) (lf 1243006692703223812)) (node (lf 1531963) (lf 1144046257351671920) (lf 1531963) (lf 1531963)) (node (lf 130307497435301) (lf 139646433230902) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178761) (lf 124805307662368) (lf 3178761) (lf 3178761))) (node (node (lf 105014031999119) (lf 117656670355532) (lf 7969885240535582031904) (lf 105014031999119)) (node (lf 15369543875) (lf 1144008871808548908) (lf 15369543875) (lf 15369543875)) (node (lf 1958125) (lf 1144031961552699468) (lf 1958125) (lf 1958125)) (node (lf 3359035) (lf 17180680252) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 792711602964168718) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 1144040758250029158) (lf 8560226103384309628990) (lf 3154485291)) (node (lf 16174948497) (lf 8855473078959908634670) (lf 16174948497) (lf 16174948497)) (node (lf 811059) (lf 139646433460320) (lf 811059) (lf 811059))) (node (node (lf 9731940491) (lf 837764097616855084) (lf 1044925280483049492) (lf 9731940491)) (node (lf 62125695688749) (lf 102265185321018) (lf 62125695688749) (lf 62125695688749)) (node (lf 16711885001) (lf 1080990366486626406) (lf 16711885001) (lf 16711885001)) (node (lf 141303956185305) (lf 107758783856660) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 963857191810515078) (lf 12080701564) (lf 1153049058022850582) (lf 963857191810515078)) (node (lf 173726931304492) (lf 98967589961772) (lf 173726931304492) (lf 173726931304492)) (node (lf 9076843046387410583718) (lf 963872580610654266) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293455) (lf 1022408385884373028) (lf 3293455) (lf 3293455))) (node (node (lf 1297089471455625232) (lf 139646903238732) (lf 1153025969217847332) (lf 1297089471455625232)) (node (lf 1646665) (lf 1080958476891324460) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 125352647884876) (lf 7584194661) (lf 7584194661)) (node (lf 3260741) (lf 1022439174492110918) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1630343) (lf 3473789) (lf 7010483402019495477262) (lf 1630343)) (node (lf 24741897609229) (lf 837764099294576684) (lf 1153043564893814872) (lf 24741897609229)) (node (lf 1777861) (lf 131953475846198) (lf 1777861) (lf 1777861)) (node (lf 1859763) (lf 1144040757646032998) (lf 1859763) (lf 1859763))) (node (node (lf 1140973581) (lf 1116987274648551468) (lf 122052099407892) (lf 1140973581)) (node (lf 11879686313) (lf 139648580960332) (lf 11879686313) (lf 11879686313)) (node (lf 17114587351) (lf 1116994970222805046) (lf 17114587351) (lf 17114587351)) (node (lf 2089087) (lf 82470016352278) (lf 2089087) (lf 2089087))) (node (node (lf 50031738707979) (lf 136348368306230) (lf 8560027928508030550048) (lf 50031738707979)) (node (lf 105015911243935) (lf 1116987273641377836) (lf 105015911243935) (lf 105015911243935)) (node (lf 108807751488355205353373736) (lf 102261024571450) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3277083) (lf 1022425978204897318) (lf 3277083) (lf 3277083))) (node (node (lf 10773096719422698307588) (lf 1144031961552699399) (lf 1153030367398641702) (lf 10773096719422698307588)) (node (lf 14564270277) (lf 95662612332590) (lf 14564270277) (lf 14564270277)) (node (lf 8523751535) (lf 1117010363385905238) (lf 8523751535) (lf 8523751535)) (node (lf 3162451) (lf 140754334449752) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1187973) (lf 12080889991) (lf 1153029266276384782) (lf 1187973)) (node (lf 8707655931444491223180) (lf 95668115554350) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311441748167) (lf 12080382028) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 1022424876948422668) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940557) (lf 95666572050478) (lf 972891874627551252) (lf 14026940557)) (node (lf 837768498751226002) (lf 125354929586272) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 811043) (lf 1080981565829988406) (lf 811043) (lf 811043)) (node (lf 141304358969585) (lf 84669039607834) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1319053) (lf 1026922978548154426) (lf 1153018272367902752) (lf 1319053)) (node (lf 4765294659) (lf 1116987273641558060) (lf 4765294659) (lf 4765294659)) (node (lf 8855486620552901755048) (lf 1026922977944174650) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309863) (lf 1044959919931719728) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 139647037456474) (lf 7674701315354766327856) (lf 1368103)) (node (lf 12248998395249496195084) (lf 8855274920576303972398) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129722499121) (lf 131948912312410) (lf 62129722499121) (lf 62129722499121)) (node (lf 3162463) (lf 1044912086343385100) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 6493974566855176880140) (lf 155653)) (node (lf 88858040197222780681601030) (lf 126452763508832) (lf 7969930285327948841008) (lf 88858040197222780681601030)) (node (lf 14966989003) (lf 95663552036910) (lf 14966989003) (lf 14966989003)) (node (lf 141303419363561) (lf 1117018059967332442) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1384593) (lf 10604306508) (lf 1153049057485979662) (lf 1384593)) (node (lf 34637904994347) (lf 95668115832878) (lf 34637904994347) (lf 34637904994347)) (node (lf 119311441649815) (lf 12080611404) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 1044959917515800588) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 1080959577006932014) (lf 1044957166320730132) (lf 1204243)) (node (lf 11437512784544503578662) (lf 139648580960352) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1876069) (lf 125351037190198) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 1022435873004388378) (lf 3162371) (lf 3162371))) (node (node (lf 105014166282391) (lf 1080966174076698682) (lf 1044923081459990560) (lf 105014166282391)) (node (lf 13624713411) (lf 8412679162496524402732) (lf 13624713411) (lf 13624713411)) (node (lf 893027) (lf 9371981919621785370682) (lf 893027) (lf 893027)) (node (lf 3440943) (lf 107758783856700) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597573) (lf 3391851) (lf 1153030365653811212) (lf 1597573)) (node (lf 11342766245) (lf 125353252061284) (lf 999913472794427452) (lf 11342766245)) (node (lf 1071978770662473870) (lf 95665833852974) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9445818464107209818288) (lf 125352647884896) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13624254603) (lf 136350046134392) (lf 792721498568917012) (lf 13624254603)) (node (lf 105015240155279) (lf 117658348077110) (lf 105015240155279) (lf 105015240155279)) (node (lf 53332287348761) (lf 125356405981280) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693419988130267224) (lf 124804636262420) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10256632912558071889926) (lf 12080701530) (lf 936831191234347030) (lf 10256632912558071889926)) (node (lf 94905178124558541550665754) (lf 6862972516317008347180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 1144039658134208566) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 1022425977802244128) (lf 3326217) (lf 3326217))) (node (node (lf 8191075032088930599054) (lf 125351037075463) (lf 1153035864554209312) (lf 8191075032088930599054)) (node (lf 12027736542807803314182) (lf 1144008871808598060) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1958115) (lf 136347495645260) (lf 1958115) (lf 1958115)) (node (lf 3522875) (lf 1130525565012131902) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155205) (lf 3375481) (lf 5682272792713718054926) (lf 1155205)) (node (lf 3959775243) (lf 1144046255673950320) (lf 1153049060707205182) (lf 3959775243)) (node (lf 6107586627) (lf 1080959576402952238) (lf 6107586627) (lf 6107586627)) (node (lf 2007267) (lf 9150666049822886068324) (lf 2007267) (lf 2007267))) (node (node (lf 1215980696489771014) (lf 94566926204972) (lf 140748628738068) (lf 1215980696489771014)) (node (lf 11215841098488869093392) (lf 1116994972773449786) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12765696389844703002698) (lf 1144046258828066928) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1024123) (lf 138002668584980) (lf 1024123) (lf 1024123))) (node (node (lf 2214797333) (lf 9060319286) (lf 1153011674895384602) (lf 2214797333)) (node (lf 69823216705591) (lf 1116991675178090540) (lf 69823216705591) (lf 69823216705591)) (node (lf 66528037642343) (lf 1080966172667117626) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277077) (lf 1022424878559035428) (lf 3277077) (lf 3277077))) (node (node (lf 2617548835) (lf 117656804655190) (lf 792724797909237798) (lf 2617548835)) (node (lf 5436416069) (lf 98967723884590) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 131949717749836) (lf 7315693645) (lf 7315693645)) (node (lf 3260743) (lf 1130522267685158992) (lf 3260743) (lf 3260743)))) (node (node (node (lf 335889) (lf 3408255) (lf 1153009475066789902) (lf 335889)) (node (lf 59926403915789) (lf 1026915283644481580) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 963872586918969402) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 16845135932) (lf 8121131109) (lf 8121131109))) (node (node (lf 3288473613) (lf 98967724531758) (lf 999903577189629972) (lf 3288473613)) (node (lf 16174686377) (lf 1080981568917209174) (lf 16174686377) (lf 16174686377)) (node (lf 53332690018385) (lf 6443073590) (lf 53332690018385) (lf 53332690018385)) (node (lf 14093884496544902398014) (lf 1130517865746268182) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671579283) (lf 139646903238710) (lf 8191102054232423186464) (lf 10671579283)) (node (lf 1564849) (lf 8412553061706957799468) (lf 1564849) (lf 1564849)) (node (lf 132506789404841) (lf 102262903619642) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293473) (lf 140748629237798) (lf 3293473) (lf 3293473))) (node (node (lf 125905692565667) (lf 125353386082394) (lf 8560289140584953397286) (lf 125905692565667)) (node (lf 1663051) (lf 1035923578652377134) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 9150611998930776129622) (lf 16175194343) (lf 16175194343)) (node (lf 3178841) (lf 140754334580840) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286727) (lf 3424613) (lf 1153009474932572172) (lf 286727)) (node (lf 783718705347707014) (lf 136348502524000) (lf 1153040263674527792) (lf 783718705347707014)) (node (lf 14027382927) (lf 1144009971320061998) (lf 14027382927) (lf 14027382927)) (node (lf 132507191877809) (lf 1117019159478976602) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1646761) (lf 117658348478550) (lf 882787994900283412) (lf 1646761)) (node (lf 34637904994319) (lf 12080889932) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609976533143) (lf 1026938374865059926) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130791) (lf 1022405085873045518) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570256915) (lf 95666438111278) (lf 1153006177068728342) (lf 5570256915)) (node (lf 1482905) (lf 125354929782884) (lf 1482905) (lf 1482905)) (node (lf 107598678076773038304280612) (lf 8322236470) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293443) (lf 140752723329050) (lf 3293443) (lf 3293443))) (node (node (lf 122608365609119) (lf 1116994971229945914) (lf 8191210140623480274976) (lf 122608365609119)) (node (lf 1613893) (lf 963864886579478572) (lf 1613893) (lf 1613893)) (node (lf 1007727) (lf 1116994970491748410) (lf 1007727) (lf 1007727)) (node (lf 3244337) (lf 124808529051708) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597575) (lf 3285391) (lf 8560262104693537964044) (lf 1597575)) (node (lf 11879653541) (lf 1080990363332509798) (lf 140751984590908) (lf 11879653541)) (node (lf 53331750395921) (lf 95665833902126) (lf 53331750395921) (lf 53331750395921)) (node (lf 958563) (lf 126452159529056) (lf 958563) (lf 958563))) (node (node (lf 11476885643) (lf 10604216327) (lf 891800691847462932) (lf 11476885643)) (node (lf 8781505959783715651750) (lf 126454441230390) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12691900403601495359512) (lf 12080611424) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712130793) (lf 124805575901204) (lf 16712130793) (lf 16712130793))) (node (node (lf 87421443301523) (lf 126455917879398) (lf 1153025968278323222) (lf 87421443301523)) (node (lf 105015911276699) (lf 8412499018511429255212) (lf 105015911276699) (lf 105015911276699)) (node (lf 135805324288199) (lf 1144040757645852726) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260685) (lf 1130522264463933472) (lf 3260685) (lf 3260685))) (node (node (lf 8191210140077751713934) (lf 131950321729612) (lf 1153043561135718432) (lf 8191210140077751713934)) (node (lf 15503794375) (lf 1026915281362780204) (lf 15503794375) (lf 15503794375)) (node (lf 1859787) (lf 131948912312396) (lf 1859787) (lf 1859787)) (node (lf 3309885) (lf 1022425980218163268) (lf 3309885) (lf 3309885)))) (node (node (node (lf 122887) (lf 3473785) (lf 7305586271203111387150) (lf 122887)) (node (lf 11611234443) (lf 1144050653720461432) (lf 1153040265150922822) (lf 11611234443)) (node (lf 1728707) (lf 1144009971320455214) (lf 1728707) (lf 1728707)) (node (lf 2023651) (lf 9372063007504822370404) (lf 2023651) (lf 2023651))) (node (node (lf 96217938927759) (lf 94567060471852) (lf 891809487940616212) (lf 96217938927759)) (node (lf 11879702701) (lf 10603937868) (lf 11879702701) (lf 11879702701)) (node (lf 104576584825607806998102042) (lf 102259682132022) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089211) (lf 127558583386132) (lf 2089211) (lf 2089211))) (node (node (lf 1253527) (lf 9060433974) (lf 1153018271965249562) (lf 1253527)) (node (lf 1432213954964701230) (lf 94563100704812) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 66528037642341) (lf 963872580879171642) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211543) (lf 1044959919126413348) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 1035945571099918422) (lf 140748628918310) (lf 12013838499)) (node (lf 7047094345) (lf 98967724179502) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 139646433460300) (lf 7315497005) (lf 7315497005)) (node (lf 3440973) (lf 140751447810128) (lf 3440973) (lf 3440973)))) (node (node (node (lf 598057) (lf 3539327) (lf 792711603769704462) (lf 598057)) (node (lf 97318390292621) (lf 94568604205100) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641470535) (lf 1035930180957028410) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114357) (lf 1022399588180606988) (lf 16712114357) (lf 16712114357))) (node (node (lf 5436219409) (lf 837765197262700590) (lf 972885277557686292) (lf 5436219409)) (node (lf 3959873587) (lf 10603987034) (lf 3959873587) (lf 3959873587)) (node (lf 1585320401457315920) (lf 136347495530550) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358953151) (lf 1044959918186889238) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12550627467) (lf 963872583764852794) (lf 7010555469509138186272) (lf 12550627467)) (node (lf 17248542881) (lf 9371783753541599313964) (lf 17248542881) (lf 17248542881)) (node (lf 132506789388457) (lf 1080966172667281466) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195173) (lf 124806381404208) (lf 3195173) (lf 3195173))) (node (node (lf 125906229469349) (lf 131950455947354) (lf 882802288551755824) (lf 125906229469349)) (node (lf 6107521091) (lf 1144009971319881774) (lf 6107521091) (lf 6107521091)) (node (lf 17114718439) (lf 9150666042126304673878) (lf 17114718439) (lf 17114718439)) (node (lf 3342681) (lf 1152999579327774732) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548875) (lf 3424615) (lf 1153011673955860492) (lf 548875)) (node (lf 1035923583015338118) (lf 139647037456480) (lf 972881979022753852) (lf 1035923583015338118)) (node (lf 14966939791) (lf 9150548926545760272430) (lf 14966939791) (lf 14966939791)) (node (lf 132507057660081) (lf 131949717749850) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812045835) (lf 10604306528) (lf 1044917583901540372) (lf 1812045835)) (node (lf 61026049777679) (lf 125356406456420) (lf 61026049777679) (lf 61026049777679)) (node (lf 8191327264458147414166) (lf 1144031965176905814) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 78071969841166) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 12080685110) (lf 8560009908611962896406) (lf 12013756563)) (node (lf 2039977) (lf 1144040759793533030) (lf 2039977) (lf 2039977)) (node (lf 134705812644037) (lf 131948912312374) (lf 134705812644037) (lf 134705812644037)) (node (lf 3514795) (lf 1022408385615937568) (lf 3514795) (lf 3514795))) (node (node (lf 105014032031887) (lf 102263642095674) (lf 8560172043696106668064) (lf 105014032031887)) (node (lf 11953940559313576148996) (lf 1080958476085837868) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811051) (lf 1080981565829988428) (lf 811051) (lf 811051)) (node (lf 3424567) (lf 122052435230780) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3457393) (lf 675618010907705358) (lf 1335443)) (node (lf 15637815465) (lf 126452159528965) (lf 1153030369009254462) (lf 15637815465)) (node (lf 12396716465226405969936) (lf 9150611976940543574062) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974931) (lf 1144046255204073568) (lf 974931) (lf 974931))) (node (node (lf 9887652990688889487364) (lf 783720902088310828) (lf 1044923081459761172) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 139648580960310) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384921) (lf 1117018063994028132) (lf 14564384921) (lf 14564384921)) (node (lf 136905641238745) (lf 15234203668) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7895918115861830975622) (lf 136351522529400) (lf 8560262110191096102934) (lf 7895918115861830975622)) (node (lf 1126002723126591642) (lf 98967589666860) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076870068535266394310) (lf 136347764326454) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211535) (lf 140748226584608) (lf 3211535) (lf 3211535))) (node (node (lf 158336117121048) (lf 8322121733) (lf 792723698397610020) (lf 158336117121048)) (node (lf 127008023044291) (lf 1035922480617537580) (lf 127008023044291) (lf 127008023044291)) (node (lf 1663147) (lf 1035953265466703948) (lf 1663147) (lf 1663147)) (node (lf 3424579) (lf 140752723673156) (lf 3424579) (lf 3424579)))) (node (node (node (lf 1171591) (lf 3391869) (lf 6125039686479826386958) (lf 1171591)) (node (lf 12550758563) (lf 783720903766032428) (lf 1153043564356943952) (lf 12550758563)) (node (lf 1777875) (lf 12080382006) (lf 1777875) (lf 1777875)) (node (lf 2056403) (lf 9372026979807314968678) (lf 2056403) (lf 2056403))) (node (node (lf 11745353871) (lf 1080958477495304236) (lf 1044931877552914452) (lf 11745353871)) (node (lf 11879702673) (lf 131951999451212) (lf 11879702673) (lf 11879702673)) (node (lf 69825498701911) (lf 1026922976333217846) (lf 69825498701911) (lf 69825498701911)) (node (lf 1711436586065756220) (lf 1022405086409916438) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1777817) (lf 126452897726518) (lf 1153043560733065242) (lf 1777817)) (node (lf 12819226783) (lf 1026915279751790636) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642281) (lf 9150548933142830039098) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162395) (lf 91266109374502) (lf 3162395) (lf 3162395))) (node (node (lf 8338730055520019054755) (lf 117656670666838) (lf 8191210143922015158310) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 1116991675312308270) (lf 14564270279) (lf 14564270279)) (node (lf 131957302001836) (lf 117656066408534) (lf 131957302001836) (lf 131957302001836)) (node (lf 3244369) (lf 1130525566756962392) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1253511) (lf 95668115906606) (lf 1153018271159943182) (lf 1253511)) (node (lf 130303739076749) (lf 837765198806204462) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511405016791359471638) (lf 1144016572014116922) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023543) (lf 1022413881831981068) (lf 2023543) (lf 2023543))) (node (node (lf 14026940559) (lf 963865986695086126) (lf 972886377069330452) (lf 14026940559)) (node (lf 12148170899) (lf 136350046027866) (lf 12148170899) (lf 12148170899)) (node (lf 827491) (lf 117654187327542) (lf 827491) (lf 827491)) (node (lf 9445881521099733975230) (lf 1022407285701640218) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10805797005) (lf 102261024309253) (lf 7969786161343779700768) (lf 10805797005)) (node (lf 17248428193) (lf 1026915279751970860) (lf 17248428193) (lf 17248428193)) (node (lf 136905372803241) (lf 8486529196882861523002) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162407) (lf 1022431476434206768) (lf 3162407) (lf 3162407))) (node (node (lf 8412526037914533249156) (lf 8926494810) (lf 999895880608219184) (lf 8412526037914533249156)) (node (lf 42336231399437) (lf 837765194645454894) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718383) (lf 9372062999808240975958) (lf 17114718383) (lf 17114718383)) (node (lf 3473755) (lf 76969840640012) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 1153018271025725452) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1080989263820882020) (lf 972886377069330492) (lf 7046766631)) (node (lf 999913480043151502) (lf 1026916379263713326) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 141303419117745) (lf 139646433460314) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5033385995) (lf 126454441484390) (lf 936833390257324052) (lf 5033385995)) (node (lf 97318524510375) (lf 12080889980) (lf 97318524510375) (lf 97318524510375)) (node (lf 9076798001593970114710) (lf 131953475846234) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988264583272) (lf 1022435872199081998) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1243006692703223812) (lf 12080218119) (lf 792716001816215574) (lf 1243006692703223812)) (node (lf 34638710399003) (lf 136350046060664) (lf 34638710399003) (lf 34638710399003)) (node (lf 9003074085041039229124) (lf 1035953265466703926) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211529) (lf 855771896774901792) (lf 3211529) (lf 3211529))) (node (node (lf 122606218043535) (lf 9060433996) (lf 8560181050895361425440) (lf 122606218043535)) (node (lf 15369576645) (lf 1026915279752134700) (lf 15369576645) (lf 15369576645)) (node (lf 1941731) (lf 6443188300) (lf 1941731) (lf 1941731)) (node (lf 3391803) (lf 17181728828) (lf 3391803) (lf 3391803)))) (node (node (node (lf 106501) (lf 3424627) (lf 855761998686879758) (lf 106501)) (node (lf 3959791659) (lf 1117024657909678192) (lf 1153035866567475262) (lf 3959791659)) (node (lf 131955422724240) (lf 9150620984139798331438) (lf 131955422724240) (lf 131955422724240)) (node (lf 679987) (lf 8855473108646722584676) (lf 679987) (lf 679987))) (node (node (lf 11610988683) (lf 94566926090284) (lf 792724797103849492) (lf 11610988683)) (node (lf 62125695688745) (lf 102265185370170) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711884953) (lf 1117019163505655910) (lf 16711884953) (lf 16711884953)) (node (lf 17249018089) (lf 124807723646996) (lf 17249018089) (lf 17249018089))) (node (node (lf 1253401) (lf 139650057412734) (lf 6493974574551758274586) (lf 1253401)) (node (lf 173731159187514) (lf 98967590010924) (lf 173731159187514) (lf 173731159187514)) (node (lf 9076870067985174806694) (lf 102260621803578) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326223) (lf 1022413883442593828) (lf 3326223) (lf 3326223))) (node (node (lf 1319071) (lf 139647037456460) (lf 1153030367264423972) (lf 1319071)) (node (lf 4899528773) (lf 9372026947921477763116) (lf 4899528773) (lf 4899528773)) (node (lf 8389533805) (lf 1144039658134208588) (lf 8389533805) (lf 8389533805)) (node (lf 3342661) (lf 1044959921408114758) (lf 3342661) (lf 3342661)))) (node (node (node (lf 57349) (lf 3506557) (lf 7305631307199385174030) (lf 57349)) (node (lf 33538393350181) (lf 94568603811884) (lf 1153049062452035672) (lf 33538393350181)) (node (lf 2007257) (lf 136351522422838) (lf 2007257) (lf 2007257)) (node (lf 1728691) (lf 1117024657305698416) (lf 1728691) (lf 1728691))) (node (node (lf 2214731791) (lf 94566321848325) (lf 127550328635412) (lf 2214731791)) (node (lf 132503030833321) (lf 117658348109910) (lf 132503030833321) (lf 132503030833321)) (node (lf 14967038111) (lf 102262903357494) (lf 14967038111) (lf 14967038111)) (node (lf 69826975096895) (lf 124804636573718) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1270046982567772170) (lf 136348502523958) (lf 1153011675298037792) (lf 1270046982567772170)) (node (lf 140200551866543) (lf 94566321930284) (lf 140200551866543) (lf 140200551866543)) (node (lf 132506789404901) (lf 1026922976333479994) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178785) (lf 1022431475763118118) (lf 3178785) (lf 3178785))) (node (node (lf 88255274378863047984037892) (lf 1144031962157006934) (lf 8560226090190170095654) (lf 88255274378863047984037892)) (node (lf 15638012101) (lf 963865983540707374) (lf 15638012101) (lf 15638012101)) (node (lf 7584210991) (lf 117656066457686) (lf 7584210991) (lf 7584210991)) (node (lf 3277139) (lf 1044959923018727518) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1253509) (lf 10604290102) (lf 1153030365788028942) (lf 1253509)) (node (lf 1062946280693907596) (lf 95668115603502) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610110881991) (lf 125356405981260) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147447) (lf 1022425976460066828) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879587985) (lf 95666437881902) (lf 1044949469739221012) (lf 11879587985)) (node (lf 12148170917) (lf 126454441230432) (lf 12148170917) (lf 12148170917)) (node (lf 1876195) (lf 1117010363385823286) (lf 1876195) (lf 1876195)) (node (lf 17249067257) (lf 1022421579353014298) (lf 17249067257) (lf 17249067257))) (node (node (lf 10738679948) (lf 1026922978682372154) (lf 855771894291857440) (lf 10738679948)) (node (lf 5033746499) (lf 94566322110508) (lf 5033746499) (lf 5033746499)) (node (lf 9150634525732254580904) (lf 9371972912422530613306) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3326247) (lf 140752723509296) (lf 3326247) (lf 3326247))) (node (node (lf 56628540153895) (lf 125351037239301) (lf 8191210149419573297200) (lf 56628540153895)) (node (lf 12249124497688531386380) (lf 9150422825756193669166) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129454063665) (lf 136347495694426) (lf 62129454063665) (lf 62129454063665)) (node (lf 3318163) (lf 140746883760140) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 7674566187574735667212) (lf 548869)) (node (lf 88859811084653856798556166) (lf 126452897726560) (lf 8191291214212866113584) (lf 88859811084653856798556166)) (node (lf 14027415695) (lf 95663954690094) (lf 14027415695) (lf 14027415695)) (node (lf 132507192074449) (lf 125352647884890) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1646737) (lf 117658348077061) (lf 693636807732150292) (lf 1646737)) (node (lf 26941189349391) (lf 1144009973467955246) (lf 26941189349391) (lf 26941189349391)) (node (lf 135804250415255) (lf 139650057355340) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798647) (lf 140752723214348) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 1116988374025961518) (lf 140752387293204) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 1035953269224816740) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 57731139018789) (lf 126450683035702) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195139) (lf 1130522264061280282) (lf 3195139) (lf 3195139))) (node (node (lf 122606352326807) (lf 1080966172666970119) (lf 140748226265120) (lf 122606352326807)) (node (lf 13624729795) (lf 8486466138791496826924) (lf 13624729795) (lf 13624729795)) (node (lf 893003) (lf 9150666026733141884986) (lf 893003) (lf 893003)) (node (lf 3457327) (lf 124807723647036) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1138823) (lf 3457387) (lf 7969930265536739541004) (lf 1138823)) (node (lf 11879653543) (lf 125353386279012) (lf 140751447654460) (lf 11879653543)) (node (lf 1712209) (lf 1144009971320176686) (lf 1712209) (lf 1712209)) (node (lf 9445818464106941382832) (lf 1144039658134208608) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10403045515) (lf 136350046150776) (lf 87964957016084) (lf 10403045515)) (node (lf 131403519221903) (lf 10603937846) (lf 131403519221903) (lf 131403519221903)) (node (lf 66526963769417) (lf 126455917625440) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956299993) (lf 124804904730644) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10256777027746147745798) (lf 125356406251620) (lf 972859988790181910) (lf 10256777027746147745798)) (node (lf 94905178124558541550600218) (lf 783720898263105580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 57731273252903) (lf 1080990361923141686) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178765) (lf 1022431475360464928) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627843104918) (lf 125353386082380) (lf 8560262115688654241824) (lf 8191210140627843104918)) (node (lf 98531217821732469624815622) (lf 8486529189186280128556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056431) (lf 8322236492) (lf 2056431) (lf 2056431)) (node (lf 3178813) (lf 1044959920871243838) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1351813) (lf 3408249) (lf 5903633721598635327502) (lf 1351813)) (node (lf 11745468587) (lf 1144046255808168048) (lf 1153035866970128452) (lf 11745468587)) (node (lf 6107586579) (lf 9372026949020989390894) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 1080989263216902244) (lf 2007251) (lf 2007251))) (node (node (lf 9961448974183116652550) (lf 94567060422700) (lf 96761050169364) (lf 9961448974183116652550)) (node (lf 91882494582086001678942224) (lf 102265185599546) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12765696389844703002650) (lf 136351522455672) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1040507) (lf 118753900298260) (lf 1040507) (lf 1040507))) (node (node (lf 5972893717) (lf 117656670355510) (lf 1153012774407028762) (lf 5972893717)) (node (lf 69823216705583) (lf 98967590240300) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243881) (lf 1116994970222952506) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293461) (lf 1022425978070679588) (lf 3293461) (lf 3293461))) (node (node (lf 87650737709102135901454371) (lf 1026938371710943318) (lf 8191147093527231856678) (lf 87650737709102135901454371)) (node (lf 5973286981) (lf 837768498414829614) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 1144046255204073548) (lf 7315693613) (lf 7315693613)) (node (lf 3293511) (lf 1022439175163199568) (lf 3293511) (lf 3293511)))) (node (node (node (lf 598033) (lf 3441023) (lf 1153011674090078222) (lf 598033)) (node (lf 90673421238059478307651620) (lf 1035922482899238956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232775721031) (lf 102266661716026) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566565) (lf 127558583541864) (lf 8389566565) (lf 8389566565))) (node (node (lf 5435957261) (lf 95666437537838) (lf 1044939574134423572) (lf 5435957261)) (node (lf 16174686353) (lf 1117010365936238678) (lf 16174686353) (lf 16174686353)) (node (lf 53332690018337) (lf 125351037075510) (lf 53332690018337) (lf 53332690018337)) (node (lf 14093884496544365527102) (lf 1022435872735952918) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671579275) (lf 139647037456438) (lf 8560036935707285307424) (lf 10671579275)) (node (lf 1564833) (lf 8486340038001930223660) (lf 1564833) (lf 1564833)) (node (lf 136904835915977) (lf 1144016568389943354) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326241) (lf 140752723427366) (lf 3326241) (lf 3326241))) (node (node (lf 125906229436579) (lf 126450683035653) (lf 1153043561538371622) (lf 125906229436579)) (node (lf 5167996995) (lf 1080959575597170734) (lf 5167996995) (lf 5167996995)) (node (lf 17114734831) (lf 8855473100950141190230) (lf 17114734831) (lf 17114734831)) (node (lf 3211609) (lf 5903597691702104670220) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548871) (lf 3457381) (lf 7010501415318493364236) (lf 548871)) (node (lf 8486285992611741450374) (lf 8322285573) (lf 1153043562209460272) (lf 8486285992611741450374)) (node (lf 16040845521) (lf 963865983809404974) (lf 16040845521) (lf 16040845521)) (node (lf 132507057856721) (lf 126452159529050) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7379454317793767374980) (lf 10604290138) (lf 891795194289242132) (lf 7379454317793767374980)) (node (lf 61027123601455) (lf 117659825061974) (lf 61027123601455) (lf 61027123601455)) (node (lf 135804653068439) (lf 1080981570393604182) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130775) (lf 1022407284896333838) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403111059) (lf 95666572329006) (lf 6493974572352735019030) (lf 10403111059)) (node (lf 2039989) (lf 1144039660281905252) (lf 2039989) (lf 2039989)) (node (lf 107598678076771388835266596) (lf 139646433181750) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326211) (lf 140754333941786) (lf 3326211) (lf 3326211))) (node (node (lf 87421577519247) (lf 102262903357445) (lf 8560145022098342395936) (lf 87421577519247)) (node (lf 55530505183301) (lf 94564443177004) (lf 55530505183301) (lf 55530505183301)) (node (lf 909387) (lf 9372062984415078187066) (lf 909387) (lf 909387)) (node (lf 3260721) (lf 138002668585020) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1204363) (lf 3375473) (lf 1153040261258608652) (lf 1204363)) (node (lf 1384613) (lf 1080990363466727526) (lf 140752387293244) (lf 1384613)) (node (lf 62127843418129) (lf 1144009971320225838) (lf 62127843418129) (lf 62127843418129)) (node (lf 958547) (lf 1144040757645852768) (lf 958547) (lf 958547))) (node (node (lf 13624369291) (lf 10604306556) (lf 936836688792256532) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 131951999451190) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12691900407449987383320) (lf 139650057355360) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16712130777) (lf 124805710135316) (lf 16712130777) (lf 16712130777))) (node (node (lf 118208171548823) (lf 126455917895782) (lf 1153030366324899862) (lf 118208171548823)) (node (lf 1126004372998078634) (lf 8855220876281263800364) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 135805324288167) (lf 1117024657037197366) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293453) (lf 1022439171941974048) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 131950455947340) (lf 1153049058693939232) (lf 1318945)) (node (lf 127008023060679) (lf 9371972904725949218860) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859755) (lf 136347495694412) (lf 1859755) (lf 1859755)) (node (lf 3162431) (lf 1022431477776384068) (lf 3162431) (lf 3162431)))) (node (node (node (lf 188423) (lf 3187075) (lf 1153003977508569102) (lf 188423)) (node (lf 11745452195) (lf 1144050653854679160) (lf 1153043563685855302) (lf 11745452195)) (node (lf 1728659) (lf 102266661453878) (lf 1728659) (lf 1728659)) (node (lf 2023635) (lf 1144039658134405220) (lf 2023635) (lf 2023635))) (node (node (lf 10671497359) (lf 1026915281966759980) (lf 936845484885409812) (lf 10671497359)) (node (lf 132503030849709) (lf 10603987020) (lf 132503030849709) (lf 132503030849709)) (node (lf 1826911) (lf 963872580610506806) (lf 1826911) (lf 1826911)) (node (lf 2056379) (lf 17181728788) (lf 2056379) (lf 2056379))) (node (node (lf 14563877015) (lf 8926265398) (lf 140747823611930) (lf 14563877015)) (node (lf 12819325103) (lf 963864884029079596) (lf 12819325103) (lf 12819325103)) (node (lf 62129454227497) (lf 963872581281824826) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227927) (lf 140752723410980) (lf 3227927) (lf 3227927))) (node (node (lf 11476983971) (lf 1080981567239487574) (lf 7231979452087373643814) (lf 11476983971)) (node (lf 7047159881) (lf 98967724228654) (lf 7047159881) (lf 7047159881)) (node (lf 16175177957) (lf 1035945568885227606) (lf 16175177957) (lf 16175177957)) (node (lf 3457357) (lf 140752723771472) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79791760605869320014184452) (lf 126452897726469) (lf 7305703364793423233038) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 1144008873956327468) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 1080966177230815290) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007269) (lf 1022405085738827788) (lf 2007269) (lf 2007269))) (node (node (lf 9731956877) (lf 95666437718062) (lf 1044942872669356052) (lf 9731956877)) (node (lf 3691405347) (lf 125354929586266) (lf 3691405347) (lf 3691405347)) (node (lf 1585320401457315872) (lf 8322121782) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 141304358756543) (lf 140752723296278) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 102815008776339) (lf 963872583899070522) (lf 7231916398394055458848) (lf 102815008776339)) (node (lf 1450145) (lf 963864884029259820) (lf 1450145) (lf 1450145)) (node (lf 136904835899593) (lf 1116994970223116346) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227941) (lf 138000520937520) (lf 3227941) (lf 3227941))) (node (node (lf 125906229502117) (lf 136348368306266) (lf 891809487940714544) (lf 125906229502117)) (node (lf 1663171) (lf 837765193303277614) (lf 1663171) (lf 1663171)) (node (lf 1958119) (lf 1080981566635507798) (lf 1958119) (lf 1958119)) (node (lf 3359067) (lf 720652908340871180) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286739) (lf 3457383) (lf 7010510422517748121612) (lf 286739)) (node (lf 1384489) (lf 1035953265466703877) (lf 999903577189630012) (lf 1384489)) (node (lf 14966907023) (lf 963865986091106350) (lf 14966907023) (lf 14966907023)) (node (lf 141303419314385) (lf 1144046255204073562) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1812062219) (lf 125354929856612) (lf 140747554865172) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 126455918084198) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076798002144061571222) (lf 12080382042) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050661371723990) (lf 1022424877082640398) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14161240211) (lf 102266662068282) (lf 1153009475603660822) (lf 14161240211)) (node (lf 2039961) (lf 1117024659587399792) (lf 2039961) (lf 2039961)) (node (lf 134705812644005) (lf 136347495694390) (lf 134705812644005) (lf 134705812644005)) (node (lf 3547567) (lf 1022413883174158368) (lf 3547567) (lf 3547567))) (node (node (lf 122606218076303) (lf 1144016568860000314) (lf 1153029267484344352) (lf 122606218076303)) (node (lf 11953940561512800755716) (lf 1116987273641672748) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 614443) (lf 1117010363385823308) (lf 614443) (lf 614443)) (node (lf 3473719) (lf 127550328954940) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597587) (lf 3482023) (lf 720654007852498958) (lf 1597587)) (node (lf 1908905) (lf 126452763689062) (lf 7969930293024530235454) (lf 1908905)) (node (lf 12396716473473078722576) (lf 1026916380874407982) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 974899) (lf 136347764326496) (lf 974899) (lf 974899))) (node (node (lf 9887797105876965343236) (lf 98967590314028) (lf 140748226035732) (lf 9887797105876965343236)) (node (lf 1450033) (lf 102265185206330) (lf 1450033) (lf 1450033)) (node (lf 136903762043081) (lf 125356406177892) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114409) (lf 124807320944660) (lf 16712114409) (lf 16712114409))) (node (node (lf 963853893275631750) (lf 12080611333) (lf 1153040261929697302) (lf 963853893275631750)) (node (lf 9224227823600260169882) (lf 98967589847084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870068535266394278) (lf 1144050653250650166) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244303) (lf 140752723378208) (lf 3244303) (lf 3244303))) (node (node (lf 158336117121040) (lf 8926494796) (lf 1153018272636338212) (lf 158336117121040)) (node (lf 15503909063) (lf 9371981911925203976236) (lf 15503909063) (lf 15503909063)) (node (lf 9224444023323630321834) (lf 1080989262411497548) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3178821) (lf 140754334285892) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1237127) (lf 3416479) (lf 6493974567954688507918) (lf 1237127)) (node (lf 12550758539) (lf 98967590518828) (lf 1153049061915164752) (lf 12550758539)) (node (lf 14564352197) (lf 125356405981238) (lf 14564352197) (lf 14564352197)) (node (lf 2056371) (lf 1117019159747559526) (lf 2056371) (lf 2056371))) (node (node (lf 6420178585566483398790) (lf 1080958476085460999) (lf 140749299908628) (lf 6420178585566483398790)) (node (lf 16174686383) (lf 136350046027852) (lf 16174686383) (lf 16174686383)) (node (lf 69825364451415) (lf 1035930175722176566) (lf 69825364451415) (lf 69825364451415)) (node (lf 1711436586065690684) (lf 1130491477466808342) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1269787) (lf 131950321729590) (lf 1153049058291286042) (lf 1269787)) (node (lf 17114325167) (lf 1035922479140749356) (lf 17114325167) (lf 17114325167)) (node (lf 108807456308923179341512744) (lf 963872583160873018) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195163) (lf 1022421580158320678) (lf 3195163) (lf 3195163))) (node (node (lf 1351717) (lf 117656804884566) (lf 8560145025396877279270) (lf 1351717)) (node (lf 15638012103) (lf 98967724458030) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 1144031961552732246) (lf 1957999) (lf 1957999)) (node (lf 3260753) (lf 1044959922616074328) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384583) (lf 95668115922990) (lf 140747018305550) (lf 1384583)) (node (lf 792728653582860428) (lf 95668115439662) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038389123694614) (lf 117659824472140) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523817079) (lf 76972458213388) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715085) (lf 963865983540641799) (lf 1044943972181000212) (lf 10805715085)) (node (lf 12550824099) (lf 10604216410) (lf 12550824099) (lf 12550824099)) (node (lf 843875) (lf 1026938369496236086) (lf 843875) (lf 843875)) (node (lf 9445881521099197104318) (lf 1022408385213284378) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1319067) (lf 102263507648570) (lf 8191147090228696973344) (lf 1319067)) (node (lf 140750240481440) (lf 1035922479140929580) (lf 140750240481440) (lf 140750240481440)) (node (lf 9150666052579048063176) (lf 8855464078357723643962) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227943) (lf 1022435874480783408) (lf 3227943) (lf 3227943))) (node (node (lf 8412526040113556504708) (lf 8322236423) (lf 1044931877553012784) (lf 8412526040113556504708)) (node (lf 44535388872717) (lf 8412553062806469427246) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958063) (lf 1144031961553010774) (lf 1958063) (lf 1958063)) (node (lf 3490139) (lf 936825693675880460) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 140746884087820) (lf 1138821)) (node (lf 3288670245) (lf 1117018060839911524) (lf 999907975236206652) (lf 3288670245)) (node (lf 1071971074081079438) (lf 1035923578652672046) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9445818464107210014928) (lf 1035953265466703968) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9597722763) (lf 126454441500774) (lf 1044919782924828692) (lf 9597722763)) (node (lf 97318524510351) (lf 139650057617534) (lf 97318524510351) (lf 97318524510351)) (node (lf 1777753) (lf 136351522422874) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583256) (lf 1044959917650018318) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 151734014066692) (lf 12080701516) (lf 7969786155846221561878) (lf 151734014066692)) (node (lf 33539064422427) (lf 1144050655398183032) (lf 33539064422427) (lf 33539064422427)) (node (lf 9003074085041039229092) (lf 1080989262411497526) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227913) (lf 1022421579755667488) (lf 3227913) (lf 3227913))) (node (node (lf 122608365592727) (lf 9060483148) (lf 1153030366995988512) (lf 122608365592727)) (node (lf 1026930679425286276) (lf 1035922479141093420) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056429) (lf 125351037190220) (lf 2056429) (lf 2056429)) (node (lf 3440955) (lf 17181925436) (lf 3440955) (lf 3440955)))) (node (node (node (lf 172037) (lf 3473779) (lf 972855590743343118) (lf 172037)) (node (lf 3154468899) (lf 1117024658043895920) (lf 8191327250706466537534) (lf 3154468899)) (node (lf 1728595) (lf 1035923580129165358) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 9150621013826612281444) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11611021453) (lf 94567060308012) (lf 936839987327189012) (lf 11611021453)) (node (lf 62125695688721) (lf 1026922980225876026) (lf 62125695688721) (lf 62125695688721)) (node (lf 1117012018962432152) (lf 1144040761269928038) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17249018073) (lf 138001863180308) (lf 17249018073) (lf 17249018073))) (node (node (lf 1677910037) (lf 139650057429118) (lf 7674566195271317061658) (lf 1677910037)) (node (lf 173731159187500) (lf 1026919682630516780) (lf 173731159187500) (lf 173731159187500)) (node (lf 1908841) (lf 102261024456762) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 90166597746724) (lf 3178773) (lf 3178773))) (node (node (lf 1319065) (lf 117656670388310) (lf 1153035864822644772) (lf 1319065)) (node (lf 5436416071) (lf 1116987273910353964) (lf 5436416071) (lf 5436416071)) (node (lf 7584194637) (lf 1117019159478976588) (lf 7584194637) (lf 7584194637)) (node (lf 3162439) (lf 140752723689542) (lf 3162439) (lf 3162439)))) (node (node (node (lf 139271) (lf 3539325) (lf 7674566188674247294990) (lf 139271)) (node (lf 26941055082509) (lf 963864888861179948) (lf 1153049062854688862) (lf 26941055082509)) (node (lf 16443449541) (lf 12080611382) (lf 16443449541) (lf 16443449541)) (node (lf 9224480056518695862450) (lf 9372063014101892137072) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473615) (lf 94566926483500) (lf 17180360724) (lf 3288473615)) (node (lf 11879686289) (lf 117658348159062) (lf 11879686289) (lf 11879686289)) (node (lf 140202699579551) (lf 1144016568389681206) (lf 140202699579551) (lf 140202699579551)) (node (lf 69826438225983) (lf 1130507970141470742) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1270064574753816586) (lf 8926494774) (lf 6494001599448057430048) (lf 1270064574753816586)) (node (lf 140200551866527) (lf 1144008871808253996) (lf 140200551866527) (lf 140200551866527)) (node (lf 136904835916005) (lf 1035930175722438714) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211553) (lf 1022435873809694758) (lf 3211553) (lf 3211553))) (node (node (lf 10773348921001831055364) (lf 8926265434) (lf 1153035864956862502) (lf 10773348921001831055364)) (node (lf 14564335817) (lf 95663551856686) (lf 14564335817) (lf 14564335817)) (node (lf 8523735143) (lf 1144031961552781398) (lf 8523735143) (lf 8523735143)) (node (lf 3342675) (lf 140752723886174) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1384581) (lf 10604306486) (lf 1153035863346249742) (lf 1384581)) (node (lf 1062944631225090188) (lf 1035923582410866734) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804653084887) (lf 126455917625420) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800679) (lf 1022431474018287628) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027071633) (lf 95666572099630) (lf 140751447654420) (lf 14027071633)) (node (lf 16443154597) (lf 131951999451232) (lf 16443154597) (lf 16443154597)) (node (lf 1892579) (lf 117656066375734) (lf 1892579) (lf 1892579)) (node (lf 17249067249) (lf 1022424877887946778) (lf 17249067249) (lf 17249067249))) (node (node (lf 88521357615255) (lf 1035930177802911802) (lf 936836688792485920) (lf 88521357615255)) (node (lf 5570650179) (lf 1144008871808434220) (lf 5570650179) (lf 5570650179)) (node (lf 9150666052579047833768) (lf 8855473085556978401338) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375405) (lf 140754334122032) (lf 3375405) (lf 3375405))) (node (node (lf 30239724199971) (lf 125353251864672) (lf 1153025970023153712) (lf 30239724199971)) (node (lf 12249124496039062568972) (lf 837765196524503086) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312605488510992464) (lf 8322285658) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3375457) (lf 6051207673089068548108) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 7969714092754625363980) (lf 90119)) (node (lf 88859811120685952419553286) (lf 131950321729632) (lf 1153035865627951152) (lf 88859811120685952419553286)) (node (lf 14966988999) (lf 1026916379263598638) (lf 14966988999) (lf 14966988999)) (node (lf 132507192074417) (lf 1144039658134208602) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1384601) (lf 117658348462166) (lf 720658405899026452) (lf 1384601)) (node (lf 34637904994343) (lf 12080889910) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609976631447) (lf 117659824504918) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 140754333827084) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 1116988374160179246) (lf 140753058463764) (lf 1812111379)) (node (lf 93696104730988573316399126) (lf 1080989265498603620) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64328208785445) (lf 131948912263222) (lf 64328208785445) (lf 64328208785445)) (node (lf 3227907) (lf 1022439171539320858) (lf 3227907) (lf 3227907))) (node (node (lf 105014166282383) (lf 1080966174210916410) (lf 7674701306558673305632) (lf 105014166282383)) (node (lf 14161600707) (lf 8855401020266358947884) (lf 14161600707) (lf 14161600707)) (node (lf 892971) (lf 1080966173472718906) (lf 892971) (lf 892971)) (node (lf 3522863) (lf 108858295500860) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1204359) (lf 3506539) (lf 8560226075896518934540) (lf 1204359)) (node (lf 1384615) (lf 1144039658604183652) (lf 999917870841004092) (lf 1384615)) (node (lf 53331750395977) (lf 1080959575597514798) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445818463007429755056) (lf 1080990361923141728) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 11476787339) (lf 10604216325) (lf 855771894291628052) (lf 11476787339)) (node (lf 105015105872015) (lf 10603986998) (lf 105015105872015) (lf 105015105872015)) (node (lf 66526963769369) (lf 131953475846240) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018103) (lf 124805307432980) (lf 17249018103) (lf 17249018103))) (node (node (lf 84023517546404981246148614) (lf 125356406268004) (lf 999881586957058070) (lf 84023517546404981246148614)) (node (lf 94905178115550791936065562) (lf 7895990184446622285868) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 108203214782563847118798918) (lf 1117019159478976566) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195149) (lf 1130517866417356832) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627843104910) (lf 126450682920965) (lf 1153040262600785952) (lf 8191210140627843104910)) (node (lf 12027736550504451858438) (lf 8855464070661142249516) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1958091) (lf 139646433181772) (lf 1958091) (lf 1958091)) (node (lf 3195197) (lf 140750239850558) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1613957) (lf 3424633) (lf 6493929531958414721038) (lf 1613957)) (node (lf 11611234467) (lf 136348368339064) (lf 1153043563551637572) (lf 11611234467)) (node (lf 12470404365078690807826) (lf 1116988373421981742) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2007219) (lf 9372026978707803340900) (lf 2007219) (lf 2007219))) (node (node (lf 1215997189231337478) (lf 94564442800133) (lf 855780690384781332) (lf 1215997189231337478)) (node (lf 11216124826914795094032) (lf 1144016570537721914) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12765696389844702937114) (lf 1144050656874578040) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1007707) (lf 124809065988116) (lf 1007707) (lf 1007707))) (node (node (lf 5972959257) (lf 117656804573238) (lf 792718200839471130) (lf 5972959257)) (node (lf 69823216672815) (lf 1144013272942362668) (lf 69823216672815) (lf 69823216672815)) (node (lf 66527500755017) (lf 102262903504954) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326229) (lf 1022431475628900388) (lf 3326229) (lf 3326229))) (node (node (lf 11208532131) (lf 1026938371845161046) (lf 1153018272770555942) (lf 11208532131)) (node (lf 7047028805) (lf 98967724064814) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 136347764326476) (lf 8389501005) (lf 8389501005)) (node (lf 3342663) (lf 1130525566220091472) (lf 3342663) (lf 3342663)))) (node (node (node (lf 335897) (lf 3473791) (lf 747675607495917582) (lf 335897)) (node (lf 90673421238059478307651596) (lf 1080958479173025836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232775720983) (lf 102266661765178) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712114405) (lf 1022395190134030348) (lf 16712114405) (lf 16712114405))) (node (node (lf 3288604689) (lf 95666571755566) (lf 140750239547412) (lf 3288604689)) (node (lf 8855234388183685070992) (lf 117658348388438) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332689952801) (lf 126450682921014) (lf 53332689952801) (lf 53332689952801)) (node (lf 115457101795695841518534718) (lf 1022439171270885398) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12550660251) (lf 102263507484730) (lf 1153012774809681952) (lf 12550660251)) (node (lf 2105535) (lf 8855274919476792344620) (lf 2105535) (lf 2105535)) (node (lf 136905372803301) (lf 1026922976333529146) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391779) (lf 140754334040102) (lf 3391779) (lf 3391779))) (node (node (lf 99517413531813) (lf 126452897726554) (lf 1153049059096592422) (lf 99517413531813)) (node (lf 6107537483) (lf 1116988373153005614) (lf 6107537483) (lf 6107537483)) (node (lf 1974511) (lf 9150621006130030886998) (lf 1974511) (lf 1974511)) (node (lf 3227993) (lf 6493893502061884063756) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 155659) (lf 3359079) (lf 7231862344203410636812) (lf 155659)) (node (lf 1035920284480454790) (lf 8926494816) (lf 1153049059767681072) (lf 1035920284480454790)) (node (lf 14966988943) (lf 8486466139891008454702) (lf 14966988943) (lf 14966988943)) (node (lf 141303419347153) (lf 1144040757645852762) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1138699) (lf 10604306522) (lf 936831191234035732) (lf 1138699)) (node (lf 25841409253391) (lf 12080889946) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116066455) (lf 1117010367412633686) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 1022408384407977998) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013723795) (lf 1144009971790233646) (lf 7674566193072293806102) (lf 12013723795)) (node (lf 16711590057) (lf 1080990365010231398) (lf 16711590057) (lf 16711590057)) (node (lf 130307766132933) (lf 125351037239350) (lf 130307766132933) (lf 130307766132933)) (node (lf 3416479) (lf 738678306463055904) (lf 3416479) (lf 3416479))) (node (node (lf 105014032031895) (lf 102263507877946) (lf 1153025968949411872) (lf 105014032031895)) (node (lf 11953832472922519257092) (lf 1026915279752085548) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909355) (lf 1144016568390221882) (lf 909355) (lf 909355)) (node (lf 3309873) (lf 118753900298300) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335435) (lf 3408241) (lf 1153043559793541132) (lf 1335435)) (node (lf 15637749925) (lf 1117019160351539302) (lf 140753058463804) (lf 15637749925)) (node (lf 62128917192777) (lf 8486529190285791756334) (lf 62128917192777) (lf 62128917192777)) (node (lf 958515) (lf 1117024657037197408) (lf 958515) (lf 958515))) (node (node (lf 7453250302387237781643) (lf 139648581017726) (lf 972865486348091412) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 136350046027830) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564384969) (lf 1035953270701211748) (lf 14564384969) (lf 14564384969)) (node (lf 141303956283609) (lf 124806381305876) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 118208171532435) (lf 131953476018288) (lf 8560226081394077073430) (lf 118208171532435)) (node (lf 1126004372998078618) (lf 783720901484331052) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 128108608413863) (lf 131949717749814) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326221) (lf 1130525562998865952) (lf 3326221) (lf 3326221))) (node (node (lf 158331889188880) (lf 136348368306252) (lf 7010510435711887654948) (lf 158331889188880)) (node (lf 14430036163) (lf 8855473077860397006892) (lf 14430036163) (lf 14430036163)) (node (lf 2056395) (lf 8322285644) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 1022435875822960708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3219847) (lf 5903651735997144842254) (lf 319495)) (node (lf 12550791339) (lf 139646903238780) (lf 1153049061244076102) (lf 12550791339)) (node (lf 14430134467) (lf 12080218166) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 9150666050922397696102) (lf 2023603) (lf 2023603))) (node (node (lf 11745239183) (lf 1035922479140667397) (lf 972874282441244692) (lf 11745239183)) (node (lf 11879702697) (lf 125354929586252) (lf 11879702697) (lf 11879702697)) (node (lf 53332690034775) (lf 102260621656118) (lf 53332690034775) (lf 53332690034775)) (node (lf 1711436586065756268) (lf 17181925396) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1319065) (lf 9060483126) (lf 1153035864151556122) (lf 1319065)) (node (lf 12819325087) (lf 94564040228908) (lf 12819325087) (lf 12819325087)) (node (lf 66527500738601) (lf 8486466146488078221370) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277079) (lf 140754334023716) (lf 3277079) (lf 3277079))) (node (node (lf 12013854883) (lf 1080981567373705302) (lf 7674701309857208188966) (lf 12013854883)) (node (lf 13490512069) (lf 1035926882019491886) (lf 13490512069) (lf 13490512069)) (node (lf 16175177901) (lf 1080981565830021206) (lf 16175177901) (lf 16175177901)) (node (lf 3490125) (lf 140754334384208) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1106053) (lf 94568603549701) (lf 7674638246268285353998) (lf 1106053)) (node (lf 97318390243469) (lf 98967724736558) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151174) (lf 1116994974249844794) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443547829) (lf 1022407284762116108) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805715087) (lf 95666571935790) (lf 140750642249748) (lf 10805715087)) (node (lf 12550840499) (lf 126454441230426) (lf 12550840499) (lf 12550840499)) (node (lf 1585320401457250336) (lf 139646433067062) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 9445881521099734106334) (lf 140754333909014) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 102815008776331) (lf 102263507599418) (lf 7305703374689027883040) (lf 102815008776331)) (node (lf 2105521) (lf 94564040409132) (lf 2105521) (lf 2105521)) (node (lf 136904835899561) (lf 102262903668794) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260709) (lf 1022424879364341808) (lf 3260709) (lf 3260709))) (node (node (lf 6641602578041397330052) (lf 136348502523994) (lf 936845484885508144) (lf 6641602578041397330052)) (node (lf 1663115) (lf 7896044228741662457902) (lf 1663115) (lf 1663115)) (node (lf 16040911023) (lf 9372026971011221946454) (lf 16040911023) (lf 16040911023)) (node (lf 3391835) (lf 738667307118788620) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548883) (lf 3539303) (lf 792710504258076684) (lf 548883)) (node (lf 2751782949) (lf 1035953267547095140) (lf 140750239547452) (lf 2751782949)) (node (lf 16040845455) (lf 9371909855430677545006) (lf 16040845455) (lf 16040845455)) (node (lf 141303419314353) (lf 136347764326490) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5033287691) (lf 125354929872996) (lf 720660604922314772) (lf 5033287691)) (node (lf 91277957880799342247591950) (lf 131953476223088) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 9076770979996205891734) (lf 125356405981274) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 1022425976594284558) (lf 2039929) (lf 2039929))) (node (node (lf 945853788618670227) (lf 12080218117) (lf 1153011674626949142) (lf 945853788618670227)) (node (lf 136351522816152) (lf 131951999549552) (lf 136351522816152) (lf 136351522816152)) (node (lf 128108474179749) (lf 8322285622) (lf 128108474179749) (lf 128108474179749)) (node (lf 3383707) (lf 87967574491168) (lf 3383707) (lf 3383707))) (node (node (lf 122608365592731) (lf 1144016568994218042) (lf 7674737335355692335136) (lf 122608365592731)) (node (lf 13490495683) (lf 94566322225196) (lf 13490495683) (lf 13490495683)) (node (lf 109412288176133264657432618) (lf 117656066375756) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3522871) (lf 127558583386172) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597603) (lf 3359091) (lf 747675606019375118) (lf 1597603)) (node (lf 1400875) (lf 126452897906790) (lf 8191291221909447508030) (lf 1400875)) (node (lf 16174948553) (lf 9371972905825460846638) (lf 16174948553) (lf 16174948553)) (node (lf 811091) (lf 1144050653250650208) (lf 811091) (lf 811091))) (node (node (lf 9887797121270329483268) (lf 94566925910060) (lf 936838887815544852) (lf 9887797121270329483268)) (node (lf 26941189365777) (lf 963872585442574394) (lf 26941189365777) (lf 26941189365777)) (node (lf 136903762043033) (lf 1144039661758300260) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712114393) (lf 138001460477972) (lf 16712114393) (lf 16712114393))) (node (node (lf 963857191877664902) (lf 12080685180) (lf 1153043560464629782) (lf 963857191877664902)) (node (lf 68723570860077) (lf 963869287847215148) (lf 68723570860077) (lf 68723570860077)) (node (lf 8781695141208057757862) (lf 139646433460278) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260687) (lf 140754333990944) (lf 3260687) (lf 3260687))) (node (node (lf 1297089471455625232) (lf 9060712524) (lf 140748494700580) (lf 1297089471455625232)) (node (lf 8486466154191170060422) (lf 9150666019036560490540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 1117018059967332428) (lf 1941613) (lf 1941613)) (node (lf 3195205) (lf 1022435875957178438) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1368199) (lf 3441021) (lf 720654009731645454) (lf 1368199)) (node (lf 1417261) (lf 94568603631660) (lf 8560289168072744091736) (lf 1417261)) (node (lf 1728709) (lf 126455917625398) (lf 1728709) (lf 1728709)) (node (lf 1859795) (lf 9372063008604333998182) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 1116987274514333740) (lf 114354578489364) (lf 1187857)) (node (lf 132503030849681) (lf 10604216396) (lf 132503030849681) (lf 132503030849681)) (node (lf 1576329145255452758) (lf 1080966172666970166) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 14020088513050675347516) (lf 1022413882503069718) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 50031738707987) (lf 131950455947318) (lf 6125057710773940551712) (lf 50031738707987)) (node (lf 17114325151) (lf 1080958476085542956) (lf 17114325151) (lf 17114325151)) (node (lf 108807751488355205487591464) (lf 9371909862027747311674) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244315) (lf 1022424878693253158) (lf 3244315) (lf 3244315))) (node (node (lf 55528357404707) (lf 1144031961552699397) (lf 1153025969352065062) (lf 55528357404707)) (node (lf 14027399365) (lf 1144013273076580398) (lf 14027399365) (lf 14027399365)) (node (lf 7584211047) (lf 1080981565830070358) (lf 7584211047) (lf 7584211047)) (node (lf 3342673) (lf 140752723837016) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646727) (lf 12080889989) (lf 1153025967741452302) (lf 1646727)) (node (lf 1062946280693907620) (lf 963865988372807726) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610110882003) (lf 12080332876) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147495) (lf 124803965485068) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 963865986829303854) (lf 140750776483860) (lf 11879456909)) (node (lf 12550824083) (lf 139648580960346) (lf 12550824083) (lf 12550824083)) (node (lf 811075) (lf 1035945568885194806) (lf 811075) (lf 811075)) (node (lf 9408965512754617893054) (lf 1022413882771505178) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269901) (lf 102263641866298) (lf 8560081971703559094304) (lf 1269901)) (node (lf 1597507) (lf 1080958476085723180) (lf 1597507) (lf 1597507)) (node (lf 9150666052579048063144) (lf 9150611983537613340730) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260711) (lf 1022439173015715888) (lf 3260711) (lf 3260711))) (node (node (lf 8412526040113757855876) (lf 9060712538) (lf 140749300006960) (lf 8412526040113757855876)) (node (lf 12249124497688531386436) (lf 8486340039101441851438) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1974385) (lf 125351037239386) (lf 1974385) (lf 1974385)) (node (lf 3539291) (lf 972854491231715340) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3260777) (lf 1153025967607234572) (lf 1204357)) (node (lf 7046766629) (lf 1117018060974129252) (lf 140750776483900) (lf 7046766629)) (node (lf 1071978771065159822) (lf 1080959575597465646) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9445818464107210014896) (lf 1080989262411497568) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10403029131) (lf 131951999623280) (lf 140747823333396) (lf 10403029131)) (node (lf 105015240155303) (lf 102265185058870) (lf 105015240155303) (lf 105015240155303)) (node (lf 53332287348809) (lf 12080611418) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872496543863466164312) (lf 140752723230734) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 151734215417860) (lf 12080332805) (lf 1153018271696814102) (lf 151734215417860)) (node (lf 34638576115739) (lf 139648580960380) (lf 34638576115739) (lf 34638576115739)) (node (lf 9003056068993060733092) (lf 1117018059967332406) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260681) (lf 1130507970812559392) (lf 3260681) (lf 3260681))) (node (node (lf 122608365592719) (lf 125351037075461) (lf 7969930276531855818784) (lf 122608365592719)) (node (lf 1630279) (lf 1116987273641721900) (lf 1630279) (lf 1630279)) (node (lf 1941707) (lf 126450683035724) (lf 1941707) (lf 1941707)) (node (lf 3473723) (lf 1022424880303865918) (lf 3473723) (lf 3473723)))) (node (node (node (lf 303109) (lf 3506547) (lf 1044913185855012878) (lf 303109)) (node (lf 3959808043) (lf 131950321827952) (lf 1153040264614051902) (lf 3959808043)) (node (lf 6107619411) (lf 9371981913024715604014) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 1035953266943115364) (lf 2023669) (lf 2023669))) (node (node (lf 774698310208405636) (lf 963864887183458348) (lf 999890383049900052) (lf 774698310208405636)) (node (lf 62125695672361) (lf 1035930179480633402) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232909905947) (lf 1117024661063794800) (lf 52232909905947) (lf 52232909905947)) (node (lf 16712016089) (lf 124807857881108) (lf 16712016089) (lf 16712016089))) (node (node (lf 2214797335) (lf 102263507337270) (lf 8560009910810986151962) (lf 2214797335)) (node (lf 1564735) (lf 1035926881885274156) (lf 1564735) (lf 1564735)) (node (lf 62129454243941) (lf 1026922976333365306) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195157) (lf 124805576097828) (lf 3195157) (lf 3195157))) (node (node (lf 1319057) (lf 117656804606038) (lf 1153040262869221412) (lf 1319057)) (node (lf 5973286983) (lf 9372062976718496792620) (lf 5973286983) (lf 5973286983)) (node (lf 7584194605) (lf 1144040757645852748) (lf 7584194605) (lf 7584194605)) (node (lf 3211591) (lf 140754334302278) (lf 3211591) (lf 3211591)))) (node (node (node (lf 204807) (lf 3359103) (lf 7969714093854136991758) (lf 204807)) (node (lf 33538393350157) (lf 94568603926572) (lf 33538393350157) (lf 33538393350157)) (node (lf 2007237) (lf 139650057355318) (lf 2007237) (lf 2007237)) (node (lf 2007157) (lf 1144046255204171888) (lf 2007157) (lf 2007157))) (node (node (lf 5435957263) (lf 94567060701228) (lf 936853181466918932) (lf 5435957263)) (node (lf 16174686381) (lf 1026938373388664918) (lf 16174686381) (lf 16174686381)) (node (lf 17114587295) (lf 117653516156982) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544902529118) (lf 1022424877619511318) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1270064576834265106) (lf 8321941511) (lf 7010510433512864399392) (lf 1270064576834265106)) (node (lf 140200551768223) (lf 837764093791649836) (lf 140200551768223) (lf 140200551768223)) (node (lf 136905372803303) (lf 1080966172667232314) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244321) (lf 1022439172344627238) (lf 3244321) (lf 3244321))) (node (node (lf 10773348923200854310916) (lf 9060483162) (lf 8191327237512327004198) (lf 10773348923200854310916)) (node (lf 15638077641) (lf 95663954509870) (lf 15638077641) (lf 15638077641)) (node (lf 7449927727) (lf 8486529212276024311894) (lf 7449927727) (lf 7449927727)) (node (lf 3408215) (lf 140754334498910) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1646725) (lf 102265185673274) (lf 1153040261392826382) (lf 1646725)) (node (lf 1062946280693858444) (lf 1080959578684653614) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110881943) (lf 131953475846220) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800663) (lf 1022435872064864268) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027202705) (lf 1026916381478387758) (lf 1044953867785797652) (lf 14027202705)) (node (lf 134152566751396) (lf 136350046027872) (lf 134152566751396) (lf 134152566751396)) (node (lf 1859779) (lf 1144031961552699446) (lf 1859779) (lf 1859779)) (node (lf 17249018097) (lf 1022425977399590938) (lf 17249018097) (lf 17249018097))) (node (node (lf 88521357615247) (lf 1035930177937129530) (lf 972865486348320800) (lf 88521357615247)) (node (lf 97322144410151951708749891) (lf 963864884297777196) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9150666052578913616040) (lf 9150620990736868098106) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457325) (lf 104460248924220) (lf 3457325) (lf 3457325))) (node (node (lf 56628540137507) (lf 125353386082400) (lf 1153029268558086192) (lf 56628540137507)) (node (lf 12249124497688531337228) (lf 9371783754641110941742) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13577312605488510992432) (lf 139646433230938) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3408225) (lf 7674521151578461880332) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p37089 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d4c663849918de4d546625361a6a6331c9b085d90d8a4b94370536189324bac637535f876a14ca9aec85f0f324d6e36286e10c6a0c829a9d35319394d669468850a6a732a49a98c80a6af0d5c54c53538e2231bc662935510a221843f683e726a54d5636485b70d9e1b543328337196617445a153538d9216742cc8a9906ae4d4464784dd0d221bda9a8c43f099e130a388c711269f137c54c530b8cfa177436f52ed900a4c2a3f7c5f50b691266411849906622f4a24cc49915311c3e1ed808c893332743888499087e136c647449989324bb42f086c518b61a0437388630e1e1fbc26183e719014d360ad875b0ea721343a9534b8ec24d26966806ca68f176499b53458c9e0cb29a1c5d90dbd4d064128596a67f1794377533d8bd20aaa99dc6910ddd214e3878852a5f31b1c1f385c725f11c5e38b88510da10cc6366824f069a0cc299cc0d3083d4cde363880526161fb436f87170c522144367533590c21fb2985c6c7098e13142c6930a8dcb1b1437253338bce1872998c5e50de91c463888a98a65f1a0437148058d86217c43187170e1e21443f7932e8e271c4c402532f898e13142c2862d0d9d4cae0868138a60f176434086de8e231c440b386cd260d1c460b3824f17a6327436384992656331c2f08c5b0d020d1c37388650e221e4c1a7824f17a64cac6638c5b068e1a04366832f05d206ec0d2932d82420c12995c5a90d9a0d7497f864f065d4c662e493190dbd4ca6225844d00714bfe366835d0ded0cce3668332893312646638ca909a2327224cd2ff0b521b3464e8351099a1bdc3488c8f099e32a2249c4990c9a124a993c5e10d8a1a041a386e0a5ff2a640b392ff264b1b3419853238bce16d2990c3ef07da00e298fc6c50d9e1e1c98ec6c50cfa1774370531b89fa17b41da86930a754c663c386d4a62f08a4111851ca62b13f4280820ca62749ac36f482382ce2a62410c7171042165a3c0c597052a208c42a8780a6230b541ba47f58e261fd2987c8550fdd498e93187eea61b204c432530b8c661b7a984c4ff0a0200e2983c34f06614c1642c87cd906a1f32981c5ff2603214c42a882ea5ff0d3c54c52fda4c220b297dc3e70d8a4be6431870f0fde217c38b88510d9e18b426152f78d8a1b8297ac5d104ed4bce069824f06b20aba978c24f055d4bbe5e992ed868e316a975c34318b51e1e969885e8e2b1c543c347838f06204e4248812a5d308e415c8294a4d349a42cb52e7884a1802972c68118b54b8e2cb87f325c320d441252df85be09da96ec2eb06414b6e11f82eb06511b7e36286dea5b310942fe52d789860fec3f688610f914b563f692d390c22142968c8350f094b3e10585ef041d4b36415871ea597011411181c703e504660a18107023206cc0b0c73f109e1d720afc161001e057a964c0e1035d4b1e177832ca58b193c32d849088ef11dc23e865ca5834b048cc83bd233d4b0e96191a50796467a961c3cd07924682960c3bf0792465a95fc52f07aa4aba95ec1c703e14aee112822304ed4ae695c91930786468295cc3cb078e464295bc15307c24ac28b2c01300020e3a8abd15722ca085c8ac51578436087c8ab52b5843208848b252b3808609cc05f52af80ae4aba958c057044e0232957c20f006e0eda956c05907aa0232955d1ad0bf6468a954c36706c645e2858d0b50dda42c2953c4fd0d961a3c32e516b86ce0dbc8b552a587be1aec30a857ca5470d941b6837123f91dae427876aa537015c94d529d84464a72950c011000207642e281dca53f0d941b891d6a53b015c0e3820ea537083c010808ca533015c11282108f7b21343de52978d961a2494ac5f306aa1bc2949c313062a023236bc3df0119164e94986d710a21c5c3cc88370642164c31e52938b06161c31e8321107621243ce5291869e28b2947c5f508454a364308798a5131b141758681065249f43705287a50213aa93fc8610ff9498e38788629c770ebc01c4a2d8d9a49d22bbcb0f1ca615dc42887170f321fb442f92628aef15dc7288e530d8a32e4516927f1c761704367527f8ce213ec2e881ed0a4214741cd823524fd28b63308a2ca50b0bbc17f527fa4fe15f2939c6cd02ce0d3c93a4577975e15dc728525f89f6146a2bbc5770e2e214472986c524bd15de5878e530d8a1e643f6885f1ca24a1494381bb0aee35f411d833725120d1419f8c3925160554939863b064d15de36286cd0aee0d3c0b3832ea4c7382494392630d023492939c155098a3822931c6c50dbe1634371833f098649cc21f8d7d24c63792942c6c5099a382426d8de50cfe10fc942528b81a6069a944c6c5064218d4371928789a23822942c6df0b1a130a941c3d90d814a0693087fca4ff0c3465c527d90c61e6e42a879aa4f71b34196527987b615f293bc6c50fda1fbc38b870f10a2218c36785810dbd49d61248330a4e71b3436286df0aee16342f084c7187205541278334a4e314f434d526f8d8a1b8c431870f0fde0f9c2e5926d0c6e130a936c6c50bc208e4370926b8b2e218c934c8551045499e1758326a4cb0bd410752638c76136c2f08c3901a6163c2c59263065205540dd8353034d498e1a18d24a4c3218442f525f8b921b3c3308cb9145b0c3472745779a4a1a0417a8a2d0dc61b7c19f83470baa2c3c61c824f01a60acc1578225041d15d62ba808b0aed) (ReplayFast.packedGroup 6 0x249a9d2c5cf27494c5602b9314a52f1bec94b501384be096c80947038e06006a054c0d5014e02a42da53cfa3ce17ec8ee53cd8402150c8f34387876e13fc1c3865c815f197408b80aea79716b412a82530cba4f26227845100714f1e8c2922509d248aa057c5ad0b5602bc98453c58bba14a29e1c6430c961b029e0c05300ae0ab29dfc6c70d92358a9dec6670ace1b029dccb0109a22bd29dac6c70d8a386a9afc68d0bce13f42af935ea767016424953a38a0216b40f9827885c30b843355283a0ee0a248eb451b8cce4a0c28d53818bc2177461e526580620fbc9c051cd889211824f1c3ef01a202ba48ac3d307b20e2245ac075005207ca335c5e713c50cb6320807d00de4e8c3358f670abe0cb445a830d239922d618688b48e2f1b0c38b48b58c8219ac9d18047124e22d4492807900fa01ec7b3855f00fe4a6c03782d50bd20cb494b926505624ecc49d8913068624529d9c0d310fd499633285c91ece157c94b833f06a6499443f49158b92199448a9265847624ec49585dd202922d633593a511690cb616a85e9049e0d341559265065919ae186866aa74322dc459834111714b4e27a85df0d0a4b4a3c2c8d1116e22cc45c84f50bbe1a14100823f274119ae32093a30cd6011c49391cd0f0a4edc4718925122a24ec2e091af8cca08fc40ac345235d1e169d186410cd647343618047124e01bc010807d067e244c10593b311c6249448a892b09e608fc175832104021a142ef879f106a1e1440a85e7052a4ed429452d3840214a28e6c043008a4ea49b48914a35f178480ac6c325a519ae335806f00fa008410593b3008a010c9dc8047124e4ef49db8913239a22d4471893b12560d1c10091af04c240528e6c06f00fa00841058043008a011c9df893b0d02238c492892b0bc208e41a384f3040247348d790150a0a097429487838f060a529dfc8b311c223441a391c9840247229dec34f10ed4eee33285c10da31b0c36853b389fa4eca9dcc2df049209e29dbc68927314ed629e82b50c3d1dfe41a877e8cd7011433592848da71b0c36953b38abe1a2c9b753b18bc6187a9aec43f09aa1312969c6d125a64d729d7c4d50dbd1e66021801f003a05c40bd47178e2e1e6223cc4790cb94eb617c865ca7571b2411f834106414ea616f827ea74f011494253a580860114166824504f14e8e1868936a74314a49b98320a73f16a4311539da5a21e7a9cdc2171ec14e2e9c5806ca733179437853978bce187a9b7c5e30a694d9e26e933e8fdb1fb443087fd09d53d9e2f482d50c3d249e27d86670ace146a406c4b109211f9e41a880c8c831f9c02389270ca6190435f84608e63012c426873101851d963b284348e3b210438e806c8ecb1f5c0d887af0ec931a69b3806c8fcf31a449385730b4a3d9c311936f0bee1afc3f353959016212442b47e79f9e03ec79b80e90d2e3f641e4814709d210d43e988410fce12b29c9c14b01190a7e14f820ca7231f8c3a4c84d0e914e3e9a987f281f7053c07d483990aa20e431e4f67924e31a421c86bf0c323d9c949471f8e3e01b29bbd3770e993d9e7ec8f7d0ca619242d885a500aa014c02b80591dde3a847b382ad1f7e125c144846911ed4e363f2873f909e1cfa9c5c7270e354e263f38841270f1d7c0dc47398f1e1fec39c5385820a04929c1c14d02614e061db8422a6ff0d1c5fe4f4f99b63d3c69b479390921e4a41dc849107618f29bec8410fcd4dee3ad9379909a1cc29bbc8410ebd4dd633e85dd092e1254266839f0dce4c342935373a6a61e7a9b8c3411a6d4dbe2d785a512591c9e427872681f703ec0464fe386863d3e1a28be8925b014c02c841c924f249c63485a50c3e18744968045008e3f8c7a785051f694da619b88b4925b03fc324823126d219442d2808d2562016429a830d125a4db67f18f670a4a3efa493cc690ca216943208315124e159c30f861d0a36147411880ff008e02340148231061a0b7c0f7492798d2169449382310ae6187a634c6490b4a19042b8861d07ba1b02493c3150b621b347ce830d124e31a29b5c0fd0119249e4938cb5124a0cdc0469345167a02f413d53698c9219040a986c093c710e431149e193c62784046471f8e3e046c4158742a59b01b496687e8a6cf1c7442087d28edb21043b65357944e28a4046535581e602329a7c15301194d1617282e301194b962f482aea4eb059c93a47a38f461ec43fb527f8d961a3c2f586f08c231b241a1932e8c1f13bc93f87ec893318446378499198e183c2d0859d0b320d44970d3450de11f8642487e08c231844662485f82a608c407f808c8dc31ec43d146118dc218449a78cc68c231b8426686111686173c65f85d925ca1b7c970885e8dc318445a19357198e4d54428886110be4b94370536585960aaa370c5cf197e176436492eb0dc14d8e16582aea6af183c2ce859926ae1bd29b0c79526a720d440a46118c224b86430885126a94b762cb92e10f3d2096364834325b9184654c879904760cdc364860f0b3a16644128cc709be1bd419f8610904b4bac11d83370f321b24308c32105d6316a307c5b70b42167c2cc9353198e1b1424c8c6f193a4d8465f860f0c22173c2e68c811686331465983e7047613cc9aa885910a220d4430882510be165c2f08bd325ca2a64069841f055e133419f86e2a6c34d8442f886110a2)) (q (ReplayFast.packedGroup 6 0x51daa46c2cb06e9522e1c583fca9131a0433d8e5ca7cf171c9f35277a4ee4bb2a43c1ed0a3952162e48b76a61b4c349695361a6c20c0aa41c4f50d0a20eaa40c2ef065d51fe40286e2a8fb1654263547b8ce21182a3cc255264951de12792c6a8eb0914165827aa8e704e4995810f065d51c63d98850a8df18dc3fd534ba69606baa36c71d0e6951ae10091d6a8d31a24a33c5f10de1519633093d8a8c716cc13d5461829a04daa2fc2270421517696a84c6a8b717c437b5459810210eaa2bc149026151561aa86f6a8a71cfc38c545183da1744290544f86a250faa26c49d0d39512e124927aa8930bbc32e4c6998d210caa23c7f510d21b8aa22c6750cc250caa21c86310a61b3aa20c5c10cca1b3aa1fc249258d50f6129943b84aa4ca2a1cc1e104ed50863459420a86f1a3c2f586eea86b0d349f25433a4ee130c2c2858d0d9e1e1c36f54318ffe1ff44299261285f1b3ca16c5810dbd50ae93084c32853163436f54278fce1422a10c55d0a6614e42cc85ef262e508410554258f0e1b42a11c5ef0a6550860e3851ca83f17ac34783d307c214caa0ec5eb0d1e14ec299941b845215faa0cd07b20fe11a4826541784a2032415754158262125aa09c2290415504642d86cea81f4c3c261540d871e1eec036540b8cc61422a04c0a90839501e34c94059016210aa01d1a7233a11a488a451b8ada146a31ec7f50c79500605280d4a7ff214c42253fd821a4fee0a581308af308d42bc53f98cc64fde2a0869aa7eb092419953f3846a15f29f8c7eb0fe11e3e15782b1049a083a38dc78f0e354fbe9f384c6a7db166492f53eb8e361e3c16353e9a25611a491f53e7a5aa1b429f2c24f24f54f8e3828732a7c31d2438653df8cda497a167c2d3059e02329eec3e710654f6e1aa85f30de94f662e386cea7af1a4494a53d58cc24f4e2e393c527a34b5436753c5887e4ea61f384c2a7471a4426c92daa70b08cc2bc42d985ba0b640465375821a04c29b3c3e7098d4d7638d878f05914d462e3931ea683128434c532f847e0ca298cc2330af94bee34492da8837169c20d52e9a3c2149492552e187020eda96dc5f10ddd4b5e9348810a5530a3c3fd52898a821a62933c7030e191e169d08784a4cb1b149ba516b8d8e4b5a430c6c32631164e36185928153014c054485589f64e8a427c02524c9146e27d851a909b1b2c97048498b764bea423c3432511210627a93c4907f01349c2483d8d964d9a41bc5cf27510a7e02b829e81f708c407d48358d8a4d72419c6c726a120ae2ed92e890530d0496d48278d8a4cba40fc37122d520761b292a8864b1b24192450989e61422293c4f50a4d077e01f81de83b700fc0ed41dd807e07720ecc03f03b10e460208390871f01041c7439380820e4a059c03b016502d601d80b4816f00ec05b4127809a049a092c04d024904a602681288247013409140c580960312061c04b0185031e02580c6840b013c1024203809e080a08fc03d023d0e560208394840f013c103411d807a047208dc03d0235203e3649266874701441d143a580a20e921d0c05107410e9e02883a68dc71b14371452989ea14a20e2c8550389202642a88088f6721843d9480b90c2203a384c82b0e111ee641587b88eef20ac3bb476f90561dba395c82b0e55201e415881e8f1b20ac3c6473790561cda3eac82b0fa91f0e41587c28e0f210438347c1908220723bac8410ee91d36420874c8e8321043a047b190821f023cbc7b10f2d1f3e40387ce8ff720d49a047f9906a20ca1bfc84906fd1c8642487208fd7212442347af9092202a223c7af088d1eee3d787ba8fbb1ebc3f547d78f5e1f5a3e3c7af0f8d1eae3fd87aa8f1f1fec3c747798ff61de23b8c7fb0ee11c1642787048f6f213c3db47a7909e1e9a3aac84f0ea91c8e42687228e07213438147db909a1fe23d6c84d0f591dce42687728c7b20fc31e47d9907a18f23d9c8370c79165e41485968ed3209c2cb44478fba111a3b3c7db088d1c8e3ec844686ff1ecc1bf41c58ece0712390c769038901b6391806c8e371c8403647198e3601b2386c71900d9006e386801a8e131c2400d470b8e16006a383c70700351c16382801a86431b2419043298d920ca2191c6c906450c9e36483268d9f1b0c36746d58d861b52373c6c50dcd131e36384c689971b1c26544c38d8e130a262c6c70989132636384c88a1713cc285450d89e61432170c5cf05c1245627f8914a70701549c153b78d964eda9ccc6cb27314dbe27e936ea4eb1b3493a53318d964cc299fc6cb267d4cee365933aa59f015c967531789f64c5a979c5f525e54cae02a932aa58f1b3496352bd84464af295fc229257d4ace07c92b2a54b08d495252958d964a52105c0570415083602b820c841f015c107421380ae084a1dbc059076d1bce36586f28de31b2c37846f58d961bd2377c6cb0ddd1bde36586f68423015c10841f1808a07c219ac6cd0669074e28081d2871313fc1c4453b89fa14ea099c055026504d602a81348273015409c413780aa04da06ac05301a902fe02180be82630154098451d89f6147228fc4fb0a3d14e627e85388a6f13f429b453589fa14d2299c4fd0a6507be02281ee83ef01140fb41f3808a07ca0fac04503e90e76023839c865f1b34197452189f614829dfc6c3277d4ed636193b4916b011445a49278b9a) (q (ReplayFast.packedGroup 6 0x7cab01cfb91fa211a47735601859a187aafec5d90cea4bdaa43c66f290d353626a84d11a9957d66a584d31ab114c6026853120994b3696684a8ab3716642d082aea55f1f0c3f445319d423a7c028804f20f641a4957852f0a6257f4afa86c10906566aafad5f5009e560c83455ff839e0be2afcc5d124bd4abe027906900a241ec7508e9f2bf2083c01981cf2bfa12249578134abfb013c83495f50cd2560aafdc14d090604d2afcc04f044e41a2afac04f20d2014483d8ea11d3e19c4afa8489039e57cc028907b076a57d60a595f4abef549c3f255f5abee19c4027906900a241ec7508e9f2be957de028907b07a60f3c044867108c211242268134abeb04d401a95970a620eda244c489091e1972957c089010e4abaaf9c227041d57c60e381eeabdf0a448e15507887e541a965c1f3259608bc29a55ed85ea094c93d54138a76504c29955eb8a4208bc92f55ad8cc656b2af1c6892bc51ac607e80ff06e91a9e35386b10cb9184e07794008c17184c30585b4abd31bf41a89330abcf0b7c30f55e58d024bdaa51c6932945530627e8693089253029f3c67f087e50ca313d3e72789189631385990c494b5696a84c8abc70d44af0c6fb0de14bfe2f884df25fd577e33c84a127ff1b3c9ff8698abbb149c34c839f093a1242aedc3b5297e574424d853b270608a4aecc0330415575e0a58136abab202c42855d390b21fe42fe55d1876a1a4c24853af8cfe4eba9c3c71d270d573e2e8827aab9b14f42fe55cb8a961a62a91c2470496548aae4c6e110d64bdaae3c0e3058602cc3938788a80b1a64a028526ab8b0bcc17f55c3a5ee163c19055c18d2614caadfc5e5267553bea7792f6ab7b08bc0fb55bb87b60e72adcc7f510b61b52adbc5d90b7a10a42fe55b5838e082aa1dc65b2b1a50ec19955b38a2e118297ac1ed25e956c6a858864ab5f202434d55ad8a961422404c8091089509ea13884aab57498497b48498bb2134442486deab5309fc13d81e1049600e297ed2fd0dbd521e2e89486a9471b34a5155a78aee389aad2d2d30402205c3cb8306ab4715cc196808cab4310ec0798422ab3f043c088959d8d661aa432e42038522080aacdc14b0d6e1ab4accc1352b2f0444087865cab2b0e84ac9c7c70e75564606f80b50e521ec41d0558fab021c32ac6c2f504a60ccaac5c3bb06f2046caac838eab131494102558783c656162e8851cab07052c11383168ef7149410283a70f8e1deaac0c749024555fe287839caafb14ac24083b6aaf7038401d804d020a1c7aabcc14f01de1c3a306c3df0876181630686050b6955de0dc95758eba55ce39f811eaae301ac033806327134e24254556f8d7e0f842bd85212adb1afcaaa85cd0af51d46337852088431f1c3a8441b88361082ab5c5eb0ded55a62749258aacf0e3c397c7bb0e5d55962be9563810e12f2ab0c4530cb9557e07f843aa5d3020425e525ba5d2496a00ac123002a080aaaed5590235556e2f9835f0de955663dd8746aaaf054425e55558d7e15f2aa9c0950e61545e2dd9516aaa30f0438e554f8b3e16cc13b554d846a0f8435f857eaa9705140828469024d552625e86690d16197222ac45508ba1972aa3c13d020a551608d9543aa7a030aaa0c2f3062d54fe076950caa7b1d0439a553b82261972a9cc105023554de08294deaa6b1aa42bd869309791c9605987310e49145628a81f2aa67145c2bf472d80d2019403581d90ee21d1439695318236003c059552b80d2019400880152a5554be295857aaa5b1ca4059552b8166535408d5529820e046aa93c73f0235547e048951eaa4b1c9c39954df8236537c092552385e600e2a90c0910189547e06187330e4e02d2a8ec093016605743a98724a6b71b24a8e87fb0f3e219c9ad551d8c6218e4a8dd2f729e749f419053c9a79253cc2488e3b825e38eaa8cc22b03e5545e98186cea9bb4c84a6e55158ce20bfca89c22d03e15446268947eaa1f04fca7d81090e6a1d34092470f808e1c3a75ec03d00823af2a86c09d017d542e3f5869aaa131354a2255078cf21284267846ea443489c91084e722fd5416338932908c137de26984d51bed540e2c092f6aa031ecc42154ff8d0e0bac2c946358c6a0c82a7ec0dd01b645c2a7dc095018553e607480df20a953de1e48fc8a9eb3edc7ae85251fa953ce9e48494a9e3193c32d8494a5c30f3c97054ef8fd62192a76c1c303b153ae13781f0a9d31a04a4d54e7a50213baa72c5c90da9538e0a48136a9c3046ca6fc73f0e9553762f685b4a9b7178437354d98cc21b4aa6bc351065e4c9432785a90de153563958742a9a34d24a6854d38cea1b8aa68c7e909554f2e9e5927aa99f19fc37154cd821a04caa65c6330b1a130aa64c86910b61b943718581298f18a436754c587161274a3d54c38cea526aa60c6710cb952fe2f68693076a14caa5ec3e10afd52ee2ca8328a973178437254b78a7a142aa5ac677107551f6a3e8326a967161c36854b1848a09eaa57c245055d52b607080b6a90b171ca4254ab8b8217245d354a98be60d6c37b54a783da0bfaa52c175214d528e17793cb258d52862f5853aa93f17c437a549da64216d2a4dc6cf0f0e1b8aa4cc66f24bd508633394208b23164426154978b8e36aaa4ac6fb0de71a243795493813a00e2a2ac5f328a952462e486cea91f1a2c29d5477869a) (ReplayFast.packedGroup 6 0x4314a9c911b028654bcb6b8103005a009c00f80331ed63db4aa496c123de0f7c046812b2e1e1c7c07080db202e41ac95980d5080a17d42da826d017d5c3e028804f23da5bac8e156c1aa72446c86280e92e0647c40a683e12d815c0e074814302065c0aaa4d0c5028654bc08180850102035caa491ef2d8247c4b81c4e92ccd5b0686295392236050ca9796d702063dac7b6959f0e3e12f4028848323d9552606b81432dae040c079906b00961c7aa97d5392236043c08880351ed63db41dc970323da54bc8f583c523e20534aa2c4832a920edaa9cd0c51ed63db4a9c91ed2a5e47acb6083c523e2007c081970f078647bc032813d01e603e4835901701225512b88c15101fa5a72b87c15325595b06a9c91ed2d824312b86c0d70e3d5b0609e804d2dae040cb60871e81eb020407a80fd202e0fd48f756c1803e035c956814f22d203a4aa0c0db2d8154160168027003e00cca82552f87aa00b4013801f0066145c99481f305e619c432e86ab2a5d54e686280352e0655048f8953923d65a1e1ed9686ae1703948f75539827a0de4b829538ae130e4cb8087b4ae0b11a439e97018f7a0e82aa0d703218a00cc1f0954123d65c1cb82970103e55c1e013801f01ae4d3ab82c50306f204f4026803d2dae01b43dd8392ae070efc1dd91f12a8247aab57c0e901b65abc8f7442188420e92b80c2f307c200b4013801f00663dac7b693292b3a5b94a60857aadff1cfcb7ec13d2a715bee3a787c307415be627481b6adef054407a56f582ee045aafbc033048a082aa86d50d23e156ceb7781f30a2a56ca255d5f7095555061ed8f6d02a61afcb72845d2dde550417f94c12de7145c2bd56f18f720e4ab77c1530d7e0c5ab3bc3a52cee0e4a967c20f259e14cab76c6bb23ed5bae297820eadd30de41d056e787aa0edab72c1532dc70f8425e56e1836e45a2b6fc1ef2bf207caac0d581035d5b762318465026e06148f956db8d6e565ab6cd5270f7d5b5e86281032dae5b0eb619168adaf019c03196b0adab0444019959705fa1452b69c20f23855b463a9815cad9f03941fa80b482fb05f409856cd812602d2b55c1432d555b2e34884d928b55b261de83a0ad8f08d404656c588b247aaa86d50d2d870dc48fb5651827a5384b2856c1a3de5afe205906aaa3f0364a8f56bd82a206ec09b56bb81b20fd4a8f56b98122036406156b581220364aa356b38ace5a8e2e6861eaa1b45a4a8690c52d465accb5a911b2d6f0414b5856b5829a04d2b59d1692a1a4314b5181032d63046cb54c73f0eba06baa86c45923d64314229845b1ed63db406b806501c203a406d901723de41ac021817707ba10ec029809d2a1a451c2f385cf2d1a103c202840b0e7a1d0c8f985b523da0e243de87b904da091c12283792d5246cc01c80d50726446c09585052b2e12f435491f4ad5f103c83553b78df24edab56c75d03715aae0829666ad53102c8f6837908da0e82b53c22f25595a9620591ecad47050c86248af916222bc04656a188da59a2b4fc3dd097955460289550ad3b007c013808cad37072c17c401d803a009404642fd85fa0bec32e54cd83225332a98c7272a615a66026934aad2f0e0c1ce56958d1a1a2c1db540d80a20de4a06569385f607cab48c2350af55a3e2f68534ad1b050ca94568b8142028c2da54cd88fe5332b44c03d03721d743af873f0e3a002408d56878a2e0e72b42c291018957c611195f0ad071d7c0d7471f807a1c7ab40c03d028a0f2438f567f86f214941d1567d83265002a66c14d299903d602180f5011959ee20284110b6959e61ee843a871f0eec1bc83a1071e59de3db87be854b1984368429d853a0a942da56758e7a046ab39c191299959c62348124aa670f6ca99538d820e121e0a2811b271a12a2099c487022204cab37c10d270559b610b81c303b959ae22484b10cd21182b34c13d2a6d00163e19349000a0e82b33c1b102c2046a36bc0ff0dad599602083c52691598e04a80c4acc33ab42928ebeacbf11a4775565d9faa13947ed550f814a4c22781c46901b6543a780cf0309d23c02b2dc055021a4c240b281309d33036c74c56598bf63c92b2bcea7028a3ca2b2ac3f501ca02dab29c17702f23bc2b28c1050245593e1ee955e9b7b14fc6de564d89f613f4b25ccaf1966150c658563f822e4c22b1ed63d1f620f0c7e4539bac7e4e6c7a546178c2e15d2b24c14702863b1ab23c5ad09fa140495d820eac8b03b404e80d4ac870384b20c0930165546627d85012a31589eb138cbaac7f087c10d8f38ac7b0f2c1e38facac7755cc38c563981c203a473e56378e3a1c6439495318e7e54c2b1ac0db2c671c7439a80c2ac631d0c08d562f8b4616ac20c562d9f9213a47ea560fac1e3de410c8f60ac1f088410d8f509fa30f4cb074fc59fa23f042728fc49fa313a42738fd0ac573b1c2748ec0ac531d3c0925391824a4e4425456278a7e32fab12c0d926915606ac0875aac0b13ec2809604ac47588c70e854b1c4d588e2a085431c3d58862828f20ac3f04fc092561d80a20134770535d81ce4d72b0dc64b0cae125c2038494ac330f842bd5617819a107ab0ac5950991584e27d8501045e07cab08c4cf087e1312b07c4fd09fe11ec1db560d9fae3f342748f34ac170f5c1ce42db85b608d430f560987ae581e07c843a8e371c6c1615605845a)))) (q (q (ReplayFast.packedGroup 6 0x431408196d880d3048c88d90c5021a451c00880870106022cb6b802d1ed63db40348061028a47c4113851303b608b411a91c323da565c8d991f50a4a070c35b84bd08c604bca6f906b012a030cac983a6a9bf0354140877a824754e4a6f846302465432a9dd68f076d045608a953a8247537c02680112dae040c24e846908ce47b48f9860d082a101c83591ef0792551c8a390c5007a4d2438e87610e9e1cd409180c30122089c80b91c3060247a41b38173278e5b82aa0c0912a81551ea6f846723e611a48f68011080e47bc1e4841520d6183402696d729f61cd438e803f045a46caaa0c0d90169537ea6f9539827a4312a6fd4df218909b613685b4a9bf040ca6f46b38362554c3ad444187a6023207ac13f2d310046b6b8103004e007c862801123ea03d422091f1079a54e435995410292551c8f780fd011a0f44aa491ecaa8f54e4aa081490d6600448fa844123e20f3407a90c52dae040c013801f0e3e046c028804b000e1d0c8f6906b0e5603bc04683cf23d65b3cb8955418d6600448fa844123e20f3407a90c52dae45a4aa091ef09d25a22aa0d0c50d6600448fa844123e20f3407a96d702061c7c028804b2d7e47b2359c0d72a72009c00f93930d6647bc07480e52e2645a2359c0892a8247b400891f5088247c41e680f5218a040c01983d723d60de4b3a87bd2a8e1acc1d25547888247c4a9c954123da11948f9840f20d6036caa2d6dd22d1550622091f1218a55148b497032a815516a9c80d702925a741e89716aa7300448fa844123e20f3407a90c52dae040c88d804d0e3e537c233846923e618348f6552f8f8e01b2359c5230a4a5b4a306c407082a47bc06f906a888300448fa844123de0f2c306916901d21acc8f683d301ea431401e96d72a72446c086814d228e5a74a97906b28db012ca3694faaa7303a4b6b8103009a1c7aa97c0ed22d203a4862803d2dae10548f984e72a5e446c086817aaa5f01349c344418d6647b420590c50c1a45a435991ed07a6009c00f906b08824d3aa70c3c7269511067b68f6b0882446c07c90170122036caa3444181021102959c111021e5512359d2b323de0f74b8386b2a56703d400891f5218a5b5c306916901d20f0402892b28d5f47dc352c6af0d4a565a359c0512dae00448fa83c101ea431401e860d269645a2306c0f5002247d4862860d23de1acc88d804d2e2a0f2cb6b92b382061c7a359c151006a3dac7b68111021e1acc8f683d32a891ace00891f50c1a47bc1e5815101ea4314b6b8103004e007c02886b323d60f64b86808c8d6701440869147079600f4b6b8179202e0dfe04980e527165b3a07ad0c5027601a40a1813d028a45a488d91f1021a451c07a901701260dfc8f5851323da0de408991ef0c1b0f74b8845139ed63db4220c3d30906076cb6d84bc86ff043c7b58f6d07b211540edc6ad090a12f2089c3f52ace5b3a07ad0c50286044a008d0c5004e004407a8143028a45a4a9791f081eb0044b6090c5007a5b5c0818027003e5bb407a91f107c2054c04684bd01ae03b407c846320d647bca70883f22360434241914723da02541de963281eb4314b60801102065b5c07a91ef2d0203a4089c17922d103d69598011218a5b04089802d017e553c081811b0e861dbc24e96d707be5a7407a91eb2cca00b405f8027003e00cc7b58f6d265211840bc81770c8e45a4306811701b6091409580d520d503d601a839d0a06143c07a4113adae040c06b80f92d0247ba07ad1b32dae095c13b81db2bee070c8e14011a18a5b0480b801101ea47c40a285130206046c3a196d7006a11041bf969d23e2051407080e501b245a48f7811320d5144eb6b810307720f7cb85871e8883040c0a2811b0e865b04b6b803501ae0dfeb3291eb0a260e7207ad6c12dae040c013801f07c21acc22e91eb01ea446c09e811b0e7a1d240a9808d097a035c231871f078647bcb88961f22d103d61f096c12dae040c013801f029a023406b80f50e3e0eec8f68263890612f207ac10d228e024c00f83e1004e05340468069028645a4b8880f501de5b948f7906b08c6120c8f683792b2100468628f6b1eda004409e8145223647c4acf970f2b2d004680b90c50206009c00f811b0022035c07080e501b245a48f7906b07be5c4404691f102270524b52911b0e7a1d2408196708023405c08190c502361d0c395873d0e925b0495991b3007a5b5c0168027003e00cc01a8f691ed63db438f83b9002254e4b4083c5077e47bc8f693292afa565c32e911b0226451cb758093238602cc0e182630e120f941fb87cb06fe1104092557d9ed63db4327852b076e1224205911b20d60244aa35539a18a5b0408196d70e3e046c39e874923e25b141dc8103006a3dac7b683bb078647b48f7957d2e22565c8b4911b2c3e1afc23196e4871b0ee4281838d04ff0e748f54011ad82040cb6b871f0772046c3a1876f0e5600d47b58f6d016a004400980930122451c835810d022a044c88d865d04fe47c4abe91ed2b1647ac0ee8503073909fe08196d702365a0413f96a523dd54be1f096f684ff0efcb82427584ea168413f52b3a18a54e488d96d52d824acc8b481492a5e5b5c0818027003e1c7c06b808d07be5c5e8f7971581ca5c4e0bc9016adab3dac7b6814523e2567cb6a970f890a5b92b60c0332e1d5526028871ea567) (ReplayFast.packedGroup 6 0x4eb23b8c7090e9d0c96264859506491c2e3b8870aadb70bc4b6d573b8bd61a3c29a56db848e5b6ab9cc045008609d2b9bc03502e1529e08a81708cdf19bca5357358d264dbab99c0f7017d5cc62a185feae5f093c992572d9cb639142a08e50ae57152c72a572996222ac41008a82ae4f176c2ff57258aba5c8e3458534876701641d980389017202c41657218bea0aaaa04c5a90b5a16cca044e418a863902b8fc05500a606a2b8ed317041d5c6e962938309355c660b3832eae2f4c5c28e92790a415c5629095eb03dd4ce62fa9338ae27093c1ac8334a81f4ebc21f84d5281e218ab88c82110595c3e16f970d8b9e188a3cac23f05d60804181829525a21e52a1cc24728715c2e3f387f90a16096c2ff57078a7a17fab82c0cd08355c0e2f482cd0b9e187c13b853d2def0754b7756f38b1e4bdab77c5c10cca142aa2ec3e728ba5102b76c03900b25abab6dc1e103a54fd617793f4ab63152cad895fc8f0708043c196daadd708d42bf536184024d84b72c54125a55b8612285cf0b694fbe1f393eea84b509497b56dd8d0a08049b096db8a7e4b4aad9c2352b65568e2b895a2a9bb13f4a6e53c989b64f229e5c6cd2795499627a9264a4d71b1493540ad8b5e02b2b52c5bb2d495a562dd969489570514255540d87765032002c0510009591e2cd9646accf050cb33477b87821deaa9ac3d92a690e1e02c8386a2d70f9c8b555c98d0257221cac3c3072957d66a695f4aaf704fcabd556f846a55baab2c3e12ac9569634295a490ab166c42a4119807a0462b5fc2eb2d7d5abe2f596aeabcb1764af255678282559aaa9c3bf2aa547c61eb91f08fbb01543ee56d781be53eab6ac0df018559fe1e3967eace30504b3842db8b9e0b6ab69c143023555e611a9578ab13086cac4556d87c255b2aaac2352aa94fe633b93f8838b13e40e2472189f21c82b28c68f2ca11cbe117872eaaff0f7cabf51b387be46ca28ac22f0a295a4e1169692aa6708bca9956c5846a5bbaad6c2292dd553b610b94ec8b7316e4ad656c381b25482a75c22b29d553f606f94fca9f303aca7c54858b765212a55c5bb2955210633e8840907f04f441f483d8d2220f214fc225053d20a63648828ab6b088cada4531809614c2ab5c68f2ad5514633794508c83167432052bd808a4af2b60c5f501a60acaae4c3432b922092b5fc23b06860c82b57c68f282549ae27a926b263902b608a80ad02e15a96a2195e4a2370bcc88d5695a84a5792a58c2cd29611836344860cad13131c93186e6aceb16042c3951aaccb059c198565189ba55aab19cd2f1b0e0d04621534f84624d3aafbc5ef0a6d567e1ce8031017d567611581eeab230f7c30c82330afd55f6336851e8e5f0f6cb79439581ca0fd41ca872f016d559e2348109024d4abe95784a8aaa711941d055498116021413794eb005e02fa29cc6930a71551e0458089041600cc09a549983de52640f855458cce1472a9cc4db09250e460358063016e1cbc1c8552b8bce18842cf841ea89317d420e541d8b9e18829b5c0f128014ba62d485b308451cb6a95872c8e6306c4b33875b001e1cc2959c353055147d6a0e8574a3e716642d48276a3e3011c07c808d00560e723c6c78d0ec11b5e11986d6a3db02b405585b4a3d719b48a351c381fa10ea8d9c6192631446e1788038a02f00dc0f84f6d8b8e0f9c1fb47dd82924daa357c6912731183637c933e89131b34a24445f82d605a4984429d853a03c4054445da6021802158c08525d10aa615885a905510e360f181d284ff4c2433483810cba0bd401c426390b21f9c28641db847e211a091c1052ca101a637e939880233dac7b680110116021c091911b03b6118c03491f10d5e12f2034c069077e0e348f6406983b601a4091911b218a004404396d70206098c8f6805108ca47cc38f96af2a89098e131801100d24314b6b81030e3e013c13f42638022076c23181232236021c13191ef01d2037c8b4906b030204da131c40b20d6036cb6141db80d2431401e801101165b5c08181db23da0e3422e91f50452098c8e191f1009e046c3a1874726921f7430684a923e6138c8fb91ef0c2a581c80b840b01b241aa22ec011045a12248f5845d23e214f40ed91ed071a01a4862803d0022020c04596d7020600d408d87430e8e1f7425482272386013c9a4860d23e6138c8f7839d0876117c8a3c5cd0a391226244822d002112268d9850503b647b4091911b228e122c8f98f6d021e3dac244812f08ba47c48fb866d06e245a42728af8a28f1174091911b071614f40ed91ed022200440458035228e54ec31f8460a28f089c008445d83b647b4091911b0022021c04580351ed63db4959438d8246446c0878011010e022c01a8f6b1eda0e348fa83cd078e47c48f58483097a5a5422a438d806a048c88d806500d2431408691470022020cb6b8103005a08a411791c32366046c3a1872b0ede53b4b368257071a5b3405f901684c7048c88d810f02220044043808b1ed63db4ace826283b7048c88d810f02220044043808b1ed63db40ed83bf07760f048f891eb23ea567422e84bd090a565a0edc01103b609fe11391c283b701a4091911b218a04348a395290022076c11791b3011600d439e87430f7a1dbc1d0966d06f2140c13f41dba3ea14940ed83a6aa1b040c08d4513a6921d0ca9441db80d2)) (q (ReplayFast.packedGroup 6 0x179ca4e4c0586a65f3443547a98cc2077c33d83430f5217045b88c7717434f6442892612f862f2cbf98a8e96e31344a4d47a986860bac64b980518f5077e3d48dfd0f520d0c5b895fd03be2e842ec823b108e2834175867b10ca1e4c6d4886702b2055c58081bb1b5e0f9c78d97fc971b0d0c60241df8f5237f43d48cab05d619ec1a18b712bfa21943c98da910ce2e3471197c1185636bca8d81db0b7a0f9c0ac815716025ffc0dd81de8f530d0c33096a516e11db60a0939083bf095c27c84f7067a1ea43d3876d0e0e1d740ef8935036607b47874f1b89f213dc384876103663c6c1b38f328e1700fc385966c9b53013c0268306980b1984b524b8d868619ec33195b096e35dcc33083430cf60bac5c6980516e23014bf98acc980b19ecbb98b8d05d60d0c330980516e231e460297c32f6221942e087eb300236a25b8d773171a0bac33d83430cc26014bf48b70899752ec2654b8daee6198433d8b8d2f5a2bacbd897f318315ec6a2197c2971b5dccbf48b8caee75dcc718578789e6170cbff57738cf60bac3648dfd2f760b7c2e797f918565dcc122886710ca09dc3f381d52f0e388cbd88caaaf0f36bc27986630a1620ec29e8541087e5e1c71557f9af7637f433d97c310ce4d4cbfc98071c455fe633d97c310ca076c43382eb0d9213cc331883b09825ffc2e18daeaf7737f41a1867b05d62e8411d97bb1c465fe461582d52ee6219443187930f360ca40aa8b0106a606ec0bd83032a7e07e415457f984760d0c2f08daf07ce172c935940f2ff238aabddc23b068619ec17586c909e6198c2e2980318565dcc432886310761e6c21f83291bb6130458092690bba6022bb9c3430db2184498e977309aa5eec715580386860bac36498032f856026bf08e2aade714f4b7958079956521c29e855b25a638aa223c447003560162e38561a9364f642c184bf10a249849468560b00749b40ed8865098220eabf4c3372fd15c2e33183432bfa218c3cd88670bb216fcb855801a4e2521abffc6c90bc208fc3fd457786861b64308931d2f86134c2bb8c1f15e25f846e7477189b657420fec67b06060c1434e81fd02821dc2217c67b09da13ac218842f06060c14350821b01e95ff6364823b0b7e1feabfdc3e724d95c2eb8596beab97198cae557f98ab65e1ab44c08d062e02f40f682748b2b0ca42c785952d115fde1758329105208ec597556d846a55b2285c6630b86142abfac24504ed5fce0698353059617d4a5757f1894213aabcad79506095fbe1e6871caf770d4cbdd8dda90d709142f482cd05551e86370886b0f421fd421f84d50dce163426557ed8bd20ab2bf5c5b305595fa633d866128495f9e26893a8afcb058c01c57e3893a5742bf0c3532f755f4e1da849aa84b0bac1a196750da25f4ca1257df882616d2beec59f0b4e187ab79c6930bde14d2040c08301020c5a2b0d6f3065114de2f18536875b158434985e3075a14ca0edc5e103b55f6e29e8543297e3832becd4bf157d5f5e0b1812f03490bb627c82ed0f655f562d882aeab9f0924ae75425acea5092be9c8510b1e4a3441257d1847e1704bce55c18bde5702bc0c6932f015f3e2e7861eaf3b1c5c19055ab8bc65e7241cc6fd2745160e41c85830b1256ac36757cd83f20c0ab4ac5d92d295c2e2a5970aaf970ecc29d53638be64d8abe4c5bb0d9d4b8e27a85df25c551c6279947128815f1e1d78388af8b015402981a0af870d1cbbb57c185965ec2bdfc23b2b915ef611691f305b51e76100879d0f260c0abddc4db01a65eea2c8c08301961e3a0dac85710a220ec99a8590836706cc03081b4ae7f215c3f5973eaf7717d4a5f83b525d2106c15783df05aa557aa59c79b10a652cc19053738a8620a49b992d2af734a7413b57b78bd23d9cbdac2a904521e3abcec5cd2f395a962ec96a4af674a7415557b1848a4bd2b0ad61506515ebe308977b10ca162441d57ad8b8e366abd5c2012e8520e636188391076218c42b9502af5319d49a14835906a498c9d7577b8d8e1b7c432977b10c55e9e27e85751fc1546e1a285e1047e546abd2c2b90bfd5e8e41d87f109855e8606985f5267216cc157579f89b60692bcec55b0c3d5e6e16f8374a6ef0b541544129a6ee04a2bccc5a904f55e5e2e6925eaa07540c367579582420682bc9c5cf04f5205619b823b0b922052bc8c4d515b95e3e1a297769c3b152c70e578da3da05eabc5d4ab0d9d5c0e1229702af131a4432e5787a97e376abc2c04505fd5e0e1da86930bda504abc0c3b528251e0627a85df04021e02bbfc55b297d5df606982a8aef720ec9878590aef34de406357778bc24bdaad5d5ab10a15dd606981a88533030414c5773a77238e2b70c5e92dc15dc62ad8620aedf0bbcbb3576d86be5dae26f945aaed30ecca09576786b64f92bb2c5eb0a655d8e212841a8ee31dc409257598d2217ccbac576189be55aabacc4dd2eb15d7e02380450a410d761ae9752aebb06b40bd575b8d221242bacc35f0ded5d5e3e683f6aeab54fc0bd54b589ea52d2ba9c16729015d4621283faae9f0bbc199571385de5c4aba6c68b0a651dde3bb8760ae97015c02c853aae63175cb9847558eaa056aba4c3e707f55d1e0aa84c8905708044155745838e0832ba1c5d70a8619dc2945741a6f606c2b9fc5430cee1a6ab9ecbef297e2fda9d6c035006e) (q (ReplayFast.packedGroup 6 0x17140e08307300610fc604842b1829042e175834310c61e6c0fe823b06521b24432833d0cc619ec279883b02161714b8581c10f2636a43f58867060e077c6118da51c265ffc04d83e503fe27c423181c5088d0cf60e082eb0686218c3cd81fd04760ca40aa867b10ca1e4c4348713261e1fac3f0833d060e077c21384d10b2a1c8c4d98ad71b2e06ec250950702f60e7ca9f8833085e13ac1f18dc3084a1d9e2f3841c8e4713449ee926f182916561a182eb03fa08ec431879b084e0ca40aa867b10ca1e4c19e8307089210ac56b81bb02f654fc26d932d034510ae1a181fd0476218c0ef84d1038219ec432930f0fd6219c18386c90b960f9c9d4926f0c5a18dc54187fb0aee136cbf19380884f0bac1a1867b10ca1e4c43487130fd61f8418381df13e238146d285951ba6134c250857709d613b43168427085611c407a830304361a822cac1fd060e36942e581c118460bac1a188650f26219c3fc81df0cf61654bbf8e0d03af080418141c18d920bac43281c109e619ec331883b03fa17141a188630f3608ec19481550f261fac433830703ae10fc26087fb0bba1c8c57381bb06a6034cbca47238cc619ec1be8b1124e252fa0ebc2eb0686218c3cd81fd04760ca443281c10cc61fac18381df03ae07fe6e984a10aed075e0aa837d15e9071643387e710c6075c0e2850b03f207fc29e97351c190706175834310c61e6c0fe823b065205544328793067a0c1c33d81c115ae06ec1a9817b2a7e5e520e0c2eb0686218c3cd81fd04760ca40aa930f10ca1fac3f0830703be19ec0e084d309424f7434e862d08e2048457a81bb06a6164606981a0838307f42e582eb0686218c3cd823b06520554432930f0fd6219c3e6830703be07046e98c9109a20f9c9d48ae7087a18b42c841c185d60d0c431879b03fa08ec1948155060e07041be8b0a83830bac1a188630f3607f411d832902aa0c1c1be93b905d60d0c431879b03fa08ec194815506fa172c33d88650f2636a49878867060e077c39182d50b9a5dfc0e093a915e907062e5823b0d9218dc0e083e7162217743fd472390c64c3c43387f90b2a1e94390c63727510df60dd835309b64a2a0e0c2eb068608ec194810b0cda5afc4f88e0d0bba49ac1be809b0e461d9c39e8709023a0704706971d03fe42ec12d87208f4b219c3fc86c90b2a0f9c3fd85d90bba2c5cbf08e508b2b384c2ec84292fb617f22c8c577037612740bd8c0328f507f6431879b067a0c1c0ef834305d62e5c26885912fee2cbc0ac815716f6236c33d88650f2636a4431930f0fd64f749d4862d088607f22c8c33d060e2e5c43283430cf60bac3648591175613cc331883b087e2e2c33187eb0f2619ec9fc83030d362ecc0fc96f28b230cf418381df172e134446f88dd05d619ec1a1886510c61e6c98787eb0db21a5c5bd93a90b2a10f4316815514d615dc0dd8353093a2d14a3d830b07360b3c0bd8375061254fc380808d2b3617a407c891b0b2116e621485bd0c01161e2ec85fc8b0716f45bd43e9899a13ba19ec30703be1a5c19e865f0c5a198c2c189f313ee381464f948728a20f6c1f4458389a21844431930f275236e42e8975f1906521ca2883db136e0fa6184830b05b25a2219ec30703be19ec19e83e90ac221943f585833002327a2c1c67b03be0c1c1f4856110c61e6c43287eb0f260cf41a182eb0d9213442ca97af02b2055c221843f30020bac33d83431b520c1c5ea893503f90fa61838583067a5f041a186d905d621943c987a9060e2a6a19ec257060e077c33d82eb0d92161c7028da509e6170c2dc85611846219c432951b03b65ffc41d810b07d20cf4b6887a48b730c1c2c183070b0e0d0c36c82eb10ca1e4c3d48af48b0f0c1c0ef83430db219ec17586c909a21844bd7886710ca218c21e8443088a10fc3f387cd0f261fac3cd8da90b2a056426089170f52161c4cf89090aee1274a3d838b0b720c0c34d81fd27f207e429e8c1518865cd461e490992125e1c4d9499f85d619ec1a18da9060e28840fe8c34922f2c2c56b85770b86127454d947b07160ff428685b90162075441b8b168f530b2c33d869703760d4c602870106e9161e65a8bd52f0e320a2c1c6112fe64ee22b0c6112f861344611430785d60d0c33d86610b0610f448b85612fd2077c3d485870b02171c97b884716de21940aa84d127ce1e4c52d857716da06ec24e817b2a7e0c1a48dc5e32ee10c1e26d95d10346069c5ba812106a60c1c1008b248f532dc4a4d86cf263e134c4288b9114be2dfc93097e12f862ca22bbc67b0d39158633083430cf60bac2bb891730021ea42e385611741245e422884310a64984a8147a985d60d0c33d86610b062e340ef8c7718fe245c48d951102b2055c26893e708862a2c30888650f261fac60281fd178d1e3607382c90f1a06ba2bbcb8d0cc2077c1a1867b0f52267c2e08b7113464f649a8949b10b2214426987e724c25f0c2bb82df0b9e50e46038c0d2f063072603c2452fe609dc5778adb03aa52dca5f4c038162522a4d1c67b0686077c330899f0b822dc4a20949b263e21442698d9f24c22b2c6c897c32fc2300a4cfc6610cf6267c6ce93d910a2498457697c32fe6306a4cfc2eb068619ec3308583171a077ca88980502b2055c26893e70886268c4cf8db5159e184443287930fd630140fe8c069c47) (ReplayFast.packedGroup 6 0x18bca7957f5a5ee18a480a57c39c6e5f0c68a57e9941628245c857c3af7a35b42ec868106864bdc431879b2fca2e7c4298ca914162824be157e5866e5afabf1c3432bc95f0ea20979597223882ae1d7bd1ada4c5e1a18d149c5316ec368477d8d02570a37acca91b3e4eec71042ff8b86199436841eb867e5b2c6ec85f12f7a35b426f976b0dea55ac68a863f0dfa38a41a08e351c5e30a42dd97f301a62e7c11d833703d65e5415a866505521e3cacd93171c4107ae65485bf067e5b2c6ec97bd1ada17d471486711a2a2bfc26f955b2ed6034c3278e352f2a199471082ff03aa07ac132878f0efa0dcc94681a702aa203a9cec341099608049ce8294a6cb09149b257bdaf7a32a417797c3065d5f6e11a8316afa708bc0f857cd85ea094c19a57c3869e2bfaabbc1432aed5ef60b38afeaf7710fc41d57b1887e5ebe26a867f286521362f283510dfa21329b2c5f326c94aa614992a8af5b027c01c5447a88e131abd3c6811a295e5634184f52f2a10fc6fd579585d61b0c3d988510da1528e33882ef2f0a528a29ac1e5257a14eca6f8534a46b139c91a5793899e341a9acd359085d1c1e33c869c80bf1d04383805f02355dce1a896caaddf51040ea88590fce5bbaad8c7fb2b614d0633c9340a827178ca0954b18b9e52c2bb8c6772bb9579e2e795e6aecb0c241055763a3fe14148da4b978a82152c72f8e590bc62e5abacc54b0bb60ae4a8b56d1ada20b4296cd2d926715c7642b87eb27f1358e6b1810b1a1550162a09404ae334984993570b84024752b79c5e708315b460858d28a8574cd4a1556c79a5e042c6c34765828e03a43b25693875e1062b44d4bf05a1594611d880ea84b0cdca12564397ce0d0c5fd46358dca1b8c2c78634ac6b0ad4157560186a201a2aedc6810dcd57562e791f30c450af615e842d0c0156fe2ec86e4ab632164a20558f89be4b6aabcc0e92aab041ca91c1432d61546e0dd817aaa070d5cbb5550186aa01a2a6fc3d5045e15faa64c5ed2bb552ee1ab80688ec706bc19c87ab0ec552de310859f083152762f482d50c41525633b85bb0a864ffaa45c5bb2e865754367542781de0352a08c5430a7e392228dc5e50d12146a9e8d7a9266710a49434d838be210626c0c3d3076d35fe16f97929afb4fac110869a9ad3171c319862927a24ea26aed2f929921b8c3fa86332fcd146e2e685672d664ef428d885f0c39353e8f694a69a835354b7e4cd5900a4bb4a8886e50fea18a42c0941098d702940b84abf87be5b1a168c2d1157d2fde275839f2ec52d9626985778cfe4d0a168cd6905a2353c2bb84a11afe0c3463545779ad215dc6c182d11a9e19fc2698b651afa4d0c434871309d610a46a04b659b0235a42bb8d8305a2353c33f84d316ca13ac5fb884310a251046b98cd51afe198434e4cd58b9a109437f856726652fde6b485771b060b446a7867f09a64cd493086df0b1a20cc6ae4b658ffa50c493086610cca1b7c6bf8d730baa178437f96b305aa2fda2bbcd811ad20b446a794271afe12841ab85770b0a16ec2e48d7d16ca179437e970f0dea357421284cd0fda20ca2bbd4271afe198436794271afe0b446a786611ad2128442b87eb0aee3352a13c35709be52529f3c357276d4eae26a93d285a333546c082d11afa142c6c18d690d0235044248d5ca72b19b428e42d189b60b4448b8d8285a3335434082d1272a218c36f8d6909a235729cacd811aba214c9878d4127b218b4bf38d68a7230f7c2bc533b8752106a71dc14704424d2a4bfc44909621252168c2d11afa17642ed8d832eb22fda168c5d505a22fdc2f08d8309ba1bf499d42d185a2034c2ea835305aa1e3a168ce3b02aa5d646c180d30baa16341688d6912fe0abc19f8d5d09a2131c9878863104e33524bfc0d309b625f44bf8251049a4ba41d797e49c7717544be897f09b6034c16a8353055e0aa40d581cd04a238ec974538b8832107406984e0a62308940e6829b041500563a6877500294b7609b81310d1a565a96bc3d9008e014c078934ea4df4fe42a094268a270514289526ba5ae4b4a31ec6c727ba10fc31e47598e121d640ad4f338ce20bfa3f7c24f0fdd3c6eb77939528813c3e9c59642972351445c8866f0732548a6dcc1050e3d367e12282cd25e936461f387fa996b13ecbd34c1b89a24f9a48dc5cd123530261a79718980f014cabc4c0587c255520e5c1cb2d25300e027958e9767012cb1a427f80b209fa5d0c21b29bd2dbe0dd8b6e972f14f42a085331cb12e462e8945103da09f433783990176446a5c6c2cb2fe90f962a083e527f12dfe0a1871e96f71504723479d85d61e742654b75847e4b742654b6f86a64c425a2c68f2ec92ca616f97bc964b0ec4a094a218dfa4cc24d1c5430a8232c24cfd30f106511ce028804d08e524d61a08a7e922f1bf4adf49098ffe13aa46dd359099520262eb85fc8f530d045eb47a5a8825754b7247238b3e14822cac3572ca115861aa96ca8a170d5cb6544cb85d64eaa223c4f32a02572a217c23f064110ae34997d2884f38c42688e1287cb2024285433da72a1b3a183c381073907fe3cd930f099507f633695f883bf1d04b7e41c58b9e17a4b00410b868619ec0ef83070216184498e856109a2134c9dc8e0d2fc2374a0e0c0cd0201042e08586c905d6219419e86630cf613cc41d843d03fa))))) (q (q (q (ReplayFast.packedGroup 6 0x177c1a08794865b08c4a7a8153062e166c9c885a30c3a0cb41ee893d26895f0e11894f502a64e442d1865909f6166c27e8643061a5e145bd861d05ca0f749a297c326ad606672094f502a64e442d186590b36190cc0c823130360c34bc28b7b0c3a3d9c17283dd12220232c0dc23129ea054c18b8cc30b3653d49c885a30c3a3d9c172832d07ba244494958199c82166c9c885a3302f187c5bd830d198539067208509861a1422b30c4fb09fa30fc622853f186d53d69c8864b0c861b04b3094f4b02b395c69a820118915986321865708c24e442cd85a330261872a7acb7b1fc11f96a7a84ad0fca1cfc08d96611d956046c088f2296f7390427d84fd06522dec72954f7a9ee0f341e58fc0a9ef53dc7ea581389f613fcb0558119e26149479842638b8219941319440b01f0f1c1e68faeabe713f428095f2b01b3eac2828f44afff259451c8201122158867f08fb30a0a3d32b09d6211e61117e2d6865908bd1ea63d48c72925b168c2d5892ca7234e44bff95a3861a32b29c8d80d2ffe1aec35f84fd0a0208d410785a30b5a13ec2cd831527220d8c1b293c1055a583407983df2b4615e29c8c4fd0a0208d410785a30b5a13ec155961305aa4e42c06d7ff061a6034bff830d0d7613f42808235041e603c7b2820117ad603ebff830d18bd603627e8cbcac275ffc18696130d761afc2d686590b3658341b6927b04ee600c7cd57ff89fa08d427d857b2ffe02241f083170cae51eac05c3e10465602611a9718846708cc71b580789f61404b9258059e2a096c78c580399926006c008b46a5bf16b42cd92deb0030cdc63957ff89f613f411a97fe9f1739dc7c283f51f155ffe1ed857a91c34e9447057fd9cda3c5412e8f10aff309ec0f857f7845208320f3c0450b5a166c13d81e701f20232bfac4fd09fe120c1db4f399e7214147ab57e98cae190c23057cb893a1182be1ca390a82293222fc45f06655886b108f108a1313ec27e85088a531a0c2944509996e14fc65e433d867a1422bdec147270d5e9e7a68f7b04ba3a12720c4fd1c82152c29f8e569c8313ec27e8e411c955e562fd8f7aae4b08ac0f856599e62596478a4f0f9e4239e477e80e102863c3ab8dc00f2da5543e086950ea80f19dc3318541280e14a2b8cc3df1c6d5a9e6638cb70a8232f2affc5a10b52187aae1c0e12a13050c0d754ffa1ce43541459040a6ab0f749aa54f3aa16215aa4ad207237a097481453e382ce06829cec0cd2e0a03f40d453338ba21574aa2531789621b0297bc43f2a114a262e386610a86574c9ec45738ae215cc0464e5d8c7e19146d6406f80de25da72dc6612929390e29e979692f701c402c805300ee25ea037c06f132525ee21d841a80df25c44b4806f00b2014c20d806f093a109448484cf09a225b44cb8691089236b2484ce4f121101be24e84cd12ee264c4b889691ad201bc2f88e43132d01be24e8977132625c44b484cd00b2015c013802500de00a402992f91c9e1ffc2758425085210744c3897b10a24cd49e2896d09b211f4be5899713174c2c168497ba8ca51044c5897b0ace1bfc7084e4fa61e214c9d4862d27b1390e2ea85e70dbe4ccc4c34e358cee4a22710c5eb0d1e5d2a708c5e70b3e100c30e4dfb87a60f7420c4deb8abe5d326e7c0452d4d37066e084d309aa37e26e0cdd709a2373a6d6c05500b2126a6c2c64f2e3534b69f180c2997f5c942e8855d2b6a5512620c4e3230d2ede326945a888301642204b15955e0d1c5404a3d95e6134458e43298652384251dc18f2cdd1e860a596728dcf05541be432983d60ca426884cf1cba2c542858dea865332fc72d8a3d147631043d08d8506520bbc1a8832f02d205acaf68039258e16b42d086712a2a50f4942830907321224953949928f61a44ab243299cba1b9c19447a198822edc72d8d2d0f4236b472e47a19cb631045db8d2d067e0cdc3d08851266a5b2c6f593c51b8134b619b823b0f422144946832105d634b2620ce5b1bf6310472e832986524be46e04c41962a37ecbf984df06ae55ac7278c411a5a0804a2f91d29bf737ec0aa93f51b0a2c54bf98e21188137ee6fd8e5a9c430d046964dfb9b8228f451d8b9128ba390a29ac1e10a6937662ef939c9b5b0d0c6964d6d866e08ec1a285e12029345611882e68f431e8436a4ca981aa5004a3c47a18b8e3702373c6e718820d1c69646e7acca2c52194c8271a5907fe26a843f0f4207fc19488630b1e1b9a5cfc62f0da107ae0f58dfa95ff19f4373479d8d0a1e720f5c1eb1c69282e27e8693076a17b4215865d0a76565caff4a0987de0344211471790a21b521ffc717064d07ae6d686f52f7a35b40f58337173e0ffc65441eb95fe07ac504850b1bb1282621f8a0883d7171cbde8d6d0c5e19946548e212fd22e7c11d81eb18520c82504d7bd1ada07aca7f8d1487ff2bfc5058a092f2a19941ab97bd1ada1b24285976b1bb23454339843f05d651c21fcc3ff0b0a0fe271bc4fd09f615ea412c5c72e911bd637a85c71b591bd6bde8d6d0dea0cdc6548b9f2fd22092717d71910a12096bde8d6d1c42199471b8d150d020bacae18dad300a37ea37ace372f7a35b498b8e372f7a35b437a858f1a2a2094614c6e110ba1b5237ad7c31c5e38dcbde8d6d202a1bd442892612f4e4bda37ad7bd1ada08ec5cf823f0dea30a280ad0152fea) (ReplayFast.packedGroup 6 0x5eb22bcc225058f0a8498a42c58126038c059412789fa0b140938f6f058e3c840a194f50ebe15e47d892a51f6515e60938f6f04420b1c79080e702863c3c01e874d0e3a603c2bc4557812202ca163c175058d049e16381270e7e155c73c8043013e05cc79081430236040c082930900aa3b7a2abc1270e4e155c77e8e95012202cc12b980710363d0a77ec557024e552c7a1836d1e42050ca98881b84c23e122abc0e10aad1dae151967c858f0b1c79081270e4e3bf43b58e7910360db47b7481b81c63eacb20476b9dfa1dac40d4f0f809e57cc7ab476b9e1e3dbc3b581072a4e049a3b5c14f058a03e402181270ed6051409e8faf1dbe0f7495887dd1eae08b47a18f8504b653b2787c2c50086041c093873f0462046c0a2813d1f5e3b7c1ee87dc90373c84163cefd024e1cfcb4642c5824e1dac01e86570cb2140427f8fad058a57cc7ab804f10360b1c7b782192a263c840a1963d1f3e586c14082891d2a014cb1f8f0f008603b404e80391f020352787d63f2a2657cc7ab82c71ede086402782c5007a39e47d58f0eac7f0b1c7b795f31eae00f402781270ed6206c10c95131e42050c7d682c52c7a3e7cb0d82891d2a014c140873f0a0213fcb3e80a500f200e408196d2ac373eb4b0d82c527d558f610c804f050e4facb0dd8271f65544e1638f6f024e1dacaf98f5710361c9ca8981791cf1544e7d5964102ea3bf27d5c4fb0a02095c12e95131e850b1e093876b2be63d5c40d8727058e3a54b0d8e79012202cc12b98071f563d0ab0dc50109f653ac7a195f31eae049c3b5873f29da095cb99809f1dfa041c08d81430aad0b1e093876b2be63d5c40d954b058d5436021809d2a1a4c22aa5c0530462049c39384fb0a0201140f894eb04ae39e4a989641027a3bf4a878ede858f049c3b595f31eae3d0c1638e791f575f0c7c242c7858e54fa40dcfad09f6140407580df01ca3dbc74a8e7929d654fc7a182c784ae53b2162c3b9058d049eaf9874b007a3d5c02782c51dbe04f4c0c85790e32049caa58fac824f3d5c1628edf027a606401e804f0e9615e438c8fab024e39e407180e110353eae3df83dd07a20f7c7d78fab1f6211a429283a6aa9703ac074881b9ede155e1b68f20824f010c7ab82c51dbe04f4c0c803d009e1d2c2bc87190c96195c32c865109fa190c0938faf2c360e1c7d5954b06023e7c1b18f6f01ce03747908e9500a602740b9963e824f3d5c1628edf027a606401e804f0e9615e438c881b0c96196432884fd0c86054cb1e8fb1024e118c1c38fab0a4a12f434b85570bee581a093c105027a049c1808f9f06c6608c7b745799dbe13f427f83b9058e15e4b1e8fb107823eac1db8463107d58f611a86bf2e3115e61dc864b0cb2194427e86431f5e0efcb0d9814858f13ec27e963d1f590b161638f9f058a0d8c7b742c58b4616b415a8579055a033c1638f9f30463d5c10c9821009e1e2401e84fb09fa609479081430e320ee4c0782c53055609616383651f3d608e07398248af30b1c7cf857901ae038c07380dd1cf23c8474a809d030603522bccf57043260841638f9f009e1e2401e9823305a0b14c148718858b0ad40a5805509f613f41dc980f1f6208d42bc86bb011a17dc02280432f4e0b12c16c2c71f3e3d5c027803d09f613f4c1487190772603cc15d6911f61608e1638f9f1eae00f427d84fd010a608cb48982ab0473d5c1638f9f007a608cc15cfb1301e606cc14c143304b0d9479058238d763ecac10c2c71f3e052c7ab804f007a13ec27e828130423dbc10c82891d2a0664098802d01aa021406b80ef01e63c847d681430e3258f61e4963d1f5e1afcb485821858e0d8c7cf42c79eae60847ab878930463dbc10c98251f5a03ac7d982c7304f13ec27e85f70bf63ec435d8574b04b3ecc7ab98231ede0864027803d09fa4a947d8980f304e1c640739824b04f050cc12c3711e41608e1b78fb2b0433ecc143836f1edd607e0c69400b03b0f5420c58198432086c7b798191f61606e027821b0e31606627d84fd1f661aec30b580f8772603c1e097f51f55605e1dc82332c7960561c38faaaf870984a7656a782ca4c22b30c0db01ce3a42b2dc5410a7e0ca2a7ac0e7035d38a62ff93011c51514e27e8501044a083a9c8c0510782514a96fc23b2f393e060cc81169eab036c729c5090189390604895c696f7598c284d379065b1d6c0d741e789f613f4af9832d06ce3904c0a850916f60d047aa81e7062a0c2cb534b7b9c82168c196836f0b5a57cc1b382ab09f613f4b308c3f186e1bfc2a08c488a13390432c832d0b5a0d9c93d84fb09fa35ec16885410a7e363437f8d8883cf605432c832d0b5a0d9c93d85a306de57cc15584fd2cb65f0c7c0965b302a080427e8e4103ce2dec2848e5283cf0cb41b384fd0b460dbc2d695f30556196493d965b302a0804a7a97ff2722166c3108e59066e2ed465e92df086e079ac0ace41065a13ec27e8d231a56150429f8d350dfe34c2be1c34129e9596e72085a3065a0dbc2d695f306ce0aac27d84fd2cc230fc61b86ff0a826052a7ac2d104022ffa720c659065a16b41b3927b0b460dbcaf982ab27223d847cb8f791f4a0a1c5ff8beb121e0c6c1808f091dd6052cb2d432da7223f849c885a30b363904c0b98191c8216b432c84fd056a0d8c93d97c3065a394c6988d890d0a)) (q (ReplayFast.packedGroup 6 0x46c39e87430f7a1d4c381876f0742026c04c92a12cda11ac26a87fb0a0e057c18f87d8840f140435c84fb29d60274763840f0816035c10385790006192c2d185ad0cb213f477a8ef31da23bfcb3f81c3054614943e286f7066a3bec168877903ce0d14ac442078a021ae427d94eb1dca027402980432612040c763840f081635cc32c864b0af2018c06b80030716168c2d684fd1d5a0a8c37b83351bee079c06a82811d7e3ce4282980d2cfe3d0429287c505a21de41a182069d7f13ec57684d115f10a8e0cc82a301a93ab632b8659022d37de06985010d7213eca758ee5013a014c021930902063b1c207840b1ae61964325857900c2000c1c585a30b5a1bdc19a81e71bee3afc7ac8f45301a3806b36876f2c6137de0298043013a4c2408186b90af2140427d94eb00ba0184032800307160de47008ead1e723b9c39e87bd1bee0e82773c0532a193806001837909fa1494b3f82d10f7e38047a0834506862f8a700c003008213ec27e81c30a0a1c140ac8e009ae7196435c857900ba000c02085ad09f613f47af8f491e0e3b9c7dc8fdb03860de428285252cfe2c1470087bf03321c1419a81591ae53b961ef8f809d8f027402980432612195c32c8121022d1d36b7d81248d73039c07480d70cae1964b308ef11ee6014c04e804326121ae409096f48d733abc76b874d1dee046476b840f1eee1d3477b8053008602749848eaf000616b42cd84e51eea3dec1ee814d2fea1ae4b4e8f712a7e3de495d8f512d1a39feb3f87c30e85280610a8221043e1ca235cc4fb09fa1ae240dc4fb09fa206a35cc6150d7127eeb5680b58e4e1cfc05a412781ce06e2001c12708b2000a3e3d4d52d991c7e9bc96d68183041cb33406d877a4d22033c3c12691000e0938f6f0006019c7ea821b2be63d72033c0030e3e000c036821b024e604c06095f31eb613a403347298b5a13ec2cd85012ff23cea033c06700c6085427d85011d5a39c49cd81f104ae1f1a036c00300ce018c10a81273026030427d85012c5a3b2c03681f104ae1ca474187c7aa625ab23b5c0f10ed51ca6001871f80da13ec28094eb2be6583a036d5f32735000e0018f9f1f6e01b4060812730263f040748fd52c923b1c01e95511f9101b60018127302653dc06084fd1f8a1ca473f806d25c2122c772957b2c5501b63948faf000639fc093981329ee3eac7db80c1024e604c7e28fc101d213ec27f839d01125924b15806d2af63ca43e3871f1dca3c0400b967308c65b22394c0c1024e604c0018fc101d253dc27d84ff2c9258ac1ce83cf1f563ca40bb8f008007049cc0980c1035a000cb0684e90e52039c1b78f728e530304093981329ee3e7c7d581470e521f9601e963a816b5c6c05a47298182000c09398132c55000e093981329ee3e7c7d984fb0e5203040a384fd1fae000c4fd8a010a8257cc3f24fd79f565ef27d9c1273026030407480e711aa58e47b98fb3059654fa7e4c75f037203027d7c03d007639a27d5d5f31d313e7e7d581268e53049c27d84ff1f3e03040a38127302658b43948e831f9203a4a7b8fbb00a200ec9c347299f760144060812730263f24074962d028e53dc765803d259a1c64394873f0e9a5a347844f29820e1c7a790c2350e1d3c7623484a89de3039c0708e729d3301440278f589807198c93748d581d23a62394cfd52cbe3eea060c0c106e23c82163c4fd2c9a46bcb2d854b19710766084876c8183049c0608e8b09f613fcadd98131e623c941e58ea703b239b40728729058e051496b8f28858f0b1c78885791e26013c798821f007e011c38c873f11aa54a477848d58af23c4c07880530a0213fc052950f00723b4c0818c0306021dac78e47299e4a076473680e51d4e3cc41e582c71e22087c01f8053008e168c2d6859b2cb21884bfe827911aa1ca4a878db91da51ca646a8e6d1d4e3bc4b2087291f5e1c720eccea703b23ebe0a284591e51076602984ff0a02011c04e803902063a9c7928f31058e3c4410f8faf01d63c542bc8f130386046c3a1876f03b2095ca9f4fb3813a03b406a805309fe140402380390b4616ac32b865909f60e741e781770832066c08b4faf9e620b1c788821f1e4a0f2c7d7805309fe1404023809d0072040c38f8ea69f5f13ec27f80511f5d0b1e79898131e4a0f2c27d850109fe08b40f88ea7007a11647948145058e53ac1ce8f15079e594c07582211e46014428942c7807a095c1e585ad0b3639b413d80e52a62606c1638f129e43030479a812708b2049c7b78fb31d3e3f5c79051af89fa589cb264fd7882a05d40bc8fbd1f9a3f5c7f08e851e163b3402880e5020e5a04110836d1ef53c862cd85a30c3a4f0c7f08f211cf13ecec0981269f63171419b91ae9f5f3e7c79140c1824e13ec27f960b01813eb60b196a68183049c06085a30b5610747d5c4fb09fe3e7e1e7839c82fb0524086817c9b7304f46dc4f858b4616ac20e4f8189f613f430c93849edf13ec27f95ba9eaf0cdc3684f439fc25e547e6433d8cca170419e4f219f9a3f742718fd69dc3580c790846508ce3b82790cfb708da3b923a6c055021a1d3235cc6b90ae91c9604887249e1f54940594ebb8b56168c20f4127824e3aea73cce7903d53bf602994929dbf04fc0849580865b1d241964e958c36557a73cc4fb09fa588a40dc6150ae91d3628084ff0086) (q (ReplayFast.packedGroup 6 0x39ea43fc87f04b22254331865f0cea140c023807d00fe228c4b5853d0af6290c4548699093a27f432f8449119122a632f84d1112a19d403d804700fe210ca15843d13da118425e97e11151290e9ee93f1268125ae32f8259112a134443f86630cea290cbf3942b0fea210c434930b146a25ac740c4a10d39290e32f88950cea096421e843f12d63a04521930b1469290e43287eb14853a0644a82590a8228d273dc65f04b22254268887f0cea1b8c43288630fd64c3cbf393dd087a290c29e854112d628d2521c663008e1a6424e89fd88c227b6338893692d7197ca5f88c992d6042c4a248a390fe4f94177893690ff096432f84d128ba05542e188950cea198c5b8833f11460cc443f810b10f5228e12c945d02aa197c97c930b112a198c9e9972f1146042c4a280d309b606ec0d348a385a25f844b5489584b2197c0f58a472882214499a926113da1344976815512b218444c488a32e2624ca448c63326850966521865f0db21b1403c8043008a011c03f889103d628744d7866d0a42399c38085b70ba20ca421d825911ad224632f8079008a011c03f889513fa19b42908e67141e167c2e88a0708761984464949110a24984bd484cd2672224244ac65f0cea290c36c807900860114023807f112a19b42908e670e0216dc2e8843b1cf626d445d89ab0cc252442ec951710ae214415a87eb24c2525434c84e32f5139ee3628043008a011c73d8e7d147e09662ec8429205246f49228fcb0bfa0fcc12c97109cfb19d4023866128ca215c42887eb266a1a649a0849d08c210f422497e7137939ee46e88d328ca17644e2c4292ba52256521865f00fa01fc4d08e7b112a15ec511865f0cea01ec00f866128ca215c3f58699268212744e284490d260ed4bf094149cf7268436c807900fa01fc2bf8a1b087610a438092549ce31344bd44a438cbe0114023853d2afa28744a8810b137325e4a3b8924912b011c022957d143a0b5432f8951021625e4979889491c3150c50b47078a7a152c2a089cd297e569a32fc65f1372197c4708a430e0e292c52786611ce24f6442b87eb0d3619ec4b14e7180f601e4022804700fa01fc29e854b2afa4d5a513c42924a9238632f8a4f0cbe399c513893b11c217143838a4b0cc601ec03c804300fa01fc4b19477132a0cdc7ab823b115e2144946880f02aa546a733c045008e19b46efc5cd0a411c1e32f830d1275197e94b8df72eda228c94b8df72eda197c224888711221284a8088a9113e1984be488570fd61c1a32fc0471bbe4a5c6fb976d1122118432f866d112a22a42e086cf10ae1fac7388887094219e4ae58e669ce35db403d801f09b204c424a4ddfa52e01ec03f8dde9bef01ec023807f0c7e37da735c4a10e0d39a69d28a1a9ccf540444f4e658d1e5402307c60f27b938062dd86d49bef193434884bd08c1377e2b084bc9ae7171c9f7499987ea5502263c65b08c1131626284c7087e0f9c4cc49c981a64ba4b6048d589be556a3ecc5c10b9223323e2c6612bbd1de62e492de8e9b024406c8f0f2a411b7633194048db7292c33d8a4f0cc21ae6367850790ae13c63f5869c88430b2cb9c430780ae014c2d985a7056501761e7830680b7016c006800b0012001c02e805f2a590cd601d804b2c490c7e14482c2854717ec1e593ea82bf1364ae8409b80c6026c0af81791da5057e04d81770136018c03080030716195c32c84fb0a02045c0af82a31d4e3a2c08280df01ba3c9478a94eb1dca514c78896131c023c4a151c1790135057e021850109fe3bf204dc0030716195c3218461013603940af8fcd01ca018c79280e306e63dca0afc00302be026c07180d91d22102c7b883791dae01942078f7708da0e843df873f2dfa3aba0afc36d0136038c06c80631d163c54207840b00c63b942bc98111e46014c76983dd01ae192c32b84fd1e5a126c23689c9269d026e04d8e7b1cd601840af84632a6e39a20afc0030716192c32b86590ca213f4321838707a6118204dce6b1cd2041404d846d00060de40af409b813639f40758e7300c60db4736409b9d02026c2078e668137018c73680dd06da39ca031c06501c2036c35c80632c72399c77285791d0639c42058e7b0a4a026c7358003081639ec1bc840f1cd23a042368207884220fa04dc0e100c61ae4b1c8ee51d06036c73385791ce2102c73d8525040e014ca87809a840f000c27d84fd008a285c2828e6e81375d74031c6b901d2035c03188d5013a15e47ad809b0a0213eca758f4729da095c05f409b81d2018c46a805300860274984810300c21dbc3a1811b1d81018e00180db00c6026c74b83790d723b9474e850109f653ac74685050086019406b820700aa0a7c1ee814d011a0e4c11287b51d1e1ef4b3f429f80060e2cbf4420781b63a5c00186b91dca3a7428281ad0c96195c27d84fd0a023a24103807707ba3a6c24b84691bbe14947478adf053e3eb40d0420781b63a2400183790d723b9474e850500ca081c74d84692e11081e06d80030a0a1ae406b84fb09fa514c747852514324d3a0afc06100ca1d3204dc6b901b6018c1e896070c363a7a031c1771d8e014c021809d2612040c35c85791dca140427d94eb00ba0184032806301ae000c020864b0b4613c4207840b1ae6081c7dd8eeb1ec23c247a58e6506f20a8c0e18ecb0dee3e940f386db0dba) (ReplayFast.packedGroup 6 0x10c02282752f0a237432787810572097c12d8a3f201a52ec4644781936a011c43b86712f0a196c4c78045061a1bd4021827511ba27cc1f3807b00fe118425e85cb003e242c4ae8341047e1b241418a4f00421e0451a85eb2f011bd637a801f0506293c43b867100f201f417386fd2f0a0d8c32793988deb21dc02394510dea0b7c51f46f5803e242c37a8a230bee01f403f88fb0afe007c48585db0506293c43b802100fa22344c7820b12ba08fc1a0973b0f0628d247dc30d10ed23ce921829123cd23b63278c0891c70dc40bd48d38d1257823cac6850f2921de43b82831276234c37d83571bee5daa469c2831276234ca81887691a7234c497801f11c60a0c49d802100fa01fc3478689041a24ac499857d279a244a470c283003e243c29e85412e762402469c28311c224ec34488d291c301ec03e831691a752ec43b48c986ca1e62461c23f1bb1205640a88e0917f007c11f823b1165228e33c863c902b152c2a08a2a8e0f46d4383901a8deb0ad437a470784c247da37ac2b92e7223721f9c045008e5d7c28f85b72e0d0a0e1418045126e19c4942895d061a263c0858a468507007c14183f310a24984476932712810fce14187070b761764a2083f310ce1fe400f8045008e23b44d089192afa514429e97a511750fce02382830e0e5f2433089af2cd618a446442838e0e16ec2fb86d900f2010c022804700fe10ec37a8429102a1c048de902905062164a3293d9113e1b544618a1d04c2514446b428380f201fc38385f70876010c37a84290db220543809029008e49141f98045237a3f2c2ec88a30b761b1400f87f90ff617f4300853d0a0a55f450e88ff050657f240ac6f50e0e17644518b65003e011cb358814914710a42dd801f008a011c43388630ff2214c2fe8601113e14f415a957d2e7223fc15c88cc8deb1c1c2ec86d9008e228c37a966b138221fc4ee48a3803e23ec38386612f922144930932712992056479932712891c1e40a8707125d221e33f88a28e0f205444383290cc219d4338801f1206178446986d9008a011c50393d91cfa214429e92612afa1b7c50d84d30e0d221e00f88151206178446980472cd6273443f89e8902b205400f88e312fa20544d588d3110e22fc431892190a64f6245fd327116d221e40a88bf0472178446985c70d8a13cc490926910c6221a490c3e71241221e9938912902b25f400f8e67111a205449288b2902b25f44698e67111a171c2f08815119a25e411c833712cd2056469888d110e199427985c7102a24fc34083472ff625ba4dcc6750d3926ae33288be92fb010c022883691a7234c48c49758bc637aa469c8d312ea221e0218045106e221c45b497591a62554443c30d110d234e48c88d31355259e1a2901491a7399c00f888d11a6249647f88e911ca199412c48d39cce26847d889669187198449948bf9cce2492451c4d30dbd226e1869368911b19c49d348878ce2010c022882d02164a1445c8837130520b60218045065220dc46b465fa68613163c397c88843199c28f42598d025092011c6650c4d007e262801f04b2011cb35865f12a22514493894112aa176443f8948803f01ec00f804704b259ac09a8669098a197c03c8023008a01f403f8421144655f449385210a7a157451f85990b4216dc2e8929b076e176446e8887131e0d3415582b51059221e2ec97e32f7e219c3fc89750bfd108612c8669098a221c44684210cbe176412c8669008e59ac02285210ba222fc45d887f1185223612c8045008e228c49385210ba2234a443c4c50cbe1724443888d2fca0cdc614488d84b2011c44d89271371221e2e4807b003e011c12c966b026a131432f8023008a01fc2ec888d066e26e4abe855d0a7a0edc4ba882d8bfe20b4930888692eb010c0228047057e0b0412d825f201e3ff47f7901112d70eec454c04d1b71223632f85d90b920964334807b00f20114023807d00fe5efc4dc957d0aba148429e929b0b32168444685fd0bfe0ad4155834d12ce10a44ba488d905e214c36a44c5898a2234a20895c911b2234a208a0e911b2234431944113e6011c12c966b13a64c3c9ee89b4911b197c02382592cd6223444385ef0cbe1a0412c8611104e4d0c19f889b1bd6157c16a86ff1ece1894205959a913f19949ec44c58cbe22a43408259008e59ac4289261110e131444f88c98bb2223436f489f8cbe214493089cd140e134c308889b9306599444f48878cbe01ec03c807d00fe4a6c443888d9192270426889bc910f197c34086110dc64c2c44d833f12fa093cb6044c5915201ec00f804704b259ac09a86690d16157c262849d0b231bfc36044c5911a0964023966b138226f432f868110b61c4c4289261266a134437184ed098a221c19f81ad02aa1642446c2590bd237ac1cf865f0d02214493088570fc22324308846f087e25bc16a92f31119232626984d513b922a612c80472cd6214499a8945128225349ee8948914739a446644218842233244ac4d50c4d21fe1f3940e84b3096444a865f1282042c4b394771231096612c88950cbe2524085896f28ee248212cc07b00fe096444a887f114612f424e86630cbe19d44548699108a214c9ec8a0e915314f42a094bf1405228e331865f008e283c9ec92f713821124230863f11465c7450148a380f6007c1da8771282921fe43f833f069a)))) (q (q (ReplayFast.packedGroup 6 0x260e0df81bd0ae525f62b3861c8f9700ec02087ca925347048dd85252361233e800902d08d2408a44cc2f7127d21b6bf594488a1b143451947cb88520fe2286c03b008214344d385c712fa2792286c50d119e0cdc168892905de302444c450d934e171c01d804113ca0f9c1fe87cb0f5e143450a886d12ce24a2286c03f00821994286497d87ce1b5498283fc82b704240ad48dd851623724bcd4ed0ede1d0cb7e401f803e3eb24b7c01f26a9117e00f845e8ae7007c2b94441803e110228dc01f0a35259e00f8b9092c7007c711495d803e5da21d9c01f0765256600f96ec8fbb007c3ee4955803e446a13fc01f04fd1b5e00f86d692a3007cad4494d803e50ea4a4c01f29b9251600f93c89287007c9e542cf803e0b3a42ac01f10a902be00f80ae85b3007c16c40fb803e03ea4a0c01f268924fe00f93209277007c9944937803e4c22499c01f256124be00f92b69257007c9564039803e00e2046c01f0119249600e81709243407412e91b69233590c1a3834519b1244e00f845f0911243eb8e944092171b2cbc44905825a06a2481c01f287a196ca1d927b02aa0cfca3f4901856259e202fc03d00bd1d961e4876480db014403640158602005218fc0dd063d02d607080b483ff19fc0ff48ff8cb6361247dc4d11ab91c2e027870a919b199446648c98b6223223f7c6cd0fdd23a62e48f5691cb1984a45479d86821e72470c3bb2dd100861e9802080b7098402d48dd81b6598a227c44f2f8d235e1aa936491670d5445944898ce21222309c17f0c251456338851491a30f045d0470b83861c2a466c6c328e106d636381b491931684a0448bf8d0a4d8245dc693299102b62d580ac91730104a06477b84361dea45bc4d1286522ce122936291375b54273974080db03a4036488d827a041423680132c5121ee71793d890ef17b4ba548738d265d2a42fc05900aa1a34258884f8892125a41ec5990b3e1072416c63f0c8a125a406c9691286042c40689b0902b042c440480d80b20154258868d092d1e1e3c38b64882f105cbef4015850e086400a47d988fe5182246c14b026204dc24695968ac7158c9d842c584be0b123ccc01f25251cde00f8abe80271cdc3e180c300260e823cac37907760e4a3c2c18502611e0e07080e920511e06224868d10191d4636682ef29811bd633a867d1c151b6e1ee8e948d3f00f401d8fec8bff029442745b78d1a19a498b43f388524f7426793350ffa5fc2132c5bf04720ae4132438596062a9c1a18aba854b063c9fe42838ce25712092c141024901fe12782aa80fb0d9ca25407b803e4d3a03cc01f10bd011e1c296e6808b007c02a93928087037c0634021890657ec01a83b6803f21dc338801f05d25e1200fc6f500f219942e084f30d860a0c00f82a507e600844b188e5047e0114368979d10ae0cfc43d8043116e5d644aa86fd00d220f44a486732f762512021c2830042010c4b14045850600844b182a50dea0cdc02188b6804321dc47d86f500f217043388283008e0084bc2865b28f6127436d4021854a1bd4010833700f900861f9867b10ee23ec03c87810ce2007c03d8021008e01fcbc2865b008622cc9d0846126c212f4bc188d0808721dc33897850c9e010c022973906de0d8c37885990b5209f21f9c2a511f61bd403c86650b820a0c00f8a4b120a256411f83412f3a0cdc46b882d2e725b741b7836324fe28ba03ec2a500f21bd49dd8851251a0fcc42b87eb00fa007c010820b0cca132c33d88e10d350fce47d801f120a132c4ac42a5854a1bd4a208078854b21dc3c0893f11f6262433d801f11d20a0c4ca807d0042082c37a80790cca13cc3618671008e216442b93530fd620ecb72843d05a25cec29e97cb0d3d01e63c0887700f20a941868988854b1e0400f807911d2011c43b897928a222e402287510b9a260c15c85db0ce2147c29e86f50cc2545a03cc8770506007c03d807900860084022804700fa01fc2db82a528a24d5cb9c820b12a220dc15a8341061a5bac50d973b0bb61e5450b42a58b6e1bd443b8045008e1e641f98751119a0cdc4a884cb0dc2217415288fb14390a9615286f487e71bd443b8671008a011c1f988cd0a3e22dc45d853d0bfe235c330867b0d36248442245ff90ee22dc1758045008e19c428f853d0f021bd4361801f113615743c243f38f3221dc18686f5066e16dc00f802100fa082c3ec882f07e617fc1a084cb0dc2217436886610f0628722ffc9510b9a25521f9c8770ce20a0c03d807900fa01fc2fb85db057217fc1f9853d26ae2874b9d88148fb31bd43cd885309961b4433089588b6f21dc338801f008a011c47f87510a3e51442cc85b70b9a22cc45f86f5066e007c47282eb0506243c03e807f0fb22144946832110e60cfc46997610af91f6637a83370da91e6637a8877008a011c2db87510fb11e0e022804710ee19c428f853d0ea2173437a862f0cc210bc194879f0aba4d4c4aa92d314551e0644688768deb21dc3388045250a1bd400f890b0506293c4c7895d06821e043c191e906ca0d5c3cc47838dea5ce446e801f1216263c4ae878109961e7c9a98283149e0ae451f8e6714461e0c3478689146a5b9452347838506293c00f890b0dea5ce446e82b9147e52ec00f890b0506293c15c8a3f119201a23c0c98f003e242c4ae83410dea0a0c52788770ce2) (q (ReplayFast.packedGroup 6 0x13cc27b870900361d0c3dd811d1d723b142c3c3c5072511be330846e88e31124a32846f861a37ca0ffc0a7089211bc23881ff1baa328433c830d1c3111c66568ddd0cf226ca237cdf5199219e41868e6083ff112405381ff190a366433c830d1b9107fe05384491ad2133c649830d1be619ec67f40a7889211c40ff89e3014e19fc63a8787190d029e23889e303fe029c22984570892193432d843d0c8a16444248c8718ee134c2c38c970cca5104262885710a2326c3f09261261611bc64c45878b8e249c64d8b650852219c43187f910a6161c36a853d0d82497c1b385a10ba249ec481cb39066e3192424c645087a112422b80a708e207fc4f1859109a222dc3328903109227a464689271915240e21e942b10a2115c322891d18f6249c63f85bb0bb21b5499b81551206318419b8a8b166a06ec2e8817b0a4202ec0f1893a93d310f423889e309a222dc33286450892115c05381ff0b22196c43f884925f2393c2ee85e10dc61f7c19f89e9196211bc65749e9924e2f449f28c6d0c2231622c8cc8f193a32042c8887f109219942ee832919660d6465d44c5898a2d924f1c1ff08e2029c22b8449087a07ac6448c9518f25ebc43f86650bb2328c4938ca683ff029c0ff89b3861a07aa430c5dd10fd07fe23880a7061a07fa3c3c4d11ad107fe22b84490cb610f40ff83290bb2278c79987870cca26cca2881e513d237444f78b9509a624ec43083371ac205ac4a649e988ae07fc194843d0892278c3c38665136651442ec85bb09a24cdca15884902aa21444d88b79129a1b5419b8d44936726cc7014787916e5f243c38dd093c718a433f85911ba126ce4248db68b231344a198c1b1ad236520ffc4490cae196c3298f330b2226c46d18d9519d6134433f8c1b120618bc3328d451b6e0d0c0ff85cd03ca179c56a815512765a2ca8d459188ae112432d843d0b223744684867f1366380c33288cd10f60bac61094351ac126ce4f7865b06163ccc11686570ca619142e6979703ca15a449d808d037e02e40bd85e723d91646326843d0c8a13446b4943325f2199498586df0baa11cc48185910c220b441ac8d768b23347c1ac8d2688e75d2c5184471887a112432280a708e216442398dc712c70c34641459189a613446e944738c8a10f422480a708e211cc2c893a90fea21a44e98963260e2d9467e496393d234ba2c8cdd313e227d4709867f0b7a10a42ec934310ce21a43fc87130c02161c27784eb01ce08841e68147269511ce322843d0892029c23884730fea5f9c70b830d193d11ce22984490c9a191443485910cfe50a4239459190d24c2c6f885911bd111ce98584530c9a19142398e171c1a16462af859088e719fc371833f0dbe4c2c32d843d0c8a20cc3f887e108e61bfc4f1938127ca0b443088d2888e719fc371833f0dbe178432d8c4727ca362c3088d3288e307ac6ed8dfd1b5e19fc52183e7146a1fc43fa87e110d2503c98585d91c5638c4237c6ff13c50d662ad9796814f0d6421e865b08922874521867508a6115c517886510c621a43f087eb261e1c4c51a84a109da13ac237847108e61094074839f077a04fc51180a7275226cc4b18c690a921a824b1c5430d41029e25086451b4a4f4470980a7268214f42a097971c09029e2f389f7089a195c32986450cc6381464f85cd0a42079449f89631276029c20e4a4389a613546fe4a238cea28d425084ed09d611bc23880e9144528fe09f81ae946b37f49d48dae945f19d45178dfd09aa4ebc37185e1067e30ac9f28d6f1467042c68b4a2f8cea134c36f86e30bc20cfc5178c2327ca358a517c67509a61b7c2c6930b094250ac26187fd0fe213b427587e101d2541c2388a23877a04fc0d7875b0eba1ef439f83a32dfa0de48754a1d9ba6365c6ed97e70fea21a44e98a0f067e178460a93e50d7335540858cfc86b3112432d8a1d1446198422b865b0c8a28cc35c8d9b146a306451793e506b22baa51ac87b1a0128ce330886510c61fac429944127b25f246cd8d9d1b42390c9a04a2f8d723564515c10b1a011ae633086750942134c36f85810d71288e5118d4b021633c2511cc0915b5287633092f7089219d421e88b7288a196c56e8c0919e6042c6a647a986ce4b1a1c6c2470719017e084813f06364d340d7400d8f520d0c1a38bc4801708c41168274801300340058009000e017ca964015802a5a0a50dc03b01c64d2250bc04d2ace0efc9f04a1582820efc78e4a0f8cea134436f4a078666563432c82f712c516262c685892f45280e26889d30dc61b943fa94ca93fb1744aa249f3807a050c073870c8547088415149ed81b25d04b6149e9868e0d0c6218b172cca361a4f2c34529b52776340868d096211242db853d060a048493243238c760c8a4e9c4d110d2534c4e9885b0dc61b9441386290b021b3c69949d389a221a4adf885b13ba27944f486e30dca18a42c086cf13a634ba4f4c4d110d2533a4f2c4d110d2209a4f1c68b12ea157c1cf86c1093a11ba4eec4d110d2209c26888690dca21a442d84d10b022774a6386e293bb134443489c11a51274e9af8cfc939b1a0469449c18bba2bfa3aac7550e6526f61f392d527b1088e1119744936b10e4b0b49afad1602fa4d5c24b017605944f149a787be10ea4d0c2ef0cdd14b6296929c932b0ae4b93498f8d8e36424c4c351276d) (ReplayFast.packedGroup 6 0x16bc2d2841f01de10641d486530c9236b47698eb71dba138c7738ed7092a05440468eeb0d96298a775c5a50b3a0b8c1b886229dcf1b2c3668ac69d6f16bc2d284191da63adc76ec3711fbd3ade23186cd09c6134455c8ed71dce3b74b348eb69dcf1b3455c834315493b5e2418fa102fa3c1418d8f9097bb0d0c1a28bdc9da70dc47e74ed19f9e3cdc2738fde86ff0f0c1bf411387860de40894ec79e5e138c7954ec5adae564c4704ebf8e1a3ae69bc96b89d5b097c3a64ea78b4a16bc20c4e9d84de5cca74dc04f0096414a74ac051009e4582748d5590f293a3e22083e128453a3631f864d08c13a2e0c884909d130fcc0984e7d854239ee112820a9793318c6498345179139a6a94831b0e8a1eac19c4e67a8f200e2721caa1068e29d2717c693092d38aeadf97a9162922662f686cd24f62524327974a8fdf0d34a1a87ef2bda2262711c13f027a428a50bc301142d0e3e23683f5071d35066a080b28e0f1c1c490d013124138161eb843a9bfb0eec020946c973f03dc68a4321866e08ec2e48b9f064137de2a1977086bf034c2fa835f0f1d146e37c851a9bd7053c07e87368efb4a3493082eb06861df26edc5d91bb135b62e48d6c9bb308ec19b95c89ba74c349934dd1889212bc23047218d8e10a41f38601105e4c3c390926892df014c4b74db987ae557a6d7c1c903dd36961e481d89b435b5cac983a28157029405582ae9b3b00f4b1b4d9b8a2e405cb434d91828e4e220e5c5170396112432e4d8581e6014c0a98736975b17d49c54ba98bea2ea250ec02f175927d64fa8a1c9447073c1074387870e288c1db4d5da09640cc824805107763ca26a6d1370602479267fc2eb18bd32c6274914e995f313c1758c6099330d041a28cee943b28745b54c8b9aae133c6b244ad879212b2644c4e921f931a6078808c9857445c832915b228646ec78191be985317c44694b9195b62e445814c238b3214ea60cc38b2b76000c9d64bad805a0be25d5c057045202325d4c0d30f1d2e9e94395be974b064c0bf83749743167c2cc805300b2108a5cdcb9b09a2134c6434b9b992a13546444b97995a32842678c9297235e445754b8faad2494a5c1c5a10b320ab41b182b296e731b41a18c5896c709845a9c5050de52d26042808b05cd25fe346897e967b452c8a785fb22a92cae069959a95b72b6c57b84cf15d12b6e26984d115b52bfe8ca900b2d76418a55fc4e709ca4942531cb03163210a456c4a4f950e0d1c5374a1d96460d1c5a449f593ea2872523ca471ae234641a08c2c948f291c5f9834719a1291e1a2834317bd28d65238a2f146a292e5178a9e948f29cc5e18a4386862a1251ac347158d28be1a283411565288e01a803705f128765ae8341166127d61a28343164127c61f3978693d3161431684c293c710a4a73425384a654524ebc9d30fea5f9a379cbab0de60cfc4f146f396a6275c5b186f3175a0d0c5d589e396e62e6c3798bad11f62e3a4ebcb9b171e2eac5a989d702aa520459e49d78de62eb43409511068e2cf4a3b8b2a8de72e6c4eb89e30de61bf45d586fb17521984bc588570fd61f845d384a12682396c29e8ba5168a0e7ca838b8e93c75b2c5c149d9899e4d042fd97f08de71bcc26f8a628de72d4c37992fb17511bcea1b8ba513b257a43798b6293b31a5c9ed8b2b286e2e941008ba70aea150ca2f91e68de71bcc37d86fd17362eac5d48ba72956198433b85d70a865f243e2885910ae2e0c9a987eb0d221124aee46f3a7b62cac37989d786ae298a379c52326621bcc5a98ba70aea2ea41a08543248525361c5800290930ec41c4480985ee05b41974787869e5d4a384c2ef00f919be331950a8c7b34c467784291a31164e4dd8a450852284a2c8c37121490fce044945886b34af41ac929c85db3fec1fa90fc83ff10e416b80cf02b320f431140a78cca4f4a00dc159014e0fcc65680a705da35c468c82eb1b6237fc1f38a13003607fc9da84570892113432d843d061a07ac7998661061604d458181bb0b22133431e8ba3066e23a42c98851067e4cd4ba381a48c7b07844d5893a8b234f1431387f1066e20ec5d184f328a238921f9c15905da006c0ff80a70cb610f41f98da719de352426782eb190a0c346e48661119a06d46dd88e90cde2df2238c0e70946127c9a543f382b2171c176801b03fe029c22b865b07e618f4238830d0b223862238c5c705da006c0ff80a708ae195c3268653087a1914650893d18be31cc66184cf27ba0bac21487f3266a11bc466916b0ff21ff4c008cb7016213bc2e881ad24be11c40bd853d1a9e17542fe463d8e120c344938ca118be31cc65b82eb0c791c262e38e19198e16466c693dd0fea216c2c8463d89e6199431e4591a8821b5472583370cde2efa1f9d4650cc212842834159803607fc05384570c9a19146e58e1b1c724f743f887e10fd633241868e612a0e0fcc250839f1cbe056435044c98b7a10a440444718c8a600c2e8852103c624ec05d816502f50bb6053865b05da302458f446f8b8e56e49ee42ed85da006c053865b18122bdc56c93dd0fea216ca328b1d061a2a72176c0a70cb6302458141598a7a2e5cbcb8e4c8037029c2248cff014e11246ea8d9907ce276c4eb89d91bea07fc9da845308ae10f4649847110ae214499a84c902aa25346ab846f05da0bac0ab81591076))) (q (ReplayFast.packedGroup 6 0x764720873d26f20d248c192c3227e3c0c754821d256a0afc8ac8e692b6a0a9c8c643499c821cfc3ae8ead2a11076675690fb21b642cc84e909321fe3b741e484e903b206bc233875d0ebe440c3d3937d0dda12b4a4090e50636356469e93d5067506e61068ead0ce2052c0dc813502060bcc226950505060474953929d0e7e4b843ae95092342469495a8e952d0106e60a5820d0db23ab433890fb21b642cc84e90ff028e13a40dc875b0f5a0d9c09a948121ca0bcc226828306364a9c94e82d106920d2c10090c09dab052c7714c6b832a31aa01ac05700693ab607380eb2341005687d90b32126430487280eb00293a2608f96fd028a44d2720c11f2dfa05148994b5381ce424c85c90ed21ea04fc10e88b884bb09745a94591a012038c2c8486faef21d6a2c8d1592226402410e825d0e5a22a2030c3c11151001e33885f7000e3b1c326801b0be20dc41b286f0800f17dc1f9806102f6001c1ee84590876035c079808f0b2221bc76885ff04424454774919490df42d488382210a624254877869f827e0104a704591854a1644768918f20c64614805828b1d59164615a94ff20823fec75690dc811f083435e84bd06ce5b2a007c4d90979001e03085f7000e21bc0478d5d28f6381406b80f3001e1a7c85a8ed50b21357632692db0035003e76980e7220e08840079040811f001c030817b0bee0fcc152840d003651ec70280d701e6023c85a91ad044214c48c291a7201605141e6825f1b39023e76882b5011e08847fd90dd208253fc720408f942e023a437c00700c217dc207840710de3a2434f90b50bfe357476a45ffa226460c830900901ba17fa744c0e71d1200f40a1811f0e861cac7779031245e420c12f85569ddf0884298806726920f349254e8981ce3b742988ffb220e00ec1108e89269521be437817a800f0d9c0034ed584423b5482f9045079a22a276ac22100963bf41e6900722fe44442ffc25f012235022c8d1a9234a3bbc889451381e602940c9967d1c0a0d6ca828170801f3b740078508806b255401c81c71e65003e76e80010122003c1e68ff6801f012c9a540078bee0fcc030817b001e083420685f12ad65b2ca2d864f0c9a3ccca3d929d07ae381497085ff01ae03cc9ce92e9258e05c408180070d3e3a5495a8513006a3bf41e683c1233100d67f6903501221642003c0352a46001a206c2a52d963b8a106c30d0e01023e07390ff207e43940a38ed4800f000400380e7142e3a24110934b028e3fdc048903c801f01840bd85f7056a19c4207840d080e21bc007807701160ee41eb84612a0a193400d853309be1bb45d9802f011e02ac10680350d3e3a5495a85911dfb3c0c08f87432692286c06e8fe4806b039c77e400f8bee01840bd886f080e103420783f30876020c03880d7006a003a2c8c17b1fda529477f90a4806b08840bd82b5061a0d9c38086cb168a137c374878f28be00d45d9808f1dfa1a7c2c88f03023e3c043a1806720b53c0e0a2813d22213c06aa1811e8b2305ec7f694a50b223bfe81a825f0516571a77eced11dba142477f90328a1314240614edd827e051c8484e89879a0f048794bb3976605c201ac671006a0454a8284fb07392eceaf6893b122521be08681911d11003e06b8083056a0c341b38701168a5b2c3c7967328be144c437800f2a46285e81f80911ff1144e95a91a523360efc75440618bee0fcc33881772c0e03e4764807707720f441ee864d089a006c5a285f100c2563c96d86f10262133420785130cb63ccc94e8dfd142e023c05f4513844214c45d990b10a26357606e9062976714c40738b7b028622a4794910a96f7427c84a910121ee3c0c8204a179dfa039c437ced101ce43fc860903f028e3b72030c5f70ce23b2400d960707a22d1432d8f3302ee01dc226864d2c1237441ee83b901f20fcc1b38135253a516cbb5840f16f608846fe80bf011e21bc50b8e950a26018406e82c120ae413c73490588a2700f445491090a26444250bc03d01ce050c5d988a91aba410a437c86f215e42a484b9087214240d485590a70082050406e8a169bfb5b6c05d893a90df039c05f808f1bfa04fc4378effa076005481b486f827e039c7298bb3057221ba6fed0852122422c819908d028e37f25bdcb7b1da63bf695a906101ba3aa25bdd09d216643fc860903f01ce051c5bd4efba20e3af489c4ef5828655d4ae14ef382865ada033c05100cd3bc60a1811f02c2049a777c4672cd13bae2fd82b5205248941628b3c9dd30f1c4544ee781e63812771c10d02693b1e0df843b1c0a3b1a76ec2891ca53b5e393800701653b561458e52854f0a04153906101ba598a769c0e71da3050cb54811e9d93581cb048ec787ba11825bdc28916f504e624581389c83097c7204ec38602048a754d0b31152444a333c5d10cce497a753cf6705aa566a0bfcea902fe3a9c2738ec29d4f3b240bfcea91d4e05fc7688ec71f8e13a47e983d30d7a054c75b8ebd1dd13b1e27284e71f860f4c35e81531d6e3af47714ea99d4e05fc7688f271d523b1a5cbcb9b172d3aa61e986bd1d523adc76a81531d7b12f423196689d6f0f4c241837f829a12f20bfc3711da63adc36585af0b4a3f7c2718b911fb2106420f8dfb02a2116402c80ef02fe06047678fb51d7a02347868eef042a013409e837f02f23a1a75bc1bb06ca) (q (ReplayFast.packedGroup 6 0x116425e94510d2621cc046857f05e60bc417d852106ea4a542cf833f06a6164405c80c90e0e2e0c08095ad084a23fc2668a6109d62e9c3ff8bc116fa393c5cc459185e20bcc4aa83b3071115fe0a983e1097a17dcaa68503180a53047da8ecf1e6e050c08f87430f721e541da8fbe802b001c11a85f728f63dbc1ed92792dd617bc28780150caa16442bf978c802b51ec00385f7002915f63388235254e15f2393c84912a91bae4d7968b00e225522c8c6eb0aea164493c46eb8bde14722bfc64f0caa15fc2be83990bde17fcb4589548d3f453caaa91a28bff17bcba545958c9a388429a893a8b2301d41cc89548a3b193c1ed974b12aa0e041cc941b0a750b1600385f7058a0f84225c153011d0b162fb82b5000e0b1428e86bb0ce21c041b8817b0a3e118432d864d1e6656d4225857529be5282225c5f7056a001c162851d0d7619c4380837102f6147c230865b1e66112c32b95050d9614440f2859127e601dc49d85f123d9164636585eb23da256228fc6cb046a3dbc1ed953324f25bac7998e210bd6143c1cc91ed12a9147628e80ab889a112c326801b2ede17cc1b3837128aa05ec63580ab006a0aa228ec2350d7619c425683e1180a054c2f784bd10e61d44380836706e20234953859502f6505c1798170895b08d435d947b07b654cc93c820d2dd63ccc71085eb06160d9c1cc8955282e1c3a1afc1431e050cee2148f6c858b001c11a86bb056a19c42fb820d0d960c2c1b382c507c25534602845908a612f471b80090d1e55ac953847b01da0bf417896af2b361482162c5f7000e1aec185820d046a19c415f8f332a66118432b833b001201dc1628f330d96001c05f802f2a2a14442f889ae8677021403880b92dd6079449d42c58176078449d42c181ba417215fc2350cb651ec1ed92792dd600247108399016f02e44aa4015aa663cca004c57d1c420232003c2b5000e02dc00a8b3d00120afc2fd90fd020e04743a1872b1dd50afe8189107020e04743a1872b058a48ba004c17900110a9e338947b129a19720dcc059079e023205bc175001100561b88009800e005495582b500122cf4153910725560ad459e81b92d1900260038015255602dc0bb84ad0bf643f40a190290442039c912845904be491400483c71b3903d676890fc802b005405b8007067603d415f85fb044242b489e910f027a45f422c92b905810afe07a833b002a02dc0038ead216644fc889813d2306116495c83671152463415f8e6881eb0cec00a80b7000e17dc0738459041a0d9c07a85fb04423b4484790e9009a1a7a07ac6d91da603d21a5ca2305774a7479940f581ce424c86d909d21da439487d813f00820f0c18d81af01ea1d6c15d87ad06950cee00a80b70d7a001c2fb84591d6e08345a2836729020d7c95c833b0bf642b48be913d232e461c8c8810706f20c6c08e82d10e8614fcb78433ba30642cc89f918d2336464c083831b023a1d0c3a287b90f561e5419c833b04b63c6a1afc5f706ce5204184820d0d7a3adc5a28153000e19c40738ed106be17ec84d90df21e2435c18d82d10a7e150c2928d77217a4a7428f435f856a436c87d909d21ca0c6cb659461026a137c1af91032bb2139c860828717e5005605b8007056a17dc0bb850d002a116410692b90a39005615a8007016e05dc28680e7002a17ec11084590b221c9c1e38ef5204116467fa908f21d200ec026813f29c100560bb80b702a6001c15a85f708b208341b3850d011e164407383d3283e3b448498ff921da04fc1fa8015253a2d4a2c8c6eb21f51436184815300aa3b54b3784af031a040404641b98e7e1d740739508816f001c0dc850d016e4aac2c885fb044243f492883cd0e4d16469559031220e39047788743278e1cac12f8a27295902de0dc817b0bee083428681b9000e02dc961851d8a3a17ec110910f200a42b407188a88a3b19c475690b30bfe3aa42c88053014a4ad417d929d038e24ec95340b7816e17ec110851d0e4e0f3477a90248e4f050c08f8743007a039c454934922463ffc12f80088a3b08840738ff521f23b74847803b079a5a6205bc0e70a3a39043a1872b0dd63bc421484e9245240ac12f80b68dd73bd4813451d81ce43ec86d909321fe3fe476e825f009a13a41e4803b024e4e1c3ae95710e4e11a423380b321ea440c20a8a168a1b001c2fb81b903b24aac073850d0bf6088487e9029244a49440a1825f079a00246ce450d800e17dc0dc81d9095b4aac8188ef5220d076610681d902f510363389505129a565a0ecc14b081906e600382b502ee06e49558b3d01ce0764153c0e70bf6555487e41d9aaaa441a0dcc177000e17dc0dc85fb044208340ec82a7221e4b0c856917d227a04f4160c8a9058239a41b39186854f039c76880e70d96088484d90d721f23b0484783cd01ea010401f800121d242dc02f845705fa1bac86f41d9841a1b2c338805502960a9c0a5820d0d9619c409a81370066040c179844d2a0a0a0c953838b045a4b8410780030cba0d9c37481a701da54fc022825707720764856919f22fa44f48c38349828a39a20ecc22101ce548c87c90f1217a051c02885250a1a4d2a0dcc177000e19c42fb820d0d96076402a814b03720a9e224869128f60e2c001890b2b2e0bf409884dd2eb60e0402e89550a3a028c04e8599083d07662fb820d1d5a) (ReplayFast.packedGroup 6 0x55dc214958a8a6b0c24a288053168a0d2cb6d88d72c8a137c2f88419127e040c29a871f21a6428c86884e70afd1c7e768811d22da45748bb8e7f22dd14d621880e90afe45da24dc015000e126c866871f0a6a1c8e1b892068a6b40644ac85348e3f05e40bb859522e255548a44535a19a144676891708937005422c8453000e17dc184830d061614d41f0954d180a38dcb7185030d26126cba5808d037e040405c85931efa0bf428845938d260c241868e3709365d2c338820d0d9615f439382fd0e4514d600a8459000e14d42c9901b176643540ba8b528b2714d41858309002a116400385f706e20d9c10688c702f604046ed8441168a0d2c2c98ff12146422481c90c71c4602441628e528b27231c6e787430e563b44801916d1332415229ac015000e05e40bb85950a6a45e459e90d5144e54f4b46453582ee05e41858309002a001c2fb8367041a14d4257941f0696164ca3084df034d164e1b38593214617fe8449099218e42ec1808ede8b27373c768873d22761c7c82a45358bee023a176d6cb097900562fb964f0462114c185836d06de0054611859305da468c87e87831da10bb6118801501e20db4229830b1846164c0bd8ddb014a0f84220836f06c6116429a85ff2802058c1768035006e39f22ffc2a105d9164e029953f013a09bc2c98f328a6b0394074900a85db0b74768910721de425486190f705da04fc10d88b885bb42d488a91671d86463a00ac36f06da3504439801501eb03d48d1401586160c3411885f7002a0f8460296e30d260b7474a931a893719c42cc85a505fa148216ec5ff059d005611880151d2a08c41a580570616116433882cb05a60b3c2208e8f0412193ca8a883d24bd0aee94a927f0c9e0aea00ac36d1a8205ec1b7836306160c3422c84530a6a0054042807105ba0ac49d1849b1d6e533420d449b8936136c0d4449b82f619c424d848108f6244c056968f0e9a4fb420f474d9df61d34415857e8937126c23e841a9057139c57f449b8a7219c4489849b099a20f492f874d8bee298c77d8e2b0afe219c21492d115a229d452d8aa1156a3264415457f8afe07aa00ac873046217dc6ed82e704ae00547688ffb2082439c3a690c2901b168c378453586da35040bd8363061608c422c8671059651dc1698b830882497cafb85352a2a00bc019824d2d8205c229ac23106da35040bd82d31bb651dc165836f06c60c2c18684530ce2193c94a8ea902ca06a4266853500ee164e4aa83ed122914d624e85f700f612f477d806f0b2614d440693d10afd3aa62208e3d815a51226a0c5f708b208c418580f71c7a35040bb836f06da1a7e8d1907d21fa036c34f4e3d87c25534a28801c9a830c2c11880f70882350471e8e95841656d4720c2f11e6538f61659733014651226a0c30b046203dc1b1817706de0db422c85f71c7a0b9c12b826f0506350402284af026935066a080e91da2427c82090e721ba425402fc09500bd38f607b844105965ccc00e802d01420ee425782b3026a17cc0d08b9109c249348a99247210249748f283790a4a36823a6c2910e9938a618394488bd703a42f54e1d8dee1c026edc055029a3b8c257808c9b9f5bf408f8143221935de86a901b16a72cf4083811d0e861cac3dc8b53240d154e1e183928a9b154c2a685451c79155e814855720f9350685a915b22ce25e488a4c69acaa02cc0489078802b418c80580910029308e0298c68976743548bc8143023e1d0c3dc872b20362d4e90791ff07960fd48b296ce944f165459e8a17a9f641ca00ec01d017d27b64f684292a3d283639e93792d8525ce5218bea92b30364072906e929b5bf408f8145223924be75c873c91ff0dc41b691f706364a8a463c8c701c203a480c48c7a00603948b84877927e4a3a297c52f20aa0364801487390e621dc07280df1fc921de80280d920b921ce07080e901b63fa2424d10b22625b5c82647ada2e245dc88683cb11511eae43781b08e8b5dac5d945eb81b641f22a8c55103d51656a7e94f920dd15462c885530aa21654abb88a922191656862908921460134711934b118e283419b89728b2345dcabb90d28aff150c70e4535949a23645248ddb12b514be07080db1fcd14769828f6c8a2345e486a91b50286047c3a1876f0f7247fcb368795238e14bc90043958b76198471442c5a1760a4481c4007861a001a00ad00b216a350488a4007802a1934162801b000e03261b29466800f005400d85f7000e03242ba865b1e6614449f9807703ca24ec2f88394819300541628007056a17dc00d85eb0c9a196c7998535019216521cac6570ca65a2cbc640c98cb63ccc00d94370c9a0c2c94a96af1b9e105420380b90201005600382350ce217dc00a814f0192193c17d81bf12560e54aa68c0508b224bc6118520872b032400a85f7000e053c11a81bf0c9e51ec93c88770e1d032600a82c5000e19c42fb81791d8e3ccca99846107c2553460295570a0653047da8e871f3a3f3c12f8394802b001c2fb801501920f8460281530a3a0bc4bc184bc8a3b0324162800708b215fa064c015000e0b1415a85f728f654cc79982ef07b65bac1cc823524f254cc1ba830b019205ec28f836102ca17b428e40c98c9e032403880b681930f6c387801d2e9647cc05f4015800e08d416282b50ce217dc00a849d07c2553460281530bde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc348813500223b448b9913b0692207a052c0a50146001c86a8007014600544a6873d0ea617dc338805f014a03d406b817502f2447c80d914b11fe024c0ad40f581e638142078d5d08c1035e052805f01460054003920b22f2435488f9207079213a40828487016f119c055c469241a105490040a580be005433885f7041a02940798e05081e1184326945b06d619c400a85f700be028c10680a501e63814230840f0c9a516c28980aa814b0dc437d805f0146005400385f7015605dc463830906ce0294327864d0dd21a3c799947b069654cc38f80b703d655dc2c885432112431c85d83011a21029618480a50d96014c39387448157014c0bd80ed013a54fc184830b06ce0234055864f0c9a3ccca3d811703c20b72059c5f70146017c0bd83672a7e0054055d76b06120274029964511ae51541a5841504122d1449d84ac810b03a4218842d22d244ec40f831b1a79017e33885f700be02cc0558149010a3b1c326844d00361e1496d408580be02ac0a480b302ea05e40518015000e06ec0df8131061200cc08182f32a0a5a741cd90d52036545408e895904ae1d0c3958084815702cc02f81790146005400390d520e602ac80d40b386e2017a042d64101660244828405f8146017c003917921aa41cc06d8ed080bf17dc04283f3002a19c406b84612a0a112409a8671002a035c230801b0c9a0214051800706ce516c203805f02ee14bc07a405f872e017c06d903920e2411c83684692cd1035e2fb80852c1207642fb8085014600540038e0501ae582407ac0f51da23fc481c8edd01221422055c92f129902160518015000e0b4c00a80852a0a19c423084490cb60c2c09a8f33000e028c2ca836700be05dc05595b501ea0afc7688ff120723b7486382c513d903d680190a31e0603d202fc367072e3b4486290992072422402f90c6872f44ec851916920aa443440f894d012a164a042c0070146005404282d38b2a482c8bc920721aa0a9e2749576810b17dc106808502f6028c08085f70df60b4c184830b0a3e0a9a169c6fb0d9602140bd80a302020e2c0018457000e165400a85f706120c2c0ec851f03721c7c15f841b0dd2122417e82750aa20b4c27490ce857f165476890cc854f06e45a2834a816f0a8405b92028543139c274920881eb428c82a892f023d02de2729204810b115c00380a3002a17dc0bb820d0716000c33886fb06120c2c1b380b7010a0a8407a834b04160bc495342a187b60afc2be40858d9602140d384dd0dd2103409a40858ce202149fd40f58b2a1c7c76885fe816f19c415484ad06964a9c5a2805903720e0405b40a3802a19c42fb823106160db41b1836f01460e3c15380f51b720a82153c05301e2308c17396db054e05ec05294011276058ca3d82dd872e00e2153c053013a37f4137947b054e3cca07ac36f06c6005433880f5054311843269467003503d61b6836f01460e3c1b1830b002a0a840bd82dd02ca058c07a8059070201744aa803903ca3cca07ac2dd01ea064420d42dda6ea03d643980f505ba3b447fd90412186439c76e829113d90e3eada8e412ec90b4e768838e85772afc5c742a188ae028c1b7836306da0c2c11880150bee05dc07b8b9f0372095c13780bb1e660a0c32782f10416519c15081a12f8a0114153c39712a90a86098849709c22e4428691aa81470dbc1b1836d061608c400a85f7059651dc16982a728f636e40dc80a300a654fc61182a102f60e5c1cd80a512aa54540198c6b139205c2153c64d252a006a051c2d305020dbc1b1836d06160c3411880150bee028c0bd82a70c9e1934799947b2a6606e415d853502ca058c20d85f5083a06441c180350a2114d620d85f5083a13842d994bf0a690aee185823105a60054153864d28f606e41b78363057617cc15985b32891144643980f505ba3b4488090411dba13a43d542a786da028c0bd82d328ee0a041b78363061608c400a8671252a006ca3d81b91c7a05943918ee30a2217d420e82a707060c1c4aa47239d16125a051c2d305960c2c1188015003a5ccc01780a30c9e1934a8a839b28f5028e1659733014608c418582d306de005494a801b28f606e4a24459386361cf43a9815a8a6b0d2c15945119d9e3a1c7508a0d1d1114366158b7b1d121cf43a193790e921dbc42494ed020a4784b3891d889371684126824529310e3e96191571d363c0c3f2408f81ca036483e4085826e0bcc4854015800e19c42fb8453002a021476483dd07e63b1c047917921aa3bd480d4085802a001c0428723000e0054042838f219a231c288438f802a001c04290cd23de126c0bc81772a7e45c48a48257028639a48fc8367240d021624d8053002a1164003853506120c2c04281bf02ea0dc404683e11aed0216185830d061214d424d801508b2114c00386710bee05ec052808507c255346028e372dc61d443498593174a05c47be8114810b126c29a817b06160c2400a8459000e17dc5d98367041a14341c78085011d1c9e3388283022a0754394438f918e11045a2834b0e3e1c9c0ca8ed121a23fc48649089071e432a393c0a5280251dc46b972102e21684126949905051c7e851915d22ee086c3d6457f814a064c0b845358936005422c80070bee05e40bb953f01da5144184830d061655342208535041a435459e917923fe480408380e90286) (ReplayFast.packedGroup 6 0x366e19b8ac69b0710a47214a4b949628bc40f8ac69aef289c58c4a738b425c52284c0db0a1125ce4b98a72816711a40594d6f87ae0f441c449b58b9226d2394c2270e51359e6a38dc7021633b26b1c66129852f8661b8be117ea042c6194c9999322c6a190d5bb2c161882188c79b10a60c82187c311061d3576322864d0d81353e12380389a8308849a442a781b60a9a688c0f9135d33fe9ee87f513a528ce5198d6e99c3173c9914cb58b3e169c3114c99958a042c5584c6b9cf232d2615cc4b26e2363a611c4db127e1f92603cd3b02163382602ce251ace042c6874a33946638e25dbce331ad6042c6894bb382162a9a5d8cc0b193235225d2cc490bbe395a5cfc5e52e192e3e89691390a4a44625c1d24d24ba14948f24b538b922d4a5bdc3e107ba18825a9c23b07fd2cf6826828922312bfe70b8d631c352afe1f083dd0c49298e00183c707763eea4a9c52512a5290e02980590835289e560834514fd27a636a89e90da5288e2f394b6943b17a406594ae941b4be4985466b8fca167c335430f861e0232505d42b0ff927f6276871313a527b61758c50936b1704379499989a22bc24cacd87068634ba351c0530d4525762f9824f044a0aca4acc5bb260638024a6c5bb268d11762dd845d1c01207e40f834714e524be9418287051641a2492c3bd1b41244e0858bde9093025442448ff81e659e2463c37907760e9245cc4e70361226eb5c9072802720fc009874e8187564c061485581b606c2424c0e911351b7633b86dc8ecb13a43b240c982da0322415ccff18e5207e1a08a428fcb179c4da41ff8bd207fa3e3c5bf13290c7e10c831e8afb15f475d47ad82863b72300c22f1b3515be2b78600889f0fb4227407987ba01e23d5c4db1415111e3318446854703ac15147858bae4a223c1c69312b909fe366827e81eb03d491d476b83525c7c08680388b5f16942d784228e73068423f81a685870a2c06e80c70e720b0a3b1c4db08351d363ad95088e8b03a4b3340e581ca1f1a2ccc5b303a624fa26ec5f509b9148648c85211b1a0d0469a45219232312228fc51f0a410be60858d02855716642d082aa83d307a413941d1ad360be40e8827686570cac1b0470794e6290c538460183d227f20e7c0592d1e0ec40e7457fa5fa1802290cdbd1b6d10760f185208153037c07590728023107400885f71201004600882bf286e10742bf93db25b6192c2fb82b1015115fe15f801106ae527a28cc143027e425220ec011057e4bea1b5c9551e650b0602e9697083902b66d785190b69005633685d11a9d00460088583002a1642008c5f7015a0f74b0380108203036c0708fea8023040434482bf0d960c3418984df0e8a0d941b18351002207dc38341018cd21a2416082bf0d960c34189946706c60d4442a8275022a5a6cab040ad8d7e02b2064c16f05ea00e2056c2bf0d1219a405682c1013e137c365946906a20d8c7a194a6815b19a406484df057e1a2418982c10d96519c2f8835106c602b47a1836b020102b60568153088210743b5857f1e8604523a2c689057e519a394c1cd04151c9e54d8a55066e2a22244c489241d1c1e3838a548d3f44e488f85fb226112268e38525240103d62fd9242814b03d405242c1802a0b7415f868928ce0d8c15f84b9019205ec94b82c10bee581c35f869f29f21222064c689057e032238fc07700e612f2244cb3d0912555486a91070bf643f2384d763241d1a8e078807a8d4310b486a4489a55645e20ecc5d705a102a62f886cb03b202a406a859f006237ec6c084888bff027c05f4595abda202473341e18cb2195c0f04593829a3b8a2c8c153062d160e0459562891317c4244457d9fa23e12112c225144509f62cd85ad04f915461ab81a48a9b166c2d6827a8a6b167ca31452f8b325e6228fc54b0a8636ca289d56b0be65eca288c6a10c521a8a286d69d124909ce336958484db09cc13644dd855e16cc20e44ad82864d2a24bc03912760e22244d5a11b0505860b0968c88af03a4768444d8b7616fc2c14431a8225cac71f442d82863ca20b8c02f02e1003e1ee800e881b089c51143978a962ec21b5c1150afd0d26018973685e714fc2a58d2683b3106c1e981d885db000c13a8e731ed63de45b18f3a802319b427d95610cda13ec0bd811500210b760a984bd05a7022c18b42c587ba581a160c4df2c8905c60198170857f1bec1b3800702a60c5c04582ec854f025428441e1822e24da0e7c1cf007107662f8841f0253106c1f683b681eb039c2ca40a5814a165206bc32d2c3d02ce09f8129035d029607582c081474b249bd96b8810b5b7c01b81c72a75017e020934a802328740b840078bee19c400380150146017c052801101ea02cc00d947b010a05e4077814903020c34a7181310612301c08182f32d3a06e486a920f2036482c7be9207023a53041cd9201007a15340728145272102ce052805f002a1b2c0598149030204dc0988691081902ce00a805f002217dc33880f50146001c042d20b21aa481c8bc80e9054d00462fb8371041a029402f80a3002a001c33885f703b205dca9f801104ae0d9c0428ec9081e2eda042d149240643348f7834923f1004602f80a3002a001c0bb953f04ae1c241b380850022433c85190c52132431c0a3831b0ec5004600380a302ee017ca9f8709010a0c2c12b80a5002a)) (q (ReplayFast.packedGroup 6 0x4763c587890e821e9c08e83391d6a0c6c75242bf81ee0a7c2be870102a6003c74c85ad09f6166c13b82c502f60bb428f8f7109f61bcc0aa80f70e02133415f8bb916ee51745c942c5853e0b142d6859b04ee3d3c14f457d9d32166c2d1861f08be0a7c7e88a631f5615f47b5854d017a05dcb3c96471e4a583c74b457d8b3616b413b8b630b36168c30f85ad04ee0dd42be82c51e8515f632c8f3313460d5c2be49a381ee0ca432c8f3309f613f4ad389a31fc13a6614f80f709f613f41f096909b033d6c6c04e779e32548c7594d818006010479a8f5d00c64e1a2bec0f709fa13ec2ba87270afa2c1a28fc0f700060e2c27d84fd1f1615f47cb851f1b691de619b877881ef0a7c74c836d01ed1a8e0dd87268afb000c79f85051f2d13fe0bb81e084fb09f45b140f7861a3c2ca8c8231053e1afc0a9800300820e2c27e84ff1ea259ac25c8d810d463eac53180f71cee15f403180ff2be601149cd8ea326952d8e00184fb1f363f847428b631e9915f62be829e81ef03dc00e4f519e160a7c35f86bd0b46579cb2784b90d4615f2785c29f1d331af4785829f1ea20f742cd85a30c3e16b4b038e989ee3096c12f8e6e9ea33c2c2cd85ad1ea23a6613d8f6b1d313d4614f8f51061a58127a8c59b0b5a09dc7a7d53f0af93c2e35f829e9d47050c09f8ea29d3316b42cd827900060e2c27d8f509d2f3cd4766842d1e15017e02f80028af33a5c2bc8e989e233c44b0998050de539de13e800309f63d3a12ec00309f639dc79f825d1f2d39b60318f1501c639b27b7c48b026d3dae001838b0b36140411694989e4b018c79280eb1e293d860ce95d69ebf06843934f5d9e9a085c7b24e9780a2012c74b4f5bac92595a7a7cf111e3239b45b18f308acb3d3c2b2937e90db17d44364f5980ee01c421d4a6594da29946e98a569caf065472b4f5783d627fc2a08a04841f02341d6820e9ea35884bd386f29e5b168c2cd8f2c9c6f01dc03a8e369e9317a43c7429d8826179c207829d0c453d1e91d84e9247d168617285a90b4225042b4861d07ae5e5a49acaad126a2b027a2c5a1039a084a796c47f1e593d065f38bdb09422f7a79dcf3b0cf61a0458e4f3b955e19d45594a4f949e2a72796cb7b06fd32c665891509c5f500c79642d381120b4a6b3cd671b95242e52c8a6d14ae042c534480d8d2220344854d83876a38ba25bc3851b0612da793c97f0b6e1e041ea804482df16540b780388f5b1eb47934f398cea53bc34e4f3789ca4402796d2c1216a418c88a80132339019e10d8066928719ec4a14f2b807a01048774e3f820238fc805449188920f441eb84910c7e374218fc21905120c7c10287750f153c4e49791fd238e0a4483942138426082a774c5a1273d158e271920a8427158c1094e7f98963ba45fe44818cea1a042404d89807a1c724a1c6771a551eb61438f2c8cfb48847958f1282831eb40a040c98192250a322c63f0c8a1252240c67d1a4d11e6240847886bf138c8b9414186be39fc0a090868c7b017424944b79762291c31e84291b120d0462244b5896e12d40464b39968e2cec2688b389e5f07ac6568c530216319a796c28b20cd1c8e2748da484ff12c4224868d0e4605bc13f4c2f8a86152c6174f2b89ca138c8be4f29a44e11a48934f27abde41aa791cc9b099e323278ec1492b31183e26784290c1d278e26989e316c90c0e17583029e27488c2749180933f4d043e288450b0a267a787c4eb0d32109429e949c836b10fc26781b49e1b128472d4f078d8a178411c93129e0b19d4330865e9147198c451497d8b9a25f2333c46508da44922b6c56d0736199a3e3c5430f8d375627a85df131d2d265a4931899e33754606932719e13c0e33097c89e0319846634eff8b7e0ae411c82669dfb2de40858b4a9df708fc1a2935a886310c4b9645659fc630aa1d5c5ed07561594ba64ef583523b8c0d34ef18cc21a62777c14b2b312f961a28be49393175c2a197430a4e07e41cf89c885f30be47014eeb98ba042c6624ee997d2042c6234edf82162d6a76ed21d2436119c8904be586862f926cacd950216337a2f7c5ef041214ea76ac1ed2665202e40597309da70d5c51043258cda5e5a191c32306491f1ebd5880b0f8d3b462f697229d9f48ac894846724593b1e0698b2b2f6d3b0e2f482d51d831bfcb5943958a860e52539c39914e53aee29e8dd29d5b560c1544ea9869e520274dc68705d620ea74ac5e9059a5c326dec6bd06e9169e4f2927d1b79167e2cf85a70c393a3e52392149c2338443b34e8b948e485a744ce4125c903d607a91fc9d0f089c1a583169cff1eb41af90ae9c7f040406c9062807700f401d8ff285770aec73f4cb19962450215dc2bb1c7d39fe15d91a68ad315ac2b4808c9cfb0724b924e79812602547f54e738b3e169c3104e698dfe14bcb598db29ccf179cb51960a9caf0b549b54e538b76525a4d3c0ff0c32269a721c6b50d561972720c5a10b52188271fd1ab09c6468a71ece9d04de00bcace49ed93da319220ec5d1083938ae1ef96068ecb45ec90987652421389616f86ff06e9388e6558c67066e2cea6fec0db2aa9322eafa8c8a9bb757c46d796c0849b09342fa82ae9b9f017448d92e09b8f0c2c0464dbd868a4cba6d9c2df0b9e20dc13d800b048e07ca6d0cda116312eee5dd83371b11368655683431581) (q (ReplayFast.packedGroup 6 0x56ac2b597f7238e24ac3878055223e25e486a492b9efa03e41eb85891efa09b48da825721aa25e40a5911e8b1316242e6959e880b5914202854d2a7d155e11a892a811f023c2ab808f18d1289e33a9276943b32248804a07a05e402c272902c94031a045b846f18be61bc24e3c31b02b526be1458f5493470f84184808c92e70ca49ea8ad2928738c42508328920713fc9c1480b90165eaa458c903193d21c6458887510e235b4440493780aa4eca20cc4231dce1062496c5f12bc522669d18010903723b497f48038d922dd23f7cddb2be208acbbe435d98ea365c3f78d9915920d7469c8cdf1006001c1a08d9318021bf45b7480386ba34e40dd8357000e364c37e92172f360cdc5b647ef95921e1c69c8d95061a31d238bd6750efa1c5a3d3c68d0cd2112427d478b8b921b423b5c76b2cb630e42a58c3a8f130cdc3928c428ed730cc6178c308e5b5d84b6583b68e4b001c5ea47218496353a38fc66127fd1bde1f0859f1bf51bbe330853d27fd1bae4b98a2f158d1b6e2e385c11b691a9e1a28d628d4b0554a2346a3927e5a4c01c46678472194232ec87b0c5649b232cc53d0a865a2232bcefd16bd194627a85df0ed1192e76e86671e510be617c8d5a8c870d8c93d407f8bea01fa2dbc5b7046a3c9a14ec4f5047e49aa001c00305391816001860488f3000c23c461d80063c7230bc0031ddd182e0018e428b6b000c68845ad800633822d5c0030d4d00560018014815b000c05645a380065662136c00304d9166e00187ee8b17000c37541cb8006072a2c4c003135d1236001848c882f000c20b457d80064b722bcc00323d9153600196e0822b000c08a451f800659ea286c0030d490bf600182fc8a03000c30544ff8006565a22ac00308a911de001847689fb000c2da44fb8006197225bc5c90b8e2df2166c2cd065112461bc83a488bf0e640f84397a7aa297a0b7d5ed02dd0ce62e6862080b7173c124805a85db33a40858d42859b3854683810b1abd0b26b688e58858f0f9c2dd86c32f9226f4a378858858b1984b9f97c8857f37dc168429faba2341201ac0352db509fe5618343155d09f633a869a842739ec109416d82da09fa13cc5e11df509a6708841a84bb399c312423380e2308a0fad3111e89079e1ee849081b3036439241e1859a28720e7c675128503de1348e7c815f4be46b49342813716f4390401f803e5dea031c76b034d017eaf6889880b71b34503401f8b161622007c64f039d000e00783710006003c07b80771c6e168c2cd805b23860db430f400f8006003c07b807300e201d403b85ad0cb20a7c25e801f09b6017c286836724f5017e001807701ee01cc14f84bd001e016c26c81e70b5a168c00f86db2782136c32c833300de223c4498875115a220c1a288fa80b724b4001401f88c603dc71b805914c6015404d80531dda3a7c7de80131d99003e07b8e3700b2015c02a864b0cae13ec27e8dad0e3e3b844e889c3138e272c2a0965d3021000e007836d0005003e00185ad0cb213ec2cd801f04f6003c7b582ed1e66016c12e400f80060dc4007405b88be1a8a007c6590b5a166c00f827b0a0213ecbe98f33001e09e200fc1790007003c00f805b06de017c00180411e6a3b347f08e8500c6050c1e3827d300e095ca98981b2be63d9202fc0f70b4616ac772981d0465016e00f82bf003e05dc02d81f50b46166c1b7861c80b713ec28094eb03ea196479980f7058e3cc47658f0900c6555200fc003008216b427d859b058a007c13d8e6d1ed6017c176825d1ee21bcc02d83c7140202bc28285f71cde3aac16481430f123b5c9ae405b9ee23d2c7658e83043a016c0a1872d1b39007e162801f001e192c2d1859b02ee0e5c7b59605045a02ec05e81e1053e01145bd8338872f1964007817708be0b1400f80f70b4616b42cd82771e660e5c31080f9017e54fc0168367034e0a7c1ee815327063d7c7598ebd1db50e5e00f800f0c9603dc2d183671c390ce610683670ded0b1600f800f01ee206c07b84fb09fa5a441ea962e803f003c2d186570b36190c00f83390c3e0b147b58ec90a990ce607b980884f316b42cd82790b46192c3778fdd2f4e2ce200fc5a30b36188c07b8c6b1fba3f342738f34801f003c00f82bf80f20a7a00fc00f06da003c15f836306de3ea47e6864b0b461bc40f3859b0c3a117c27d8501058a53acc03817b291a007c25b8a26858b3f8407b80030716196427d84fd2c423cccb2542bf81ee000c1c598170b4613ec27e980b0c2e15d4119960d07aa15e4b8795f3300e36020fac0f730160a7a08ec15312dd02be07b84fb09fa1bccb2d8397175d017e2d6859b04ee000c1c584fb1e21003e14f80f700060e2c32585a30cae16b432c865109f6166c27e85010c86003c22f817502f209ec02f8f2d015e545420781f52ade188202fc5ad0b3605e413d81ad093a133407b865909f613f42ba8f6b1e660bb412e8e231ee213b440187f9058e2d0459a84c9167d003e14f80f71d32003c796805f1ed6153405d84fe80bf0a7c07b800f1e5a166c2d18e9916f6117c2d6859b04ee19647998fd12c3a026c53180f702a612f4af984db2c1e1c9c78c8ea300bd003e2be829f1fa23a6453180f70e021bb40a98fab001e3c9415f8f6b2c0a095c2a680bb02ee24dcb2381032c1e39dc003811d05923c5477b842d1d5d) (ReplayFast.packedGroup 6 0x72012c05720d20154826807300e201d403b904100da04040738021004a419400ec97904ae0072012c0251d3901b602a904d20825bf43a187b90e561cfc01e813f00b241ec02b9069005614c4033908300da419417d80d70e325a1c83c80a900ae41a410c802100b241ec014807503e253ac12b8feb011e02d4ac886bf20fd035e02c907b00e601d475083bb077e41e483f85172a6a1152036c055209a4104b7e87430ede00f409f805920f6015c834807300ea14c410b81c32f86077403693491fd6140c83e83bb23e241e205bc46308d241fc35f969e816b0f7c10a8219004203fc022904d08d20f7c07f80452cd24132054c5030f2901962f39608807f167cb794021804245e40bc901b02ea452c04991f70152447c86a813d2546271c3ab87412a510086032920b21aa00fc90381112036038401081f508b247fc1e183f513f602d427387d1241a02dc2708011086500fe86a8111203603840fa811f20e6103c205920d240200fc88f810508da035a01fc021007e452c032966f2415047e088901b03ea028a088cb3f007f019490580211efa00fc07480e101b6481c80d907307ba1014b0340b780ca482c231847f02c1019686a81112296041c032892b2cce13a4903811122964354032892b016d04460bb811f0222481a08fc06509d22d8c152889b223d044603290d50222047c0b0d669223d047e01093fc82230084231932b223e101c2349200816f0194b46873d26f2103c50b40abab2a53ea032c02100ca118c9068467223e139405b901b01564cac8a540b7a41a13940fa806508ca480405b81b10eba1cfc86a81770d4102de07480db142a481a032d20d09ca01948a58177145e406a032d0d5020e02dc0328486816f030486a40aba1aa041c070966680430b6c83980ab240e102c010920b02c2447c16d90730222452c0ca920d08ce06ec8bc84e5016e406c070826d2401044616d90730156481c0dd9179016e406c07080212416058488f813f0212102c900832d2ce102ae010920b02c2447c16d9073037645e4088914b0e46097405541118042482c1e481bb22f213a405b901b01c2058488f82db20e6065490684671b2102de05b8021241606ec8bc8161223e04fc24487490eb6080c16d907309121d3c3e1811f081604448ff448982c2122488f40b782c2447c010920b05b602dc8394203a40e03a4b7c4021837645e4010920702c2447c09f82030eba03a40d742038e7e0b6c8398563037645e4010920709ce48340ca82032295008616d9073004204722b1c2db20e600842b1811d240d1a86b46914a8ac7058488f90d5020a06ec3a2917882c3058486a41b388ca36420b0c2db20e6066c90681bb22f205842b186a1241613940d946a1837645e4010814d14c5158e0b081bb2a1245e20b0c1bb22f20b6c839818d02c2452a16dc1bb22f20b6c8a586a1031e158c88f46a183760dd22b1c0db15911566196883e891320fc86a43d1827e0a9a16dd0d5037637f48bc426d877e364212ec46709c63692101d68d21a900feaaa90d4804306ec8bc803f240e03a411a80210406020c04580871266471c027821502ee1a848a5403f8042047c0dd91790106022c21d822d046a1c248ff8203236a00fc041808b010e24cc8e3804f241e08542fb85e705b617fc5b6953f229641cca7d87350f621f0438e967f0ab204fc0a392010d2e447c75b920a823f58242f3811e8407483c1e583c70782481c8ff92012c120e0412e4021837645e411691b5007e020c04580871266471c0278235241e406c0108b77040648340cf907307a20f2c1e0826d240d0f4607082151d7d080e0dd91792036038411691b5007e020c04580871266471c0278235241e0854101920b07a20f1c22c91fe87a30854041808b010e24cc8e3804f045a46d401f81bb22f2406c0708b77269500860dd9179203608b48da803f0106022c0438933238e070c11a920f042a47f40109073091207d41e8448987960f0459c43d181c2471c027934a8407051c1e684e5270d008607091c7009e483c04882912d0a1cd43ba8203040a0c042918489223e008490581472fdd02a60a481bb26ea06ec054920721aa0f440a2920b07ba158a1e8d0d52296041c0dd80a9240e052402a8deb241e158c1ee83d08ac7452c8fb92a306360d94054920701fa052402a808d061204c4087832f15110f4690583cd21aa0f5c1e891ff2402046c39e87430f7a1ee43ca813708c612ac2a084908223238490040a9815206b440e40a9a1aa05f48a591f7020e47f418d8111030241cc05480950eaa53ea088d1fd23ee05f48a581491efa04c4a71810f02220cbc5bd84fb101a123424283850ac648325bdd1fd063619c45444b399672481a5bbc1f522f11ace06d86b296eb0f7c5d54b6d81c2036c80d953f20e52d8e0d683749093050c4244b3f82ee452a50ac40b20e5226e0a3901b01c206c43af937d142a48043ad9379082a226a59cc40b24012b2677990d494c703a406d920712de41ca517d0d501c255da495c0e901b6481c207907284db101c90041f58286435208fcf7d01f20f5c2c497cf023e0fb4b43954e823f3df407c83d70b12095c2a6826d0b5a46d44958a2f0276435408f87430ede53b40fa91c6945f0f5c1ce802b1efa03e42c487372f9d24ae7be80f907ae16242d6824704da46d42a697cf04ae)))) (q (q (ReplayFast.packedGroup 6 0x137cbb0850b01ae034c0f781fb9752021c0dd8ef483df137c1ab850b2ec2527c09480d31da606ae1b983f31de904a606993392f4204a41b980891de9055e4e488131062034c0ab9731046e58d20abc4f50bae150c4e48811102649a441883e325b1035e28583572ec217c4469881b03f616fc06b82b902ae0b4410d880b000e31ba0abc0d703f60d5cbb085f111a6142c0ab81ef1be206ac67e41ef85720cdc1018de7118633ea0abc1fb01ae0ae4285801109be0d5ca4f97610be2234c769815703de0cdc10182231186382a111c3572ec2080c2f888d31a11080e19b82b90bb619841ca878b10b221443fc928d0b72132c67341ef89be3b4c1ab85f111a65d84a4f850b002207ec06b81571c2e342c0d5c0d70a1600441ab976109be0d0409081aa82af0ae412b84cf02ae080c1a0923d23f612841b992991caa08040f742039a5234cc250854324122d2492b4157857208e42ed84cf013610fc19b8e0112b22164428877f25a24cd494682651dfe584426184cb0126547c0ab83eb05e61c2c14b40d783f6142c26f8357293e5d842f888d310361c9406b825d0cc2396c2508bef2e7e23a20fdc50b0022137c1ab976b0ce65d842f888d31da6206c101822303f62ff45978c15188e1b2417584a104da2f54137d48728a20c2493c426d987a311c2a185d70aea30d492b844708d61b720fdc3572ec207ec12ec007179d07ee26f8357293e17c4469850b03f6035e06b8bfa83f7175c2dd85430cc2396c25384a1094a23c447a88e52a2e1b3c0fd88590e361fe407585fc84472fa45f18be71e82396a101c50b06ae5dac33997610be2234c10182231a4e34a45aa8cf70b76128438f853d05e6346ca438c568447206c28583570be2234cbb0821b09be527c11180d7800e035a111c50b0a860b1467e82231096150c3fc84c919d9088e250851084370b446668cdb1e1a3362101c3572ec2206c101821b05a2150cbd58201102620c426488e51a8d086e101850b0022137c1ab976b0ce65d841a082eb024206ec0d586612f92215c4288793251a20a40aa932d0aa106ae6f48e0d0942133c91e412185d60d0411f85db26e6150cbd5820102aa569440b81210e2a0a640d5420386ae17c446981f5800e06c20f7d15f23a613948e841dd899e4f520e4cb33066e31720d8ccc50203040464e416185d61a042d341018392331c0b08bd31532040446a416183d605840e48cc703622a620b0c16118de0724663810115320d5c62d834109be49020e4cc8102c231bc0f592eb11f5058664e81eb02020584663882329ad05860b08cc511f63202080c1011686035c6379273153104060e483290202331454c8c81193a172c1f380d718de599462d8bd30d020d1c32e41c98bee1c0406b871118dd058654c966525dd035e06b8cc4823f13443f988671122130a06bc0d7066e2d0c54c81610502327408f8cc703d606c41ab86fd0932142c26f976b2ec2323c62d863f0ce632ec21f82eb068223341008cb323a6088cb8b41b1899e142c647411f81ae0cdc5a18c9d03625fcc5e98345023e13440f541b18bc20586bf98bd2823f327437292f91901044636583551166091416584170a2609da06bca990222035c37e81bb06ae0ca408f8bd309be4a2a08fce0110a24a342658c5a8223320464e81eb198e035c1f385c708de09e4647837d17a5040637e8cc681af055464e81eb01ae0ca437e8cc709a220143088c5a81af32740f585f71c021c044289335251a58441918c8f067e5b2a05acaa502162bca047cf47231d0186481848528c100ae9ac86d0805300a45818061157600ac5d981ea80570c345484029960200ac5538a9100522be4449851b03d619840308abb12ce298419b82eb011e29ec054c3410ef100a65668b010b822a44553802b0bca018455d86c911262bac1f380a9066e298437e85cf05be0c24b8795e728720f7c014853d06aa29ec05a8afb016f177c14e40b58d1e50dc2039412815319940308abb05fe214494684cb14f6023e37e8aeb27b64f5c2668add0c4e2b32015c02b15f901860308a9080db215c3c5406196020bbc553806d13422be4332944f286a2c0c0308a7a80db2a9c0038afd160229842e482ef1e660c24036816b02d2224c186943503d629ec330867b011e07c40e4884d00c22c0a047c5cd03ca24ec01c839928f6526424e86ee80db2a44a40974f049e29ec5538b01061a0d440f58b030cc20186580887b159900ae0038a9080531ac46e3401da0ea007483181791fd64104030802b00ee0e748208055209a5bf43a1805720d200a4832813d003a418c02c907b0a62145c841821b0782286c03640619fd60074831806104be01b61b6802080c341e402a904d1fd65bf439e87430f7a1cac047805920f60de41dd8055209a015c8348073074259fc05b9082805309844bc40259d22046a00ec05920f6015c834802900ea009400e906503de22d412b850300da3fac080904100c241e41bc80a9043608641c8908300420fd44d3907c8153016483d907907760154abd904c80c3015c83485172106086c030406d804a007483288b500ea00a40f7805720d209bc010821901ce410402a904d00b241ec030896b20f1018602c907b00aa413428b80612105007602b906900aa413400e8feb04c225e4820401da082015c8348055209a01cc038807500ee) (q (ReplayFast.packedGroup 6 0x1f540339349086a10cc9218219042e23ec2e380211e36358c303832d12fa2782132c1590012014c02c8a430ece0c1c486828f04ca294426f88ac851f014c02c876713ee1b1c183890d07c626dc2f38a43099a007402b8055225648ec7d391d72466037c149828f077a5c3c46f85cb0ed21fd4261843f0026439a132c34504c90de627984f514310996132899286e708e46ea415980a60164004815886bf220c445888f014e225a0acc5e706c60562196c9ef13624be498586e30ce611ca17fd44113c10b9e319843f0dc60a6697c835c84df07ac4ce93d513bd0836452888327aa223a004ca4304de002437d84df1149002600482e704de0a64106400980120b9c3808a4304de0bfc1064317800e248a17fc4cd0bb2217c00382ff10c615dc36f835d1ad226fa17fd30f10a65f24316891d2752248a179c05300aa06ec1a793e285cf09bc0048a43099a1bf437f8a4d03d626c44f792f91ad223ec36f833f0bc20b6c483420d86521bec106893084df0024521826f0d2e1c0433084cd09b20b9cbe4885b0e260bcc4ce89df27aa270a179ce2105e626a4786835c85e710a43c297f113950b9e4d689eb27aa273a137c00914860d9c13742b792e2252c0ed88f884df0b6c37e805300aa0adc0dd81a102ce09ba15bc2db0dfa1a5c17382b710e10b9e039807100b201d446492c7062d0b6e02b805326ed0ade37e805710d609b4137c661099a014c02a81bb0342055415b826f132e289c4b842b78cc226ec513899a84df015402981bb0342055433084cd0b8e4f644289335251a09bc353882912c909be48892ed11f10026521826f00120b6c132c265069e22b2132c8ad03760992004ca110d2e01cc038805700aa01d403b8a410e0238843768009146e0adc2a191db225e48e4180896085b7264c37e8a5102162582165c9f912e20d1447c429d80ae014c2f482b284db09b443e426f853a09ba15bc429136d09be1378a40853b290c26680591492284437c897514a228dc9858863261e217c4ea89b727ba27da14cc007127909e602c8057147217b4a47426f800e24e2136c07300e201d403b8815115d09960b397c484bb068c44542298bca3884029807505aa0d543c742238c165f6a067d4bf07c24c6c11486930bda5d2c224842b029a0234111841b2e0a033c45d4223889210ac0a694bf09621a4c2f6974b07c24c6c114808d087225bca5e95a10b5e19b41f683ef00c213ec27f812900720bd43d541dd97e62fbc5f881dd17d9064e9ee86c707ce08e49714187aa7e061c0c9817a84374b8420c42038942133c9ee87f1266a1f843fe8bf72a0d07ee273835e83df112422c84948357236c3694157876a1e02094c67112aa13ea090c3b52841035e34381b48153206c26f85f11da60d5c28588d32ed65d8433980a903d64efc06b80071956319c6298ca50b7607ac09081571799035e9df8d6b1c6237e47138dd71a260bac330843f2906215c9ec8daa8153137c1ab949f2ec217c4469850b1da6206c06b81ab025202a40f78c6d19720ca45e88c8d1e460d0410084a123a648f42c1821083df086c054c4df06ae142cbb0949f035604a406b8ed31036517c0548c432c6634bc1118e50815307bc1ab976109be142ca4f81ab0252517c2f888d31da6035c194976b0ce6206c10180a905a235444c0898516ce2fe410081fb0376458c12e84a123bd09762c182b12aca0b9c8f191c50a8e152415b84ad217d02a61948661015209741328c1081530bac61c80a9175d099617583290cc21b0c12e8b2d0f121e2c42b9483087e307a12ec341044708048e791d309ce06ec8af42038652198466b8cf916ae128419b85070f1507be1ab976109be142ca4f81ab0252517c2f888d31da6035c194881b04de088c10181ef093a128412e8cf884070d5cbb084df1da617c446985750a16527c0d5812901ae206c62196331a5e3944218970a83df0d5cbb084df1da617c4469976b04de035c19486730cc21a7442288530db61b3a0d5c1ef09be3b4c06b881b18da035c0d5820309be3b4c28582651919080e1ab976128be080a132c3570be2234c26f8ed301ae0ca410d82eb0d925dac33997610cc209b413284f5197109b61ab85f111a6137c76980d706521284212880109d6133c64d4265907610fc64d421b89be3b4c06b8c5883df07bc0d583570be2234c26f8ed301ae0ca4a4f976b0ce65d84285881b04de517c10d82030446097467c8d251a3a12842e085410e3d09761ab976109be3b4c2f888d30aea0ca4285825d182237946f08341040215048ea425d86ae5d8426f8ed30be2234c19484a104ba30c43b585c10f8909761a091d1247a08042678e0884470b446a88cd717f235d42ef82010942501a0f7c1ab06ae17c446984df1da6035c194949f2ec2142c40d81ef28be080c10d822305a2354466b8bf9040212840fd91de84470ca41118cf916ae128419b9793244d088e1118b871822379419b83412391088e19484a104ba0d049098223066e2eba12ec32909422cb43c49227099e307a111d1d12426080419b8b2c84370f74225420386ae17c446984df1da65d84285881b188658cc6978ded1ca208044a1890123a107ee2678d5e83df206c26f8ed306ae035c0d59761198231b462c8bd119722d0419b879c83570d5c26f8ed3293e5d8428580d30356034c0fd40d786ae) (ReplayFast.packedGroup 6 0x5c7c0aa833f06a60adc2688cd480af009c0d7805900aa030c249849d0012109402b931b09d64a040ac41af89a2223a0acc0270012109498589e7121226a2061c4db018622b209fc9611326042c52440c3899a009c02b88832636223c506889c8167014c02a825c814f4a1c36f409789a613444df40498bda016402b948e804f0164053805325d22e8404b8049149a284c013800900ae3d644dd861b0c12185405982ad147224444fc85df0406276c49b8e5d093a5ffca038a2908b2497a024c049004d029e01380a700931bfc02440b380b2015c30a8536814f025c52684cd14260024212807300e2016402a807500ee294433089bb27b2216c38984eb093a12844ed9539115d025e0138e210dfa1bec4bd80a909b200a444e88a1111622b478688a480cf27bc21f89d080bf016402b805e804f009c0338e21009202a400493a3084a01cc03a8077012e12f42bd888b014e28147ab8264814f01dc71080750af6222c03984bd00b2015c05389e713de128492d40a79116133c05980c2812f02a49d186cb084a1a2433492fb099a100c061849d0d82181411b888b2746388405480a7111e1b1c1af8a37144a26dc2e193dd07ce1fd43288096818701cc038807500ee030c05384eb0ffe4c3c429813f27ba0bfc4fb413f936e51044d240a79422277c4ce80a713fd030e4ea89c3137e24241ae4067801201249d1807300ce5a7c22c892680cf01240048e2101524e8c212813f018614f40ac84cd0136019c4ea89bf06ba27447278d690cc2211434d40678d06019c1378a1080cf019c4fb89ef1336171c250871e80cf06bc4db89b10942019a0d7d3dd266a1ff427580b3841a02ca0acc0090092016402985cd0186388409f91b3004219b49d185f10d964cfc974864d02b209dc2da8921117a232c46288c1040623620acc72f08c1030e09f85cd01524e8c2f8861f018613341b19330827f1a249de40c39c42016402b809b24b6085c059ca1113aa1284524409b93ce26a451b89cb27aa28c204bc2291219019e4848882804f29444dd8067145219940134067927a012452889f900ce19841868a4c80cf26ec2e3801b001210949ec8067012e216451c853d0ace1f345268f6d0cee531438f40978012109419289bb071614749ec406780b2015c024805f8ab614da024cf590011009e5288a1313f228a4a208851266a215c3f5805727ba276c42f931b149a28e433b93f6801301240ac8009148a2284179898712ae042c194830d12610026004805300aa0074013805f00ce025c88a91310bd6010c9bc875b0a3206ba04bc02700be0024029801d00b2025c04d876306a623e447b88fd0c1e23ba04dc05900ae014c43a836310d9025e2f5886f147d019e02c805700a606ec1b4886d10e9017e013800902b2290c2668053003a01cc038805900ae01d403b806700be47648ee8097115e06ec0cb916707a2451204bc0df077a3d8c2ed833f0d8a56fc433886325a24d4c04d8021050a17ec2fc884124d20dec04b80c30745026e19f82b506d20a548b38241027d017e0048053003a0a2402f40678012014c02b8055167a017e1b18020804f0024029801d00ae015402f8243004e44ac148911880bf019c004815914861334029807300e2015c03a8077115e244417985db125e265c50989f9047e026c4dd402780ce014c02c883d0012056403882430166232443e805700b2009c1a391d7040222742f6805f0a7609b434588a48167090c2ec800900a6007402a82f303765f140aa80b3068e077c8c7806f1e8e25da059c00900a6015c12181bb00b21d8c179801d00e601dc059806f097a1afc1a28ed111e648cc4a991d681670024029801d00b2015c0598291068a47648f0846912d902ce004805900a6463c919923f0bd602ca121c5d900ce0024029801d00aa21d417981bb11d65f140aa88e703bf0d0c423912b231e090c09fc13f0a110566024800900b2014c20d81df09b200440ac805900aa137c445888308524924898846924a1099602c805700aa493c92d8469171d077e52184df1141056601484df1485019e02c80531c510126004815904ca01240ef80670d5e4edc99884cd09be085e106888a80cf01cc038805900a601d403b8767060e019c17988af10ea0d1c43e406780a601643b383070596019c4cb88eb0bc222043b1887f12d9019e02980590ece0c1c52184cd00e601c403a8077042e019c4578a4d0ec64f544ed4217868a0d0c47341df809205640ef805900a61d9c4dd830711de0d1444182f312d1077e0ac80092662137c4414049801205641328049042e17dc02c805300aa0074895923b2466037c1de843321ce077c3e94217a76e1abc0398077042e26fc4f789df097a128491f4217a76e388402b8279053a085c3308a31120e51ac4ad427980b2014c2d98766842f4cc426686af1c420a7402b91d727a6251c47b82011395012613286c302b2002402c805700a601243b389bb07c60c1c2e3891100ce293433093d9003a3e9c8eb92a910b1019e02980590ece0c1c48889f91376171c2d983e3148613342f386c312ea25f413c83791452177c332885f13b61a0c21f93c50fe61fc43fd883b047e0ba493d89968093056400490e702b2002491d805924660ef4029801d01be015c8eb8055225609942fb807300e2012403a8077007a223409e96fd0e86))) (q (ReplayFast.packedGroup 6 0xe447b480011f1203ac083806b012a021a035c107005a3c5c1c88f6900023e24075806b010f3a4c0cd8f930107139cb33406b80023e241c88f6906d621244d78f93033a3dfa016c0011f120e447b484f909ee13d40be818303023be47bf8e93124a0a2c02580951f0e010cafd87330206021c3824001800211647c7400187ae0fcc01680870002052c038937501f205ea027c0f900e100060008f95079a0e447b4822107e63c5c07380831f0e101c7c984e506d6102c749804b270d00061f98f1707223da4731804f00023d4c0358f87010e020c10e8f3d0296071c28a852d0396168a043c03d1d61020e02880e706d64d243b095091d6101ae1c084092afe021a000c2190001013e1c88f6907e63c5c073836b1cc601ac1df8f870702101c204957f1f2613940438f53009e020a043d5ad039a100427e408389f213d4102402d87223da41f98f1701ce0dac27c84f50106021c10a802d026e3e545ba8f5300020efc7c384071f2613940db875b0ee60816102828705123dfc0cc8e92826f08541e683eb0003039c1b584f909ea0004749819b03323e4c7bf84e5050e0814027c777036d000602784f909ea0a2410287730eea1c3439a8001018900b610a808701060fcc78b83d707223da427c84f726ea04c409b8ef9005a040c2318eb1007a08344998f951ea60f3402783f913e63a4c04a870287e70f5c1c88f6906d613e427b81490fba05f407e82151df20fcca71945708c600b40818eb1007a08344998f951ea60f3402783f91d26037404a926687f313e420588d11f0d0fce0be8ef9042a0e447b484f909ea060c0c08f7f1d26037414596630e6a1dd410283eb844e3d4a1e8c18d26550f0e11883bd87ae03fc02243b99f1e0e8e27b84f30b0d0e4e27b84f307250e5607488b886f7120c7c3805106d60dec1e0952e87230dbc7cc437b89ee13d423184831f0e0f041d24379829a13dc27983930aa61e541dc83c71f123e1c7ca80fd2386120c0fd955686d70dac78b81431d610dae1b88f9886d338ec277435f90b24f6219cc0e9000905be404816e865b32b42148c84803b1344214801c862f0c1c4cc8df8861f09540b59324860f134401442ff8ace0ce2080c66102020776003832883b30bfc0ec81dd17f90afe5ff82ff17e607645f78bfd0cc2306c5f841d997fa2fcc1838bf90b760bfc330844917e21b3c42c885710a24d4c3f592611ce22ffc05484d9057e22ec0ec42bf8d2202a426c88bb057d0c1e5f9830710722ffa183cbc505fe2fc42688661060e2fd40d78b2329222144930977f13150c1e26882ff0cea1984231944110ae21443f59261261649c4b9e42ff97f60c345e2413f9a1e5f9c68140bb8bda2c92018c031005a02ec09f421f843e10b208ac11502f50bcea8e83f885cf08d4022423dabce0f7cb874099813208fc11e875885b7370470a84cf1bdd0b6637e95e6859f0e0401c42959dd20a3caff42338bce136ca9c8a09025a04bc14a8233086e01c2165c53d2761033e1da80ce856f0e6401c42ad8cc2267a150c4f30b8256c2094c36324fd00260048128853b00244d1429980121c8214ac0090d45016e004805a82df00240b74079801201e2149c0090b410a3e0048dea841f002410740c980120322142c009096909e6004856884df0024187426d80121662132c00906d5097600485948487002424b42418012166a114c00910ed085e0048982841b0024790420380121cda0fdc0090ae5077e00494a283b7002428d41af8012259a03dc00900f5056600486d6827f00244a840fb80121c3a059c0091291026e0048944812f0024167408d80120b6203bc00901f501d6004894080e7002449f4039801200e2038c009011901be004879880cf0a84901405f8542481202cc059247a13a491b405989ca48d202ac0552269015e50e90b080ab4454274913080a72ac4024c04915465b2c1b393a28093012455786610b761b3c42b87eb0cf23a040144049861a2a1a013d17503f645c200ec5d90afd002602b802700be025c04d8059004e19fc033831900be01540048049084a01cc038805300ea01dc4fb89e70bba4c2c431886910a61c4c18b89eb0dfe00744cd889f014e13bc4f084a3054e3b0c15b4059804e026c33f843f00de019c02f802700123d644db93a90fea21a44e989e5067e0162037c09b087e009c33f805f00121094037942b09461f243fe84ef004e002402a8049084a014c7ac86ff003a14241538091106a20942ee89a8813701540248057004e272c4ea89bf05324c2a033c05500ce0bcc186887880cf009c02a804912e2264c168930b25f225a202fc05f12ee0bcc014405f929e015c4e1802713be135402a8049140a0d0c4e08863261e4f144ce4055804e015c02f89d10cea275433089c30db20024212805300aa26fc26888b7286249dc2778155035a02cc27081a1067e0b9a02fc02700be28440f592f713bd017e09f8a49004e134c33f805700ce27bc45b8665143e0404003832900be26c4430809a827f128401384d30cfe002421284eb014e1ffc3fe858d0bc21764987926110661b8c47c89eb067e0b6a061c4d100df282c275405790be015c01388ad05e604fa02cc2db1219015e02c80550186124c013805300ae00a40dd82f303465c7c037894f02aa0d4c0ed88fc80af030c013805300aa015c0dd82f30346) (q (ReplayFast.packedGroup 6 0xa3c9174019a0ea02ac00c82350462089c91787ad0ef6472a030c17d229a5af4241921f08c64894030818120ea3b1422c921880c33e7422d8060818b037c0764025881e489200bc017029206147ce803b23960d9401292168077123433886470c7e04cc11393fb1ede088c01992ce804b009483a803b229a025400b8185024e14c47ce848d0ce2191c0a481330522044c06287350fb2088c91590dd245e05141e68d88824f037407f4113802e086407fc36d23ed00ee0be8016804b005c0c294e3002e05f48a680ef030a3e742468647029211fc245922b243e0db41b280510042485c197817921ba00ec80e81450126103cb659225004a08349178625054617ec1408d76804b044c90c4017a30a005c012812724564f1c3d08f61229a485c207814720ea02544d791f7046203fc0228f5505020a44aa391ca824f049c0cd87d8824f53348a6918520ea37f486e4103882a41d2012d185010e4374abb9184802f437423f922b0916487c1df9185028e118c01284a9090e1f8c00b9700804b3e7426d848d0ce200940a590dd08fe48ac245921f077e01448c28087278e03e41018177245e45340838103004208845bf4103829603e4101922f21ba38f410f91b6804b052c86e847f2456122c90f83bf00a246140a38463010e040c0c8819d0336453490b90751cf2364408389af278e47dc1e18159243248bc012842d0a9e12aa081d3fd02f503b62039224813b0274076810301aa102c207921f245a049c0c090dd2d4244a2093c091004254fc205921f081e48b48c280e7026e23fc093922a826f00848c280e7081e48b420897cf024e3614915412789ca0efc0d94103820605e48c24103820654fc2e7840f245a034c01488ff09ca48aa086c14321b9040ea9f82451f3a147a048d53f1f3a0242072cf9d01d2039c06d922523ee41d4a9f809184d609c428f408781d2036c912840f20e901ae1df83c5243e0e0490c406581ca54a2025c15304de12f2020c03708bd00b61eb80f900ca1624b044001805a3e3c02080011db23ac408281250e96000476c96ff1d61010602080011db2119c2348f93080e3e1a020c0411f1e00b601684591f0501060358f171f123ac40008ed9009a00f408280871f2601040258e9301be040c04880951cea05cc77c410389f213dc6964041810e3e4c0008ed9020a00f41e4804d09f213dc27a883f040e1d2c7c3870502f239d40488040810f000476c81050792119c271876c80d73e2407484e91d620004b558ed88097000476c8469082a3e1a016c02d07723ac40258f8907ba000476c81531d7a1af47cc404b805a13dc279855280831054749402d8f761d1c0008ed92dfa3ac2000ceb1005a05f477c80011f06010427c84f7020e021c0c08e930096025438187b500d5021e016817d1df2041c0008f8306d613d4a718463010e1efc4638f8709063e3caae83a2810f00b40008f830f6e01ae1d183791f1d00b60008f83008213e427b8f17005a3ac40358f93033606447498ef90096036c04a81070e061d32035c06b010e3c5c73184e709ca3e247c78f9907ba05341bf850d026901ae043802d1e2e00047c184f709ea13cc231812f02063e4c2728f8f2bf601aa081ceb1005a00047c1836b09e606442458ef91f0e041c0124087805a040c77c818d1d2600047c180871f1e0f1478b836b07261edc3ae8854820700047c180871f1e0f1478b8eb107265564b464087829a021c7718ef91e2e3ac409a810300023e0c1b5810d1f0e1acc749840b0e8a3e22086c36b09e60092043c0011f0613dc27a84f308c6120c035cf87077659da016cf1700523ac40008f8309ea00b47c783c509ca0e4c7c987b50f761ef43a3968d2da63be4081932b0272118c2488f86805b3ac40008f8306d613cc9c194610906040c0128f86800300047c4802d00d6021c78b84e909ce3e3c3ec8f92810f00b4731814929c6515c0878127005a538c231814900d63ac401e83911ed200047c480eb09ee13d42798221079617ec1bd85551f1e206427187bd1f260e947b78f8680d700b40008f8907223da427a84f300d60524a719457021e021c403810d1f2a08841e585fb0aa90436731810c810f00b40359457021e538c0a48e63010e049e7ca810d88a2182c111828305fa1a4c39740878fd200b403594e308c63ac401e83911ed200047c480eb06d608841e5837b09523e3a035c3911ed20dac78b806b0ec2049a035c02d00023e2427b87c300d6518423184832d923e1a035c0011f123e3c1e4806b005a021c23195d6810f3e3c758938d1df101ae01693fc8087071cad6402d87223da40008f8901d60dac016806b02fa06340c781911e2e3a4c7bf867d05165d04021406b805a3e3c1c88f6900023e24075836b1df201ac7c981850336067478b8e931efe13a4ba088dc80d700047c4802d1f1e0f241c88f6901d60dac73184e300d63e1c1e78381010e060c0c08f7f1d260a2c02187350e764df43eb805d086a19b42fd84a91f2a118c1db852b0c39021e77c806b1f0e00047c4802d1f1e138c26683911e2e021c0cc8e9310923ac2043c381079e3dfc12e97a10e5a291a035c0011f1200b47c784e307920dac27b955308ca4aba016c06b1df200b4758406b80023e241c88f6909ee043451d8593031a57ec7bf84631d263e1c14596c92b26010a016c02d1e2e) (ReplayFast.packedGroup 6 0x31c0119297276e0cfc07680f315062bd4265843f0f464ea2079d29703b626249f386890dfe4cfc9db833f018e03b4266802305d603cc332830d152503ce2e3979d0c4e08fc53c4023956a2b1455c8839157a008c55b40ed899a2ac45388aa1153e2aa411f86650b8e4eecbce88510c764cd49d48aa4818f0c542f293e7131202ac37f830d0e4e2e7cbe780c701d303e410140e58aca30aa070c2bb0051037e3648e9a809302a402440c7861a031a048c66d012103763318e3480a702a402940bb806e02ea06dc5e505b1035606795d081930d6c4ae40c785be39a2056c0ad03ed031632a858a818312e425d807081571bfc172806f0ae212e46ae866901560c54171846103720b7c1b68269007e395cbaa40ab85ca10dc037409d99a20cdc5a840958dd62a7c1a28a70812707246264091873609e4bcb403d82fa00f2045c2c91ca9021e40f86ea8107001c6d04077a22e0984800406595120d0c54e406187363742021c647098d00f619782f728ad009676f8b688033527438040178c92194c24a401387c201ea002c06b2456001489480251d9e11a490f810300d648ac0029129004a11a490f8ecf018a001489490dd020a04f408d80052252013486e803d027a01ac9158013244a0f243a19349004a11a490f846300864f1c1b680210442086400c922e8027005c002806b245644a4032921f08d241d486e8061002501960358005225243742038ecf2cd10186021806b245643740029129093e59a200bc04300d648ac00b922d09c6489403083bf01b90186035922b0086005c91684e3244a03cc2729185000a3b3c89490dd020a04f401e804d0816487c03288e124320184386874902490196002912921ba041409e96d880c30f5c043401780d648ac00b804300d6105490f840f244a4f1c0c4817501de01ac9158005225211a486e813d007a01348a68179203a0194048808b07b601dc91780d5005e020c38687bd041601841d34091a1ba001489488a9010f08540a7807080ef0a04002912921ba04f401e804d07b648bc15180fe80cb001489490dd027a48641fa806480870094035922b000a44a486e8105009a3b3c234921f00865a040764043800a44a4035922b08d2487c03b80432309020e11080fe80870db40108219044208748e5922f008646da03bc00522525aac86e406b800a44a4043922d00d6489486e8105027a020c8c28151023659a43a1846308da487c1e980770979020e08280e90105021e0488175010d0246035922521ba45340489579230902460359225093a4534002912921ba041409e811b02461cf49bc8753012606240c59075242e0254048834102b5024e8a684cd0052001489490dd020a04f408d873d0ea659a40d6817909da40743ff806501264c3c1f8883302b9024606f9662810f01ac9128005225243748c280e91de501de002912921ba04f401e804d00ee1afc010922f01d60f2c6a0406b800a44a486e813d00d6453404381ad02f602741539074810f46141ee90dd000a44a40a880fd00de3af2035c06b02ea001489490dd020a04f48c280872d6101ae0bb901d245a001489490dd020a04f40ba806b243e046c205873d1d7241d2035d185000a44a486e810508da587c3a4875b2b85009686e80052cd244a200cd2bf2395005e1e48024800b01ac86e8019230a02449158147002e00143989074800b00648c2801721ba01ac060914d000a0f42035c01900d64612048c017000a00648c2859321ba04648a640178032461400b922d09ca48ac273922507ba00140a6837f0cd23e7435685a2800b024490c8005244a005c9168019230a02ac91584e501d2118c1e28d90800b02ac9158019230a051c2318017245a13940489219078a12a49be875f000a487c205885520e9024600c9185015648ac0a38017245a13942318091244a0f24254937d0ebe00648c28147002e0e549164091800a487c1c0805d0cda00648c280ab2456051c00b922d09ca102c83a80910eb62152048c017245a00648c280ab24561394014907501b6001490f848f08c64de43ed94fb018e135c8a682810db2063c0648e8a800b00648c280ab2456005c91684e5073e00143c081ea800b03849128463015648ac1df8019230a051c00b922d09ca12a43f187bd07420ddc4709219074e1fa407280910009039610a8549077a48bc0109687043a46da070c463015648ac1df8019230a051c00b922d09ca12a43f187bd074e148c47092190fd21f541cf92c51f3a03a419c8435042a15142fb922f0f4e49e2055c0e50155024607380e101b647dc80e809120e9039600c810d230902ae241921f08c6116486e921911c255cc3df406b81c2039480e40618a4a472a00cc01900c2005c055806b02fa4532035d22b21ba118c91283c9245a138c9c64061802e03f405585b702ea453423180192456052491690dd03ce05140838071042a046c03587430e8205e480e91c32746018451e8075094a008419a80e320ea001406ec40b243d01860c0806120e901ae07e8487078a0f3403591c3243248bc13c960a815706eca7140618e6a5ae200ccf9d2d7a121400c810f08aa4864030812f09fe0f743ee8483243e08d41168227245e46dc8e585390a0a14943368b04803301841ee87dd02fa4534b5e848308c6052409881810306485c83a921f0462008406e80190782))))) (q (q (q (ReplayFast.packedGroup 6 0x2e2467d82af06ba37c40278de30cca4f6442c87e72e06304c43d81cb1be50abe6f88b89036e013c6f186fd1be65104428926119f64c9c15741b7971237c40db86fd1be606bc67d8de30cca0d7443d82af98265fcc57241b797120b7c0db404f85be521c0f686150616013a153cdf1054e378c0d78b89066e5392153d4411be10a46987885313d1086eaeb912a82e705cc34786890d221934327863f06a223b4a1a927b2bda0cbca3985b304aa05a401c821b0dd2012c148429d86ea184c789429182ee05d40a0837526d6118497088cf28064b243ad93792d72506210dc64f06a20cbc31f864d0d221a24af6868f24f616cc12a8a2102d200e42d4804b04361182025c2b105ba245402541938b96064a0b9c29d0d1e1a24348864f06a2512c148817300922e245c28b8705465d9c59342a3840223920b9c689052205cc14e829106a21a3c348864f0cc20a8c6f2943524f60cbc607823702aa176c1538dcc85470a7433082910d220a8c1578bdb19f2176c15c85432a2d0abe14e829105460d44348864f181249ec197823702aa2b8c33086910bae1f1c60682a7858e0d72151c64f2ecd0a4632782910d223024546429d8d22193c6048ae685231bf404f426f8a7e1324980889e843b02f46bf41839996060c0038c60830734ec10e835d04de35246a381831a7e1994bd8421d956a0a446a281831a7e09bc6a48d4709b634ec69e86650d0222dc487843d04390a466a1826f1a920a4499382bf156a0a4e05586ff06a6034c763855f1d4d0a460c18d3f1a8e0a2e431885328810a1e0558ec08307060c630427189a2197a0c1c2711a8a0a1c2b38182850f09c46a280071a8617342f386ff0156187a138cc61030609bc6a482710a7a156c2b582d11ba60afc16a8289156909c66a3827116be17241378d490cc234f414382d10bba34eca218a0e85130d4c5d442879a7a351c330826f1a9252fc1ae8c1b1a7509c66309487050e09bc6a48d470cc209c4168855b2d4a350a143c26f1a920d1c15f97f3156909c6be094871d760762137c0a9156909aea0b83b284c306f40df829d037a04dc0df830901f5094670d800504a209845cc83371aca32847548af684c3328413080071c29098670d8ca10b9e0b7c1868da71c320c2c2e386611a1a013c367867b035e075442b8e0707ca19bc1658e0e84a3001470d817704a238541308b991afe20dc16f95ff03aa14f46508f1b03da381a130ce1b066e359404f8ca084a3001c6504243af9a5cbc992832f0b52095417b8782846303e41ee806e809f47cc13a95d516525f3c1ef804e806b0f840a98070805f00bc019803484530bdc01c4219a1c2438c27290a683b7088410c91d483371c9c33e40e9a96207140748e9480932d440cd8b5703b620e402441db969e295c5ae84d103b62d342248b5b09b603545aa930b25f22d2a0edcb5d16b6134c5a781db04522d5a0edc4d30cfe2d6c97b97b1087e50ac5ac86650f92179c3798b33124e0e2c1cd8b4b10fe3db42f0842516420bfc16b826e80932d6c0ed804916ad076e5a78b4d099e2d2c5ad93d527a62d6433281db0de508a60578b4a8447034c3b1421f829615f210ec0d505a1081e1f186a480cf57c4ade936e80bf2fac6ea8d2a804f009c02f84e500cd081627988a283cf1f7c3f0930f10ca20cc2c68886828b172c1b9405180a2013423a4143828605148c441cda47e4904272918e8397179411e82e1024d07261a196bf24fa209a0e3c4f50bba263a08cc5bd0231032641e83b1019106e61ed91f4836f179cb86400f801e14ca0d9c44f00710676b638e5e8337001c59941998bb60af20c7ca67035e2c1a0c5c5f325e106260a986bf2dc5061635d974c80bf017c8ba4183800e350a09ec13d05450606085813e803f18dc31c801e82fb4f7426787ec82e707d4194415d86a617d406983090f1d05660ac8ba282b7301c6d1415983d62d440858b60829f1694bea414d825e17d411482af0906123c128809a829307644898c2c827f34846878149027e348a0a4c0a9155104fe09f8cd315520d3c09f8cd32ea6315209fcaa919ca052462a813f0de6001c68e86611a3e340c47d833f0376389209fcce5029218b419b94e510a24cd409f414995524f644289261266a340c09f8c1b09a210f467a930b09b6035468d41398b9649b204fc13101ee189411a8139061a052417781311dd20ccc3128cb51342173cb8695d50a5e50e42f1872f013e15eca8283d504850526098813902920bbc07b86250ce23ccc300801b08c1052609880f71dd20d44963413981ee2afc18682ef0262189465a86710d9a08d40a98071056211dc23c96f281ef0bbc3388f330c860c2c14980f6826f006ca3d413394da295c1a38a528083010401c4131887210dc093c30b061201c2020c041293104960fd86248077052c01d411bab5e502a08cc3e708525d5c08f411390ae2194a17410f91a60b4a086c6690d81041e0d38028820712cc257807481ff0d8c510405980b24624620918a81e71c0400240c789b6031a076c34305d61a0438b40cf8cfe10fca1588510daa16042c2940e818f0ed4067953880471a2437f933f099a4edc19f93e71312076c94b80c701da008c1758107020603cc56b8a7501fe2b3a083c68909b24cfa081cadf15ce29dc07fc6652fa103ce0ed898927ce1a2437f933f099a) (ReplayFast.packedGroup 6 0x186c03581cd005101ee16a836306da0b7c0cd8e231d1d004e025807500120b7c1b1836d002605dca9f814b0341004e03a813b05be0b5417182e506c60db40bd80130c360114164806b039a01ec2038079a31e439c8958e3f01e21562035c005001a024a009c2df06da01ac0c88e5700260dbc0a0406b85be0b54055836306da01a6009867d00b206c4c0182d901260d1c15f404b801202ac16940338bca043a004c36f05ca0d8c093800900f20f5c0344009801200a407b82df002500261b680f70066040c229836305ca0c2c093809105be00249cc864f1e665454aa4817b015205c2004c0ab05ca0b8c01a859f00960c2c22082d5071e14dc07b869500d60b446458b8326da138400480d104d101ae03582df05aa0d8c1b68135231e439c22b923a826b039419b89f480670db416a838f06c60b7c17281270616024407b80ab00d20e2c10683cf029214dc04793c705761334019852101ca27d40e789b50cc20cdc36782bf05a221442ef8c0324c21b7c6bd403386da0d8c16f82e5024e01a40a482bb0616024407b93990d5e193c79995152a9200cc0bd813502e206540a040699d1a01a409b414981560d8c0f582d5071e0c2c1728127012203dc16f820d079e14dc0a882e90c9e01a40ac8a47059630140a48a33117e199416882591c5905461b680f706160b94093809105be3ccca8a954902f6004c0b8413d94da366c00140fd869e024a078d3e9246501ee0ca80f100f6073207ac5f70e010256043809481df06ec1a786ff01560dd204dc16703760d3c939809b2eaa068204dc167069e302432782f504ba4c9412a82a70136116422740c1936a1b3a012c0251779020e36c80a9000501fe2f384370dee0aea026ccab172e329c6568c95015e31e201ec317163100460008802801706ec00880fd07ba0dc4037955727460544008837100f203f41ee893306ca0a3c038803d093a01bc093955700d6002c2058f13084a52fc53e8a710d0a00a45428a790bba1344053403d80d60f74093822d00f20aac03f837880170a3c29c8371004208b410a80fd001628d401e8ca91e2629f45c7892904b629c418082c320d1002e1b8822d051e03f49219233253e46e4292825b03860c7c83b96451952002c3934011835a03040dd83710022020c1b5836d0c4a0d9416e8007009a35dc0ba9480809b555c1ec8f2b06da008407a804c81830c4c060401186ca30a40d6801106ca0dc493f808306d606ec1b6862501de517c7898a7e81df555c1ec82b100220db43128ca9126a05e45694083835a0db41b8836b06ca020c93f86f10c9e1a24aab858305ba0f641a581de810706ec1b68371004206b41b5862506ca03bcaab83d91e560a0416e804d28ee020a077c30d06e201ac0a881bb06da0dac1b2813d05520aac077831300e201fc1ec837706f104f611380c1837e0302026c21b2476490c873804d0279077e1bb8f32835b06b4186837303760db41b8836b06ca0d040ef93a3149603d20efc1df2902517c14e40f586da189424e80f506522c6458b85e10cc23ce21a0c62527460d0407a8a7e868319c438386cd29024b1c177847708f2184c97441ad86e60dac1b881bb06da0d9424e81bf050a089c03581ad274600843128a7f01ea4f3c51a803d0d3e0c045e141ad844e06b4789964519525b2c0058a351c4622c41a0980286e706fc1b9837127ae0dac0dd836d0c4a0d94142822d044e0c4c155807f01e60de65c68726850b0a142c8437382a20c241b980ef095e01c21bbc49b2e410dce184815106da0dac1b282a9037e1104ae0834a824744146a6812282f348c491d817907ea407a1b5c235037e00d21a0c4d113f90ce68829669226d000e0018b1e83130cdc5a94129861a2a6a06ec44901a9000e54d8003000e2c5a001c02306722b9c5588687055e2b141758af5087e1b1c0148b1b09420d0458884f500062c2c33187b310860372001c34102522a0c0c485e50d96173437e8f6705aa0d5400197b4868304a47328a8282530ce45738ab1055e2b141758af50052008c58d812906d62c2a094c6fd0b9a0d0409495aa86831bf41578ac515620d04140833915ce2bd40148b112e52177c1b983632532475a1b9d39715ae14f49ee938f0a510ce626c81898052183458d818909420ce20c4c60d16360abc5628af500522ac417581891616245c573836b840a2b5a0c4c91715ce173457a80290bca118c26786fd01fe49640c4861e8673245c57341b3883a06ca19ac2750a5e573c965432f8fee21744f442ff886e4cea17ec6d30daa18a4a16414180aa050485a900b2d6a418a0a0c055028221ccb5b8a1c85b3600c0858092859707ac0a48a3302b233446b68d1880270b54009403f8af205ea009c0a905920d8c17285e70bee0db41b782cb05b200fc00983d30dee0b5c13442d99c46001201fc089015204dc10683cf04d200fc16bc1952ea90b2e1b6812700f6388c523876485930b9421b81271c46186c002424b8bda32fa0f6d45103da4bd41cc824b04c9033e26a80ce83cf079ca8342bd938a4f62153c6cd1812191c3278616836f18dc3199312809f06dc6f9804f057a354c67d877d0362214415342c7847617244c7879f10b210bc31788e8809f0af46a98df1066e013c0d842bd83621e1c57242af82e658020eec1732951013e02781dc836f02a4572404f836e)) (q (ReplayFast.packedGroup 6 0xb2049c6250059024633081b0801f0abc007408f8cc22f52029c30f00121bfc1ba81bf037a085c005829500de0494bee8d5d24f635bc02940839e0a07d203ac86300e7214c781404ba4ea5d4c0dd80811a2a0dd2007c02d06a2003c054892d00961b640398083000607d41628a7c80e70d44a4080a9001e012c537400faece0d44187805305ee196c12781dd0be624b436680730826105420b838900ea003c04785d3081a235a047c30f0732014a03ac50f037101ce1a8830f2ece17cc1278351056601d4112805305ee196caf6892d00e609041d8800f01920e24287959080a70bd4114404b80a60dbc0254053815200b41a895ed125a014c0fa408382d257b40b5803902e602ea029c02d01060ae40b986d90052000cb65866100a60a8cbe4885710b61fac389808f13b22974570944f145a05dc19a408f94be513c54740838106001c0164083810602a4014802d0b760a041a8892d03ea57b433096cb00a6202c54786cf10ae1f8454a96af073e541c546400f8c9e003a00fc631003d00762de801c81131b2405b407b8b7a066203bcc99000501d61ad818a80d702240484035846a00d2034c3e70bc21b94431930f098618dc3198138807b1ea41778252805b00f4016850b00d500b6035803d00ee0ca403a8cc3089200b465384d100d22144930930b2b4e01e626d80d480d301a4a328c7e80eb00f403b80750f0e127403483290cc22edc03c869d00d2198401688450fd6214ca328dc509a2044a03cc3290cea52246984075807a1e1c01e806b089201dc3b895a709b604dc1948bb70ce21c040dd830b00ea03cc6dc8ec91c0a3b9c3588021140e0cfc1a98e8704be036403c8c4520d208046984077861a01ac2588669239a01ac01e806900ee171c63f4077998612c4224807b02aa329c016806909a24cdc2ee807680f701ec0168069194e31b463f837d17ca23ea03dc16d2522023c6618ca7005a024c268807b18fd024e016806909a21b3c42892612616280cad3833f048501de3b895a6807b01ac03b803d2d960cfc22484cd01aa2c3c9d1869100d22ab4a2a83510df629fc5608329152e0bac33087a50ef2063a03bc069005a00a403b829110c601ac04986d310a24cd404e8b1914064c2c976833f161e05546d0824300d5027604e977315810276034802d065e1b84b658355155a132c53f407780d200b4014806b0126028442c8851266a027458c8ad30b8e4d9cbb98ac1063a5b2c1aa8a7f1baa01dc58740a180d24f64569409d80d200b499a926125da280c985815506360cfc58782431581024e04e806880d701ac571802900d200b4267897300d6024a04ec0930201023ea42806880d702a403582db011e37bc6e2802d00d24f4c23786651986391c3c381af1775023e035802d05b601a404797b1013a35a497c86df0bc2304467c96650c22354204ec02d00d2023cbd8835c811f01ac16d80690cc20ca403d830d18fd01ee314802d00d24be447d86df0bc201ec5e8966516e501ee0348661061a0ca2035c02d00d2375c035843f1b5602a471984d50cfe51149d483290fea216c43486d528821b8c9858e1f1c4e013476a8787013a0d1c1a18c272cca35aa016caf1005a01ec04782cc81270c3454b408f8f0e326a03dc30d193501e6034866126a20bb203ac3290e020aec5db406b9ca601a658b8069067e01ac6c380751c260d5c1a98e5f188634bc2f095db10ce01e472289f11b8501e6035806906ae06741948e5f1a5e01d419f835318861784aed88671b0e05840aa8e311c26274c3fa823f1b865f9c31b898f0b962ee42b681bb02f602f4037406980f20ca403580692d96067203ccc291cbe01ac4ca8069096201a46148e5f1c62384c4e987f5162e06ec03a84490cd2370c9b3815502f63b2426d805880ef136406e4075962e109c0548e5e80d334bc034806b962e059c7548cc080d337b40348e5f1b0e0d0c6e18e3119fe384a034c0a9162d012e0b9835128cd00b60548af0802719d433f804e80130dbc009802d06c6002416f836d02f65ccc0508005264a1c9a009c02d06c6004c1b6804b00ea04b4bcf402d8026040c004836306da01a401684db120a0bfc03a402d8012004c08180690126012c016807900ea04ec1b6836305ca0b8c16a80d100f6118c16f836f011e05dc03580ab00ed01e603a813b06da0d8c17282e305aa034403d846305be186c20384010bfe073400b85011b5e01da016c04b00ea04ec1b6836305ca0b8c16a80130012040c03480d100f6118c16f884f105a192432791cd01e257b493d959d1192186c016807900ef04cc00280772cd241047fd80a3216903c616f80130206024c1b6836305ca0b8c16a800901a220b48e6804b00f605c41a4959d073a451c1b7861900d6023a068c04501124dd2049c0130126136c01440ababda5672049c0090026040c034836306da0bfc03a8905005101a61b1807b05be0b5405582e506da4dacc0f8e572a72102c1d7816f00d101ee37e86ae806733247758c7080270b8c05580090b22002416f82e305ca0d8c1b680130d961bf49cc85e501fe0abc019863f0c9a0114230858902f6395c054834902e20e74ace91470c32050401440138096004c04d8b9109c200a41b195ed06de0b541b1836d05c60b940e680451cf6048c89b401380120b7c16a836306da004c5c884e100f6) (q (ReplayFast.packedGroup 6 0x424a918056802b09d4297817b02e200540f9402b80a62a7400cc0530056001c00c8ac7061a3cec029809f00060c3458e866102620bbc00487a900fa08b4536853d29e6524200cc05300562acc00380090052000c18c82eb0062048c58e8f3b0cc20064542809515ee1de453680dd287206bc1848b0d041651043d281b516264c6c57440198056014c00380310246000c58e866115660bac004801901ba29b40c4877902aa0cfcacd953f11c50066001805300562bdc18c80070062048c0048065027a06bc122827703322c3456c81d50162170444f83e71e36216429e87cd2ea20062032c0290006014c0158af7000e00c40918b1d0cc23cec55982eb0d865364000885910ae214442d87b30f9a1fac389843d00ca055426084bf04be1274a3d8ad90716171c7b683fd084a02c4134826102f50196014800300a600ac57b80070062048c58e94d910a21b0c55982eb1e76198400087b3087a06d4574928d266a0024191947d064e062419f84cd046e29b40b980d52f7100c618c802b000e00240298003000a04f406e943900620194be0819b171a2c3429e96ee80cb001409e80dd001200845428361042624bca138374805700ac007800700ca02dc004816d00062af40e58a59000a008412d94371e3614f45a28077880e024a015c02b000e019405b94370006072c0028337053a133452e8003072e296a015c00f000e008c032868f032a02dc93f833f001205b40018ac3155e2c2454082eb0b8219940158337039629a2032c007053a01940038023001e0024014800300ee2b0c0278ad505d61a1c579843f08de233419b8b0903da29a203bc065001e00a400186610cf601dc57082d115a20bac9ec81b515dd01de0018007016e002403280f7001e00a403b853d0a82036c04e80d9157a1bcc5678adf066e11bc5764077800601dc1ae82ad159501de33d80030cc2002405b80210b8e4f6438f885910ae216c25284a1094e4d4c3f58713110a22249698a771afa4f6c07380eb07d1019600380f7004602dc004802900062aac557866100ca01dc5519341108a214ca328aa080ef001c14e40658a7a150404e80d9027d014e032805300ee2a94085830d15e501de18c808300a6000c36c8307019e0a44197807701da218c3708857154618d4985830d000e09fc5558f3b297e064429e866f027d020e0328053061a02d402980030db20c6419b830d121606bc79d830701062abc09f86610b8249dc18d8d628107000c085861105162c22032c053061a014c0328ab9154a2bcc001947714f24c9c431885328ca2b2a032c0530052000c183808300ca2b0c97b8ab680cb000c36c8f3b28ee01940aa92772a22198458a406580ca04c4177800929020ccc1b3827881071b6479d80030106021c9fa943f02aa0cfca884087a8ee000c03286d91e761d440438661162a23ec56a4087826251dc177800900061b6493b815529020ccc19f822d16e214f42e48a6514a5020e00180650db23cec54f8ac30cc2044c3d787eb01062964a48885124c24c2cbec853d04f9020e00480030db203740f68abd0b82243c6b197d9010e14f4b7b8b8c80ef0c1c148886305f90196041800280a72a3c02980290db2293c00188fb1515014e36c80290006014c5438a8b00ca23ec547405380060d341988a8702aa1a045478307129a49dc029809080b71984735401d80d603641298071272a08ac0504003800604a403b400395ae016c2de80030bb22ac434088ab114e2bd41f38029277210a408f8119003a4c1c05387cd0ff221a41e297492b6e1c4c071836880b7000c55882bf15060d1c02d8a6b00062bd49dc806880b7000c55882bf15060d1c34086cd0492016c1128af52772081a15fd477153506f60fc929d108214f40de42b38b8e1b42016d7ed0059014e029802c809717dc025407f80fe00b2077c0ef005901362fb804c813f027c0164009801200b2157d1eb00590aae744802c843b08740164293852600b20e5c1cb0059019e033802c854f4e5c01640e981d200b2098c131005903ce2fb80f285473d240164023804600b2035c06b005908f611e802c846708cc01640db81b600b214ec83900590a5699e802c851f5bcc016405b80b600b2143c3250059083e107802c850317dc71542799dd200b2109c213005909a6a4e802c84bf3c3c016425d84d200b212ac2870059094e13c802c849f1d9c0164243abce00b2120ce73005908b6720802c8453373c0164227996a00b2112c5ad0059086e6ef802c842f36cc0164215864200b20ffc66b005907860f0802c83f72afc01641df944600b20eec5f711fd073e3f2802c839b2dbc01641c583fe00b20e1c359005906feaff802c837b451c01641b9875a00b20d6c1fb005906764ba802c833707140164199a96200b20cad50100590646bbf802c831f367c016418b923600b20bcd735005905d6594802c82e721ac016416dab5600b20b5c54d005905a6b87802c82c354ac0164151a83a00b20a4c5f72abd05069af802c82770b8401641398c8200b209ac55b005904ce2b3802c824b157c01641238dfe00b2087c6150059040e301802c820317a401640ff8bce00b207bc5e5005903c62f1802c81bb173c01640d98b9a00b2068c5f70875032621c802c817710dc01640b78dfa00b2055c5f70ba5028e311802c81431884016409d8c3e) (ReplayFast.packedGroup 6 0x24017850303d601043c38d7119a201340ec810106a61b3c42b87eb27f226e4168849d026e5f840988b2b00ba08541c18bac809b17043329443264d0106017816e807f00bc043800718cd00be18c802f00d607ac1868c94805f020c01f8cad00ae00bc001403d861603a2017c08300820c240178007007e00f46ee8449000238e4332830b022230b411f835f0106000471c85c11baa01e4716403d8106000401f8e390cca00f417593b509e61a1c21f883b10ae4f6402b4041810600fc5d18083007e00f4020867b2b4607aa020c083007e38e419b80010cca00f417593b509e623a43bc885710a2000c092883b251a10fcb2886e71bb900fe01e82eb06320004085834303d60c3401f866500820134711969500ae225412c94b317021e440a089dd1739013601f80410002199401e810b03d60d0cb5280da80830004332803d021607ac1a196a5024500fe01e810b03d60c34655403d9a2e00f401f8c5300ae001c0048d01000219949d58cf30006112403c815c807f015c0008d0117be0f9c2f0823f026500f60418d188003020c02681eb000230140148ca3000e00f404f4001810604f402681eb0cc203b400381af001203540ac80010b9200fc002816d066e0b440208083000e0734092931e80830e1498f403f810607ac00380d5000219d40d781590b9219841b3830906e200e40f2803f02aa01040b1806b060e49da035c083014a3562020c67501b21984a4888570fd61a6c29e804102ca000a01fc083000e0c2c184806101aa00240d7975502f6041c07c84cd0316358c1518a468073001c06c81af0cda0abc10d8f330506040c1cc865505e200e4062803e80c301ac0384001810606bc5d18d1903d619846b88337000202940308ddd087e037c0364061810607ac6b88003037606bc5d183371a320bac330806109b6015c159877910a20cfc523928d2ca2049c0aa80cb020d03b6026808301ea3cba026c13d061a056c0b88029020a057c026812118a6319c65283432d4a5f8c431879b261e219c1a182eb0b7618b402b8c95038e03b418e9614809b020c026810482e3314c0af8b3b020a17646ec816f810e319a0afc0831959056e1868ca2827b32ac04180d5146626ca02dcd6100b6352a00cd5d7003104ce36182a08253324459b833718c504960438a46823f026c0ec40d780ae05f470d40a98106001c664405780ae02a40418dca8153000c05480570006035c0c187871909035e02b80d705d633ba06bc057000632141868dc90cc236c418c8cef1b4e047c0d78b7d066e1e2c0c4877901ae05545d8837d06b9047e02b8da70cf619846dd88cd288210f421f885706ba1fac08f8c0b27f21a6c34e8dbf0a7a1274ae0805d026d047e02b87a500f236fa088c00906a60784122820f0529043609180da820b03fc12a4057810e015a073c66d02ce5f34ba9927501cd03de00380f5800603ae0b3866d24e60d3cac680e782de29cc99240db81fe04ec11e806e80af015c63b805701b6134463c40db81ce060c308886310a6036c02b8caf2882000c63d80db068618444318311166a042c0d897f3178e03ac1258c7c81d71844432879306861a040eb40e7989e015e18680db01ce338c0c186d919d619840758657066e35b43c5805717b2215c3f5800306a60c245d497e11cd60d72075c00701ce33ac33a80db030603ac422884310a64984bc78bd9031e510409f40eb81b6039c67586610cea1b64075853d0d3212740d78137027e0e2c19e40eb81d65fcc00140eb81b6039ca43813f0b8233ac330867519c6060c5ec834516e2056a073c18302160d0c06d830d000e07ac00480ed066e2de40f68db70cca1704500815a81c319d42508b6509e2219206dc6d912c6359c64180d58f0e000a068c3670d81033e06c8133054d02de2728fa2816b49843be932703b1029e36f930b139900be01b802e814b28ac6ff409580120282030c66d00c1021e04d8002810b59940014077824a01dc0ce40838152000a03ec63b13da26f4657406581221b4a02bc0f30011015675681a080a719d433d8cdc80630244367402b8376000a014d2730005008600180a901e900560018019000e0d9c19f801906ca0d3c1b1801505a602040684015804202a4014897f002a0132014c313000a109424e96c50d5a1adc1ee81dd046225fc22c80293006388c5cd8ba6805314bc29a8275010a108a00cc367017603fc064800301520d8c1a78365024e01bc01080051e5e0064b6282dd0486118cc0188b109a20ce200cc06f024e3cbc00ac015003200a4b348f37216900a626984cf04a1006688291ab020a039ca914015a22a44dc2729134801f0694001c01900560054001800f0e4e06c437d8004800700ac0078019002a1c9c01480030cc22a1c5448a5505d61e2c428928d099629bc2b08a8d01ae2a3a011c38b0675005600a802b003200a4001802301b614f414e8a8f151a0ab40d84023805200540fa8023094212740158019151a11240018a8b08521e140af8a94804700ac00c8003002a024401188570fd607d4543867b2b963bc4549853d0a861744336958703d22a54088820b2e75008ebe48002802b00ac01186fb113200ac37d8689021a00ac00c800f0df600a40118315062630a41b283630d124a5c36586b5043e0054b2280bd02ee0a0405280e10aae32c402a84cd1c5e)))) (q (q (ReplayFast.packedGroup 6 0x35409082eb0036015c07a8205024a000c0dd802106ea073419f8133117e01d2010c00701da035409080f90282003c0f0813d0002015c07a800305d6081409283e700360c2400485c506ce008479982830c9e0bc4011802f020e1504044808d026500be0038309001203c40dc81790a66049c135820a8047198c0a0867b0ce214f408d838b026e01e4ab74021800e03b400781e1027a00040a080d502420bac07a8057040a049418481d5257a0bec0f883e5006e041c07881b90d2605e4a60853b073a043c0bf847b026d003e18680ec800f012c054804b000e008c053800100a2030442c87f925a21dfc03985db001e16ec0108261018a00bca8b85b9047214f429f80e90d165a3c0fc8297010e547c1038266814f199401740738096001c007816e804703dc003804b01be001c028804b040e029c00780230c5607740b780c5001a176c16380568047012c2dd800f000e083c02882070da2216442887cd251a02bc0558073000e00842ae80510002008caf88ed0815f027c10a842e8157175c27a80a70b7608ec4c780568047008405384210046015a053c04b000e057a04bc00300f706ec1a980d309b6038c0d4400f80060214028804b000e081c01080050d760214028804b000e081c000800506a600ac2dd802100ae10a436a88590f9a01ec15a845d0b1a17542eb83f707161fbc21080ab01d2000402b842906a60084345974d07565a3c0a48097053608247c6800f016501ee1a980f30036008418983530bea034c144807b029e061402e80430b550236bf0828880f70aa4acd95f12a89014603d800700060144025802f032a00842b685d10ade19a40dd868d2cd60e64053808d00e202f413d85b1022a0a62053c315004101ee02b800100060144137807b014e000c01084db02ae01ca053c5db00965fcc0cc407b800209bc33280510b76012c15e853d00e652fc003819480e7012c0394051800e01442dd86cf10a24cd4000804b00ae4f740af40518096001c0af80010cca001c0258057005e174431685bb099e393c21493dd105e45ac3f980b10f9a51d47b6816f0716176cae681fc809717640258001014e01ec33f8b6509a61314433886510d218b400387f90fc21c4c028891f00ae10a44f195b70b7213ac110847080f701ec0258007190d01ee000807b067e02bcaf288670ff2008434686690962034429e95b700ad02be0258021061a314203dc0af0006012c03d808717ba333c1a3811e80f7112401084b1009601ecadf95e5263a133414f407b815e000c003800100ae10a4053804b0bb20084433886510c61f343fc87930f36214c2dc93d9113e18a43178c9717963144073807b05723194182966b265e04241c582f281e736f401040af80ae000c0dd80010852136c0699775015e038e126814c815f5fcc04280a70096176401082b508ba0c3445840a78096001c64f404b8006012c05380af01c3021c07240af8002134405385d900421a5c4e995bf0e261f3c43388650ff21e4c02b85bd19fe10a408c89d72e921f2c2dc95b709de2e9c1e386330c76038c110814729a236a44af40a7800213440578056801f058c095800f082a0682025c5d900ae012cbf0837d000205542689367015e498c053404b80ae0f9cbf9844d010a176400084d1015e503c0258d5504762e2a025c3e70d8a13440db940f13ae33f41a18d54809318ac00f4021800e00840258049006501d603c810680e7001c074404983ea198400181bb00420964024835306ea0ad403989b9093a03ca024c003037607d4010825900920dd419f80752bf901260fa802104b20124000866101c2176402582b501e6127479c8007043d03ce0fa82590cea176401080010cc216ec00181bb1e06197c42c84cd0ff24b9c15d404983ea0124039c07310890126079825903ea198413e81f50a9614f400082590cc219d41388021009619640858337027e0124a438c5084c3031415c816e8097000c042834f009509660038003000207d4330825900ae4f6413088570fd639ac0ca844900f106060c08d7884c306c43c280e884a7192c86c9669224d035e12982868107020c06b40538106014a079c08301e5097e0418ada8067020c019405f8106017a09bc083026d096e0418c8a8117020c045425981060cb212ac083096d09460418f008497020c57f4249810639fa11bc08319e1039604180e48463020c5f0422d81062e92115c083065508960418520843f020c5e44215810627d2109c083172d083e041882a8037020c00d400d81060032103c083300507ce0418bac83d7020c9da41e581062daa0f0c0831c9907760418c5e83af020c69a41cb81062faa0e3c0831a5506d60418360834b020c61f419d8106355a0ccc083182d06560418c92831f020c62441838106392a0bec0831b1905ce0418e1882e3020c270416f81062f5a0b6c08319b905960418d6482bf020c650415d810630920adc0831c1d05660418d0c8283020c69b413d81063982099c083189504960418df48243020c6c741078106396207cc083178103d60418e1a81db020c66440e9810632f206fc08318e503160418b46814b020c5df409f81062cc2036c083173101ae0418bb4809b020c6bd4041810630da01fc0831c0d00be0418cb6800300fc001800101de0004186802f18cd00060418003000204f42e08665007e) (q (ReplayFast.packedGroup 6 0x4c2c78382d102162f8a010cbdd116202d46674017800e015c00c80150012008c26d8017055e00ac0108071075202ec0ef4021800e0014091830b096604b431e80208057001c0648241039d008616980810b2201143228020802f001c04380050246002403d822528ca215c3f58661089201e42408017050e07dca268136802f001c0ea8087000a048c004807b044a519442c87cd0b8e0e2c131801704620d1c09f4017800e0e2c26d80ff01b2025421280c907ee01841f1830b096604b400b80ac8047006400a833f0046001c002810f089206ec091800900f2136c03d857b2c325f5c10883a907b60a3c962813703ee09b2011c0070a7a015c2e38015010e00140918009026a008c18580910062120442b87eb0d3601ec48c4023800e001408781030032005419f81bb001200740e08007000a043c081801d026a19b40dd8123017254fc0bb873900421cbc1cc82650101006602b8007000a048c00c8091002a0cfc0dd80dd010e11249ec885910ae1f343f580ff00f2136cbf997d7044a09f44dc853d093a02542128023042e02c44128bdd05f2047c66787a505a1008e00389ab04e607a40f1866d2bf20b3c1194019800e005400480dd010e0014091830b061207b4a1c811100ae0894330946510ae1fac4dc849d026e01741194015800e002403d8001002a23ec02b401588920054431885310ca1e4c0dd80190f0e0d3c604816718a20ba4bcf86812659006602b8007000a048c00494650b8e227c011803103da380a00ac007000a048c0008a03263a01e437a97771839002e003800900f5001601580070012002c01680050176024c1ed813705a50016003800906ea00f402b85c70002002c01b842502620244002801900ea0d4c01d801527b2065c42c88510f9a49840bd80b107f620942c68237110e057a00cc00702e20062002c00700120dd4002834f000500160038037007a002c098802d00120dd419f80570076005426684070806136c42781b50c9219cc0b580050122171ca4d82068077001c01b80c9026200241ba833f00ae03fc01e800105ce090c002820711f622c201bc007005a00241ba800105764f1c003800b001203fc05180d9012608d42bd84cd0b3a05a401e80570b8e006c01d817100ea067c1608137012200da01dc4db263600ec6c1402d800e00241ba80ff001607ec0a984bd089200b404980a3006a55b403c83b5038a020406a81b4805b001c004800b03f6054c25e844906ea03fc09880c9050a080c4998175037e02742ce802d009602fc001800701fe136c5048eb70029012e0a984bd02f60a9400a819708fa08ac22d84fa805b001c004802d081e54fc00a8a3b02f500de19f80fd29d2081a005c003000e002c01b84bb0012012c0ff81ac8097001c01b800903f6024c064806e8017001c01b84b1001207ec334830d027205c403a80770016101c1c386a90125002e01b84b1001605c400380db001207ec1868375030e5b1403780c904b900de00d80030cd200dc0258021000e00240498075061a04e43558c188097001c06480bb00dd00f60018075007a327c186824a807b001c00480750376000401e84db03fe01fc0938033000e00240dd84db00fe07fc037403d800e000400784d100ae01a4039804b19fe00f2025c06900ae0004025805080e701d40078001061a013a034c00700ae000400784d101fe01d434b8073039a0384124813119fe01a40b48b8a80e7001c00786750002002402b84d100e612840f3843f10fe030c1cf942b0bc21094421822703e6023c735407380e601d600381bb00120d3c1ba40738d72003a028c00f0136013e0278d8b19fe0d0c699404b800e0a4c070403d809e036c01e8cfd02522e2c0e48c70807b001c0774037800e002406740239ac22e546b68c208043006c230400f800e003c082803d004600dc02b8003024a000407a8007020e002401080f9001e03640c9813301fe034c1a997b504d100de011813d084a000401b8124807b001c0118125001204f4007818b084a000401bc4a10105008e0f5804b028204f433d802101f2003c02b85cb007a008c09980e1005e041c27a82010bbe165c07680d502421e5c181402f800e0642011c007027a003c011838b005e06440834023800e003c33680090042086c0e18023000e003c33680210436070c06c95eb001236bc09b84b301ae000c06592b2805f001c0a0867b001e0364017853d006e4f7a017c02f0097008407c8239047604cc0428120805f001c02b803d03d6002402585df005d012e01080f90b9613d40a0882124d21f2440883f70a4e4b4c212839f0266088c001403d87ce03d201bc007004203e400780570b960e2c00480d901fe02840f580f5084a0f9c1fb87cf0cce00be04b81328047000c1a98294804303b40d7800f805e001c004800f01ba03b40f080570046048c09e802104ee075401b83e5020d00de003821d0372049a017c0070282003c011812300520484175813d0042078412282470266038445f9783020d008e01580230042003c003817500120dd406e80ff01b60a9c09d823d005215ec02280c70369008e0038021001e03740808b8d0336043411e822f0af6112434983b5007a17bcad94021800e003c07a810d00020504010812105d604940f0813d040a015a010c029001f001c0f0800f027a03b40a080090002) (ReplayFast.packedGroup 5 0x2400283710002009c33e8059001a5e84001400d800e002c0028123000208540708225066e198402981d929220a3442b88510fd6498473586df0339002e0018007000a048c0068011002e00a400580e504920064010800f00021344a5c886713a61fd40148049003e4d9c02b401f801e015c4eb8443001e275c4f884451322007a010c00f0302392200fc00f0bc2170c4f8898f131a026200cc007001e001400084d1024600a400580e5049252e4433935313a61fd402b9367000e05543368005024600a4007844903760024017808b037a136c4d58019025e045c0d1864f29e203340f784b301ad0066003866d035e03740e881b3071a0ada00bc01700ae00643c380ea8033001c00281230042001c000800f09a20014091800907ce172c00f8863261e5f9c319863700310086012800e803f001c000800f0012008200bc0070002003c00480170f0e015c00f8021940601ec070401f800e0f9c000800f09a200140918863261e5f9c319863700422ef400f8b688043001c0078005024600242e580199e0e006200fc007001e219c00281230012042c09f89f1003301ec1244017813600560038005024600ca008c007001a0014091824b0f0e327a006c007089200140918009002a00340b9815900f201ec0ad815d002e01b43d2803f035e057a006c015001a001c004801103da015c01088570fd60374a1c830b061204442248005024601e400c818f034a4fe40204019800e002400881ed0376015c01085c701ba50e41858309022219c40148449003e0062010c007000a048ca2094650305007e11f83e710b221443e6805f251a20a40aa817b016202f41fe80710716374200cc007000a048c0be816d00421e940264011800e001409180290892024403c97f300ae4f6442c816f01be171c11f8dd501d1003600a81eb0022031404d80070032215c4288449001201e403d80df000e083c2e480050246024411d81890ef2089400681c7039613d42ef94b509822082008c007001201ec003805707ce005412a878708920014091801f0cc205f4052818f03ae0cdc03c822d0021007e00a825500ae1e1c22493d910b2007c01181e500f208fc6ea806a804705140108337035601e40e3402180f20b4200fc1bb00ae4f64428928d0f0e00540e581d9013e136c17583370476203c3bc8155067e5d540d34019800e0014091809100ca03040758206802f00540ae815f000e0014091801502e619840ac878702ca0cdc0d540158892005400c8057002e001c184800900f6001c2e38005024600c44288087044a08540108079000e0004a32885124c2198400281230902171c26883e7003e))) (q (ReplayFast.packedGroup 4 0x15c2668011001e09449ec88570fd6057c0d88d690d39004600380050246002c00181710136015c26680090002004c00a809128624f642e384eb2936109400f80d32efa137495f82aa801b001c00580050246013c00040038006001c043800d01ba002c0dd8011002e0c24185801901fe04c4066809501f604da00bc017010e0034010c007000a048cbf980e10122015c9ec801f800e001409180e101220894005800110ae1fac735821e802f001c0048087001a06ec005801101ba095c00281230002007c16e8059021e5fcc010851f0e5208640a18017231647ec0ed878c80433e8405b8f1e803f001c0dd800b00220004184830b003204c402c4019800e002c002812300120ac400c401b800e002c0028123025202449e988b0801b001c0058005024600241b88011001a0ac42c18153003300d408e844103bd0036005800506e20044001800d031a5d52006c00d001600141b88011000e002c212800502460004098840b002e094c0948207036222c42508679087e030a00bc00b042500460018ef5029606a2006c007000a0dc4005800901fe00340b0841f0836006c00185b307de0fb40238229257e14aca3d80630316019c02181d2801b00141b8800100b219f4006800b00020044069821501c20cdc12d40118016097c000400d800e) (q (ReplayFast.packedGroup 3 0x2c0018001000e06ec0b84007800e002c0048309061605c407f8131001a004409b805d001e08341ed80cd0581003e00380ff001d0046003800b01fe05c4002812300120ac401a8441001f09040a882d7049d0036003800b000a048c00480d9007200740c5809505621cbc09b4001800e000c00580050246000402b81710136004400780130496003425086b88027001c00580050246003c0098371000605c404d8057099a0024000809127b2171c089885129361fac930801f00421b7c069801b0b1e01540aa8d7300fa0ffc02d400f8006015c2668007001e001409182510016057c9e981948023001c00281230006) (ReplayFast.packedGroup 0 0x41b380048003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37089 : (runProg 6 (evenMask 217) (s37089,get4 s37089 0) p37089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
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
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h64 h74 h78 h91 h92 h94 h96 h103 h106 h110
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2387 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37089 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R Z6763 u64 64),(R u1 Z4 1)⟩,⟨Z935,(R Z4653 u112 112),(R Z7672 u64 64),Z935⟩,⟨(R u103 Z2004 103),(R Z5249 u102 102),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2883 u64 64),(R Z5823 u109 109),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z168 68),(R Z4068 u15 15),(R Z7035 u64 64),(R u68 Z168 68)⟩,⟨Z1129,(R Z4934 u15 15),Z1129,Z1129⟩,⟨Z2223,(R (R Z5360 u26 26) u102 102),Z2223,Z2223⟩,⟨(R u57 Z3012 57),Z6018,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z384,Z4234,(R (R Z7166 u64 64) u74 74),Z384⟩,⟨Z1358,(R (R (R Z5040 u15 15) u112 112) u126 126),Z1358,Z1358⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R (R Z3311 u112 112) u126 126),Z6270,(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨Z736,Z4405,(R Z7450 u94 94),Z736⟩,⟨(R u65 Z1689 65),(R Z5158 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2721 53),(R Z5579 u126 126),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3538,(R Z6534 u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3801,Z6857,(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R Z4685 u126 126),(R Z7754 u94 94),(R u4 Z989 4)⟩,⟨(R u103 Z2028 103),(R Z5289 u109 109),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2908,(R Z5840 u112 112),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z207 65),(R Z4108 u15 15),(R Z7069 u74 74),(R u65 Z207 65)⟩,⟨Z1161,(R (R (R Z4954 u15 15) u91 91) u102 102),Z1161,Z1161⟩,⟨Z2248,(R (R Z5396 u26 26) u109 109),Z2248,Z2248⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6100 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4282 u26 26) u109 109),(R Z7250 u94 94),Z493⟩,⟨Z1469,(R Z5058 u91 91),Z1469,Z1469⟩,⟨Z2611,(R (R Z5497 u91 91) u126 126),Z2611,Z2611⟩,⟨Z3357,Z6318,Z3357,Z3357⟩⟩,⟨⟨Z752,(R Z4490 u102 102),Z7477,Z752⟩,⟨(R Z1787 u39 39),(R (R Z5176 u112 112) u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2741 117),(R (R Z5683 u102 102) u109 109),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3595,Z6584,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3854,(R (R Z6900 u64 64) u74 74),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1039 53),(R Z4716 u126 126),(R Z7795 u64 64),(R u53 Z1039 53)⟩,⟨(R u57 Z2097 57),Z5307,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2931 121),Z5856,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z281,Z4156,(R Z7105 u74 74),Z281⟩,⟨Z1198,(R Z4975 u15 15),Z1198,Z1198⟩,⟨Z2313,(R (R Z5413 u26 26) u126 126),Z2313,Z2313⟩,⟨Z3099,(R Z6146 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4322 u91 91) u102 102),(R Z7306 u64 64),(R u4 Z555 4)⟩,⟨Z1564,(R Z5084 u26 26),Z1564,Z1564⟩,⟨Z2668,(R Z5527 u102 102),Z2668,Z2668⟩,⟨Z3415,Z6366,Z3415,Z3415⟩⟩,⟨⟨Z811,(R Z4594 u112 112),(R Z7566 u64 64),Z811⟩,⟨(R u4 Z1828 4),(R Z5192 u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2758 53),(R Z5702 u102 102),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3645,Z6654,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3881,Z6944,(R u4 Z152 4)⟩,⟨Z1093,(R (R Z4914 u15 15) u112 112),Z1093,Z1093⟩,⟨(R u106 (R Z2186 u74 74) 106),(R (R Z5328 u26 26) u102 102),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u57 Z2947 57),(R Z5872 u126 126),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4186,(R Z7140 u74 74),(R u4 Z345 4)⟩,⟨Z1224,(R Z5024 u15 15),Z1224,Z1224⟩,⟨(R (R Z2450 u109 109) u112 112),(R (R (R Z5446 u91 91) u102 102) u109 109),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨(R Z3233 u64 64),Z6206,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4364 u91 91) u126 126),Z7416,(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1605 u91 91),(R Z5108 u112 112),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2698,(R Z5563 u109 109),Z2698,Z2698⟩,⟨Z3472,Z6442,Z3472,Z3472⟩⟩,⟨⟨Z895,(R Z4626 u109 109),(R Z7626 u64 64),Z895⟩,⟨(R u68 Z1864 68),(R Z5216 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2821 53),Z5803,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3719,(R Z6710 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3776,Z6791,(R u1 Z9 1)⟩,⟨Z956,(R Z4662 u112 112),Z7679,Z956⟩,⟨(R u103 Z2009 103),(R (R Z5256 u102 102) u126 126),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2893,(R Z5828 u109 109),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z172 68),(R Z4087 u15 15),(R Z7041 u74 74),(R u68 Z172 68)⟩,⟨Z1135,(R (R Z4938 u15 15) u26 26),Z1135,Z1135⟩,⟨Z2230,(R (R Z5383 u26 26) u112 112),Z2230,Z2230⟩,⟨(R u121 Z3026 121),Z6034,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4245 u126 126),Z7173,(R u1 Z398 1)⟩,⟨(R u96 (R u92 Z1431 92) 96),(R Z5044 u15 15),(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨Z2581,(R (R Z5485 u91 91) u109 109),Z2581,Z2581⟩,⟨Z3323,Z6286,Z3323,Z3323⟩⟩,⟨⟨Z740,Z4410,Z7456,Z740⟩,⟨Z1706,Z5162,Z1706,Z1706⟩,⟨(R u53 Z2726 53),Z5583,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3546,(R Z6545 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3809,(R Z6873 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),Z4692,(R Z7761 u94 94),(R u68 Z1006 68)⟩,⟨Z2044,(R Z5295 u112 112),Z2044,Z2044⟩,⟨(R u57 Z2914 57),(R Z5844 u112 112),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4114 u15 15) u126 126),(R Z7074 u74 74),(R u65 Z214 65)⟩,⟨Z1176,(R (R Z4960 u15 15) u91 91),Z1176,Z1176⟩,⟨(R Z2264 u42 42),(R (R Z5400 u26 26) u112 112),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3086,(R Z6112 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R Z518 u15 15),(R Z4293 u26 26),(R (R Z7256 u64 64) u94 94),(R Z518 u15 15)⟩,⟨Z1473,(R Z5065 u109 109),Z1473,Z1473⟩,⟨Z2635,(R (R Z5501 u91 91) u126 126),Z2635,Z2635⟩,⟨Z3375,Z6330,Z3375,Z3375⟩⟩,⟨⟨Z756,(R Z4496 u102 102),Z7486,Z756⟩,⟨(R u103 Z1796 103),Z5180,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2745 117),(R (R Z5687 u102 102) u112 112),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3601,(R Z6598 u64 64),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z6909,Z88⟩,⟨(R u117 Z1058 117),(R Z4724 u126 126),(R Z7822 u64 64),(R u117 Z1058 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5311,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2935 121),(R Z5860 u126 126),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z310,(R Z4162 u112 112),(R Z7110 u74 74),Z310⟩,⟨(R Z1208 u32 32),(R (R Z4993 u15 15) u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2320 u46 46),(R (R Z5417 u26 26) u126 126),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6160 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4338 u91 91) u109 109),Z7337,(R u68 Z577 68)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5088 u91 91),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2675,(R Z5531 u102 102),Z2675,Z2675⟩,⟨Z3422,Z6390,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),Z4602,(R Z7588 u94 94),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),(R Z5199 u26 26),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),(R Z5706 u102 102),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3671,Z6666,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3885,(R Z6970 u64 64),(R u4 Z156 4)⟩,⟨Z1103,(R Z4918 u15 15),Z1103,Z1103⟩,⟨Z2198,(R Z5334 u26 26),Z2198,Z2198⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z5958 u74 74),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4198,(R Z7146 u74 74),(R u4 Z352 4)⟩,⟨Z1235,(R Z5028 u15 15),Z1235,Z1235⟩,⟨Z2472,(R (R Z5450 u91 91) u102 102),Z2472,Z2472⟩,⟨Z3243,Z6224,Z3243,Z3243⟩⟩,⟨⟨(R u78 Z631 78),(R Z4376 u102 102),(R Z7424 u94 94),(R u78 Z631 78)⟩,⟨(R u96 Z1640 96),(R Z5113 u126 126),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2704,(R Z5567 u112 112),Z2704,Z2704⟩,⟨Z3481,(R Z6453 u94 94),Z3481,Z3481⟩⟩,⟨⟨Z903,(R Z4634 u109 109),(R Z7643 u94 94),Z903⟩,⟨(R u53 Z1881 53),(R (R Z5220 u91 91) u126 126),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2836 117),(R Z5809 u126 126),(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3729,Z6725,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3786,Z6799,(R u1 Z13 1)⟩,⟨(R Z968 u91 91),(R (R Z4668 u112 112) u126 126),(R Z7735 u94 94),(R Z968 u91 91)⟩,⟨(R u103 Z2013 103),Z5281,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2900,(R Z5832 u109 109),Z2900,Z2900⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4094 u15 15) u112 112),(R Z7048 u74 74),(R u1 Z176 1)⟩,⟨Z1146,(R (R (R Z4945 u15 15) u26 26) u112 112),Z1146,Z1146⟩,⟨Z2236,(R (R Z5388 u26 26) u126 126),Z2236,Z2236⟩,⟨(R u121 Z3037 121),Z6054,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4252,Z7197,(R u65 Z428 65)⟩,⟨(R u92 Z1436 92),(R (R Z5049 u15 15) u126 126),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2599,(R (R Z5489 u91 91) u112 112),Z2599,Z2599⟩,⟨Z3333,Z6294,Z3333,Z3333⟩⟩,⟨⟨Z744,(R Z4415 u126 126),Z7462,Z744⟩,⟨Z1735,(R Z5167 u109 109),Z1735,Z1735⟩,⟨(R u53 Z2731 53),(R (R Z5672 u102 102) u109 109),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3574,(R Z6552 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,(R Z6883 u64 64),(R u65 Z30 65)⟩,⟨(R u92 (R u68 Z1013 68) 92),Z4700,(R Z7775 u64 64),(R u92 (R u68 Z1013 68) 92)⟩,⟨Z2050,Z5299,Z2050,Z2050⟩,⟨(R u57 Z2920 57),(R (R Z5848 u112 112) u126 126),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z228,(R Z4120 u15 15),(R Z7079 u74 74),Z228⟩,⟨Z1180,(R (R (R Z4964 u15 15) u91 91) u126 126),Z1180,Z1180⟩,⟨(R u106 Z2271 106),(R Z5404 u26 26),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u92 Z3091 92),(R (R Z6129 u74 74) u94 94),(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4300 u26 26),(R Z7282 u64 64),(R Z540 u91 91)⟩,⟨(R Z1497 u94 94),Z5072,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2659,(R Z5505 u91 91),Z2659,Z2659⟩,⟨Z3382,Z6342,Z3382,Z3382⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4504 u102 102),(R Z7500 u64 64),(R (R Z780 u14 14) u15 15)⟩,⟨(R u103 Z1803 103),Z5184,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2750 117),(R (R Z5692 u102 102) u112 112),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3620,Z6622,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3873,Z6920,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4732 u126 126),(R Z7836 u64 64),(R u117 Z1065 117)⟩,⟨(R u121 Z2125 121),(R (R (R Z5319 u26 26) u91 91) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),(R Z5864 u126 126),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u103 Z322 103),Z4170,(R Z7115 u74 74),(R u103 Z322 103)⟩,⟨Z1215,(R (R Z4997 u15 15) u102 102),Z1215,Z1215⟩,⟨Z2404,(R (R Z5424 u91 91) u112 112),Z2404,Z2404⟩,⟨(R Z3180 u64 64),Z6170,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4346 u91 91),(R Z7391 u64 64),(R u68 Z590 68)⟩,⟨(R u96 Z1583 96),(R (R Z5095 u91 91) u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2683,Z5555,Z2683,Z2683⟩,⟨Z3430,Z6402,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z854 65),Z4612,Z7600,(R u65 Z854 65)⟩,⟨(R u68 Z1851 68),(R Z5204 u26 26),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2786 117),(R Z5793 u109 109),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3690,Z6678,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4052 u15 15),Z6977,(R u68 Z160 68)⟩,⟨Z1118,(R (R Z4922 u15 15) u91 91),Z1118,Z1118⟩,⟨Z2212,(R (R Z5338 u26 26) u126 126),Z2212,Z2212⟩,⟨(R u121 (R u106 Z2982 106) 121),Z5978,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4217,(R Z7152 u74 74),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R (R Z5032 u15 15) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2507,(R (R Z5473 u91 91) u109 109),Z2507,Z2507⟩,⟨Z3259,Z6234,Z3259,Z3259⟩⟩,⟨⟨(R Z651 u109 109),(R Z4392 u109 109),Z7428,(R Z651 u109 109)⟩,⟨(R u96 (R u92 Z1651 92) 96),(R (R Z5131 u102 102) u112 112),(R u96 (R u92 Z1651 92) 96),(R u96 (R u92 Z1651 92) 96)⟩,⟨Z2709,(R Z5571 u112 112),Z2709,Z2709⟩,⟨Z3495,Z6466,Z3495,Z3495⟩⟩,⟨⟨Z913,(R (R Z4641 u109 109) u126 126),(R Z7647 u94 94),Z913⟩,⟨Z1928,(R Z5227 u109 109),Z1928,Z1928⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z5814 u126 126),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,⟨Z3737,(R Z6736 u74 74),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3793,Z6823,(R u1 Z17 1)⟩,⟨(R u4 Z976 4),Z4676,(R (R Z7747 u64 64) u94 94),(R u4 Z976 4)⟩,⟨(R u103 Z2024 103),(R (R Z5285 u109 109) u112 112),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2904,(R Z5836 u109 109),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z192 1),(R Z4101 u15 15),(R Z7056 u74 74),(R u1 Z192 1)⟩,⟨Z1155,(R (R Z4949 u15 15) u26 26),Z1155,Z1155⟩,⟨Z2240,(R (R Z5392 u26 26) u109 109),Z2240,Z2240⟩,⟨(R Z3073 u64 64),Z6078,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z4266 u26 26) u102 102),(R Z7226 u64 64),(R (R Z461 u14 14) u26 26)⟩,⟨Z1447,(R Z5053 u15 15),Z1447,Z1447⟩,⟨Z2605,(R (R Z5493 u91 91) u112 112),Z2605,Z2605⟩,⟨Z3351,(R Z6310 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z748,(R Z4478 u102 102),Z7469,Z748⟩,⟨(R u106 Z1746 106),(R Z5171 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2737 117),(R Z5679 u102 102),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3589,(R (R Z6565 u64 64) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R Z6889 u74 74),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),Z4708,Z7785,(R u53 Z1027 53)⟩,⟨(R u103 Z2066 103),Z5303,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2927 57),(R (R Z5852 u112 112) u126 126),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z256 78),Z4134,(R Z7093 u74 74),(R u78 Z256 78)⟩,⟨Z1186,(R (R Z4971 u15 15) u109 109),Z1186,Z1186⟩,⟨(R u106 Z2282 106),(R Z5408 u26 26),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3095,(R Z6137 u74 74),Z3095,Z3095⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4308 u26 26) u126 126),(R Z7292 u64 64),(R Z545 u91 91)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R Z5080 u26 26) u109 109),(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨Z2663,(R Z5523 u102 102),Z2663,Z2663⟩,⟨Z3388,Z6350,Z3388,Z3388⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4510 u102 102),(R Z7538 u64 64),(R (R Z784 u14 14) u32 32)⟩,⟨Z1818,(R Z5188 u126 126),Z1818,Z1818⟩,⟨(R u53 Z2754 53),(R (R Z5696 u102 102) u126 126),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3637,Z6642,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3877,Z6937,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1082,(R Z4907 u15 15),(R Z7847 u64 64),Z1082⟩,⟨(R u110 (R u106 Z2173 106) 110),(R (R Z5323 u26 26) u91 91),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u121 Z2943 121),(R Z5868 u126 126),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4180,(R (R Z7134 u74 74) u94 94),(R u4 Z335 4)⟩,⟨(R u96 Z1219 96),(R (R Z5001 u15 15) u102 102),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2444 103),(R Z5428 u91 91),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3211,(R Z6193 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z619,(R Z4358 u91 91),Z7409,Z619⟩,⟨Z1593,(R Z5099 u91 91),Z1593,Z1593⟩,⟨Z2692,(R (R Z5559 u109 109) u112 112),Z2692,Z2692⟩,⟨Z3446,Z6422,Z3446,Z3446⟩⟩,⟨⟨(R Z885 u26 26),Z4619,(R Z7617 u64 64),(R Z885 u26 26)⟩,⟨(R u68 Z1859 68),(R (R Z5210 u91 91) u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2808 53),(R Z5799 u112 112),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3697,(R Z6688 u64 64),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4060 u15 15) u26 26),(R Z7015 u64 64),(R u68 Z164 68)⟩,⟨Z1125,(R (R Z4929 u15 15) u109 109),Z1125,Z1125⟩,⟨Z2217,(R (R (R Z5356 u26 26) u102 102) u112 112),Z2217,Z2217⟩,⟨(R u57 Z3002 57),Z5998,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4224 u109 109),(R Z7158 u74 74),(R u68 Z373 68)⟩,⟨(R Z1282 u91 91),(R (R Z5036 u15 15) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5477 u91 91),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3295,(R Z6253 u94 94),Z3295,Z3295⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4398,(R Z7433 u64 64),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u1 Z1663 1),(R Z5135 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2715,(R Z5575 u126 126),Z2715,Z2715⟩,⟨Z3505,Z6486,Z3505,Z3505⟩⟩,⟨⟨Z917,(R Z4648 u109 109),Z7654,Z917⟩,⟨(R Z1946 u46 46),Z5231,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2875,(R (R Z5819 u109 109) u112 112),Z2875,Z2875⟩,⟨Z3750,(R Z6746 u74 74),Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,Z6781,(R u1 Z5 1)⟩,⟨Z938,(R Z4654 u112 112),Z7673,Z938⟩,⟨(R u103 Z2005 103),(R (R Z5250 u102 102) u109 109),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2890,(R Z5825 u109 109),Z2890,Z2890⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4076 u15 15) u102 102),(R Z7036 u64 64),(R u68 Z169 68)⟩,⟨Z1131,(R (R Z4935 u15 15) u126 126),Z1131,Z1131⟩,⟨Z2224,(R (R (R Z5361 u26 26) u102 102) u126 126),Z2224,Z2224⟩,⟨(R u57 Z3013 57),Z6022,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z387,Z4238,(R Z7170 u74 74),Z387⟩,⟨(R Z1363 u28 28),(R (R Z5041 u15 15) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2560,(R (R Z5482 u91 91) u109 109),Z2560,Z2560⟩,⟨Z3317,Z6274,Z3317,Z3317⟩⟩,⟨⟨Z737,Z4406,(R Z7451 u94 94),Z737⟩,⟨(R u65 Z1692 65),Z5159,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2722 53),Z5580,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3539,(R Z6537 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3803,(R Z6868 u64 64),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R Z4686 u126 126),(R Z7756 u94 94),(R u68 Z999 68)⟩,⟨(R u103 Z2029 103),(R (R Z5290 u109 109) u126 126),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2909,(R (R Z5841 u112 112) u126 126),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z208 65),(R Z4110 u15 15),(R Z7070 u74 74),(R u65 Z208 65)⟩,⟨Z1163,(R (R Z4957 u15 15) u91 91),Z1163,Z1163⟩,⟨Z2249,(R (R Z5397 u26 26) u112 112),Z2249,Z2249⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6102 u74 74),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4284 u26 26) u109 109),(R Z7251 u94 94),(R Z514 u15 15)⟩,⟨Z1470,Z5059,Z1470,Z1470⟩,⟨Z2613,(R Z5498 u91 91),Z2613,Z2613⟩,⟨Z3359,Z6322,Z3359,Z3359⟩⟩,⟨⟨Z753,(R Z4491 u102 102),(R Z7478 u64 64),Z753⟩,⟨(R Z1788 u39 39),(R Z5177 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2742 117),(R (R Z5684 u102 102) u109 109),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3596,Z6592,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3858,Z6901,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),Z4718,(R Z7796 u64 64),(R u53 Z1043 53)⟩,⟨(R u57 Z2100 57),(R Z5308 u126 126),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2932 121),Z5857,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4158 u109 109),(R (R Z7106 u64 64) u74 74),(R (R Z303 u15 15) u39 39)⟩,⟨(R Z1203 u32 32),(R Z4976 u15 15),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2316 u46 46),(R Z5414 u26 26),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6148 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4324 u91 91) u102 102),(R Z7319 u64 64),(R u4 Z557 4)⟩,⟨Z1566,(R Z5085 u26 26),Z1566,Z1566⟩,⟨Z2671,(R Z5528 u102 102),Z2671,Z2671⟩,⟨Z3417,Z6370,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z814 1),(R Z4596 u112 112),(R Z7568 u94 94),(R u1 Z814 1)⟩,⟨(R u4 Z1831 4),(R (R Z5193 u26 26) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),(R (R Z5703 u102 102) u126 126),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3647,Z6656,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3882,(R Z6945 u64 64),(R u4 Z153 4)⟩,⟨Z1095,(R Z4915 u15 15),Z1095,Z1095⟩,⟨Z2189,(R Z5331 u26 26),Z2189,Z2189⟩,⟨(R u57 Z2948 57),(R Z5914 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4190 u26 26),(R Z7142 u74 74),(R u4 Z346 4)⟩,⟨(R u96 Z1226 96),(R Z5025 u15 15),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2459,(R (R (R Z5447 u91 91) u102 102) u112 112),Z2459,Z2459⟩,⟨(R Z3234 u64 64),Z6212,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4366 u91 91),Z7420,(R u78 Z626 78)⟩,⟨(R u96 (R u92 Z1637 92) 96),Z5109,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2699,(R (R Z5564 u109 109) u126 126),Z2699,Z2699⟩,⟨Z3473,(R Z6445 u64 64),Z3473,Z3473⟩⟩,⟨⟨Z897,(R Z4628 u109 109),Z7630,Z897⟩,⟨Z1871,(R Z5217 u91 91),Z1871,Z1871⟩,⟨(R u117 Z2833 117),Z5804,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3725,(R Z6712 u64 64),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3778,(R Z6792 u64 64),(R u1 Z10 1)⟩,⟨(R Z964 u91 91),(R Z4664 u112 112),(R Z7681 u64 64),(R Z964 u91 91)⟩,⟨(R u103 Z2010 103),(R Z5257 u102 102),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2895,(R Z5829 u109 109),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z173 68),(R Z4088 u15 15),(R Z7045 u74 74),(R u68 Z173 68)⟩,⟨Z1137,(R (R (R Z4940 u15 15) u26 26) u102 102),Z1137,Z1137⟩,⟨Z2233,(R Z5384 u26 26),Z2233,Z2233⟩,⟨(R u121 Z3027 121),Z6042,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4246 u126 126),(R Z7187 u64 64),(R u1 Z405 1)⟩,⟨(R u96 (R u92 Z1432 92) 96),(R (R Z5045 u15 15) u126 126),(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z2582,(R (R (R Z5486 u91 91) u109 109) u126 126),Z2582,Z2582⟩,⟨Z3325,(R Z6290 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z741,Z4412,Z7458,Z741⟩,⟨Z1712,(R Z5163 u126 126),Z1712,Z1712⟩,⟨(R u53 Z2727 53),(R Z5584 u126 126),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3547,(R Z6546 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,Z6876,(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),Z4694,(R (R Z7762 u64 64) u94 94),(R u68 Z1008 68)⟩,⟨Z2045,(R (R Z5296 u112 112) u126 126),Z2045,Z2045⟩,⟨(R u57 Z2916 57),(R (R Z5845 u112 112) u126 126),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4115 u15 15) u126 126),(R Z7075 u74 74),(R u65 Z218 65)⟩,⟨Z1177,(R (R Z4961 u15 15) u91 91),Z1177,Z1177⟩,⟨(R Z2266 u42 42),(R (R (R Z5401 u26 26) u112 112) u126 126),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u92 Z3087 92),(R Z6114 u74 74),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z520,(R Z4294 u26 26),(R Z7264 u64 64),Z520⟩,⟨Z1485,Z5067,Z1485,Z1485⟩,⟨Z2647,(R Z5502 u91 91),Z2647,Z2647⟩,⟨Z3376,Z6332,Z3376,Z3376⟩⟩,⟨⟨Z757,(R Z4498 u102 102),(R Z7487 u64 64),Z757⟩,⟨(R u103 Z1797 103),(R Z5181 u126 126),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2747 117),(R (R Z5689 u102 102) u112 112),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3603,Z6602,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3862,Z6910,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),Z4726,(R Z7826 u64 64),(R u117 Z1059 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5312 u126 126),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2936 121),Z5861,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z315,(R Z4164 u112 112),(R Z7111 u74 74),Z315⟩,⟨(R u96 Z1210 96),(R (R (R Z4994 u15 15) u102 102) u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2321,(R (R Z5419 u91 91) u102 102),Z2321,Z2321⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6162 u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u92 (R u68 Z580 68) 92),(R (R Z4340 u91 91) u109 109),(R Z7342 u64 64),(R u92 (R u68 Z580 68) 92)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z5090 u91 91) u102 102),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2677,(R Z5551 u109 109),Z2677,Z2677⟩,⟨Z3424,Z6394,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),Z4604,(R (R Z7596 u64 64) u94 94),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),(R (R Z5200 u26 26) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2763 53),(R (R Z5707 u102 102) u126 126),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3674,(R Z6669 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3886,(R Z6972 u94 94),(R u4 Z157 4)⟩,⟨Z1105,(R (R Z4919 u15 15) u126 126),Z1105,Z1105⟩,⟨Z2200,(R Z5335 u26 26),Z2200,Z2200⟩,⟨(R u121 Z2976 121),Z5962,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4200,(R Z7147 u74 74),(R u4 Z353 4)⟩,⟨(R u57 Z1248 57),(R (R (R Z5029 u15 15) u109 109) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5451 u91 91) u102 102),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3244,Z6226,Z3244,Z3244⟩⟩,⟨⟨(R u78 Z633 78),Z4386,Z7425,(R u78 Z633 78)⟩,⟨(R u96 Z1642 96),Z5114,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2705,(R Z5568 u112 112),Z2705,Z2705⟩,⟨Z3489,(R Z6454 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z905,(R Z4636 u109 109),(R Z7644 u94 94),Z905⟩,⟨(R u53 Z1888 53),(R Z5221 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2843 117),Z5811,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3732,(R Z6730 u64 64),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3787,(R Z6805 u64 64),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),(R Z4672 u112 112),(R Z7736 u94 94),(R Z969 u91 91)⟩,⟨(R u103 Z2018 103),Z5282,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2901,(R (R Z5833 u109 109) u126 126),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4096 u15 15) u112 112),(R Z7051 u74 74),(R u1 Z180 1)⟩,⟨Z1148,(R (R Z4946 u15 15) u26 26),Z1148,Z1148⟩,⟨Z2237,(R Z5389 u26 26),Z2237,Z2237⟩,⟨(R u121 Z3039 121),(R Z6061 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4254 u26 26) u91 91),Z7200,(R u65 Z430 65)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R Z5050 u15 15),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨Z2600,(R (R Z5490 u91 91) u112 112),Z2600,Z2600⟩,⟨Z3337,Z6298,Z3337,Z3337⟩⟩,⟨⟨Z745,(R Z4416 u126 126),Z7466,Z745⟩,⟨(R Z1736 u42 42),(R Z5168 u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2732 53),(R Z5676 u102 102),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3575,(R Z6557 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R Z6884 u74 74),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R Z4701 u126 126),(R Z7781 u64 64),(R u68 Z1015 68)⟩,⟨(R Z2053 u39 39),Z5300,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2921 57),(R Z5849 u112 112),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z249 u14 14),Z4122,(R Z7080 u74 74),(R Z249 u14 14)⟩,⟨Z1181,(R (R Z4965 u15 15) u91 91),Z1181,Z1181⟩,⟨(R u106 Z2272 106),(R Z5405 u26 26),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3092,(R (R Z6130 u74 74) u94 94),Z3092,Z3092⟩⟩,⟨⟨Z541,(R Z4302 u26 26),Z7285,Z541⟩,⟨(R Z1498 u94 94),(R (R Z5073 u26 26) u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2660,(R (R Z5506 u91 91) u126 126),Z2660,Z2660⟩,⟨Z3384,(R Z6345 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4505 u102 102) u126 126),(R Z7502 u94 94),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1805,(R Z5185 u126 126),Z1805,Z1805⟩,⟨(R u117 Z2751 117),(R Z5693 u102 102),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3625,(R Z6626 u64 64),Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3874,Z6933,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4904 u15 15),(R Z7841 u64 64),(R u117 Z1067 117)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R (R (R Z5320 u26 26) u91 91) u112 112),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u121 Z2940 121),Z5865,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u103 Z327 103),Z4174,(R Z7116 u74 74),(R u103 Z327 103)⟩,⟨(R u96 Z1216 96),(R (R Z4998 u15 15) u102 102),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2407,(R Z5425 u91 91),Z2407,Z2407⟩,⟨(R (R Z3181 u46 46) u64 64),Z6174,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u92 (R u68 Z592 68) 92),(R Z4352 u91 91),(R Z7396 u64 64),(R u92 (R u68 Z592 68) 92)⟩,⟨(R u96 Z1587 96),(R Z5096 u91 91),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2684,Z5556,Z2684,Z2684⟩,⟨Z3441,(R Z6409 u94 94),Z3441,Z3441⟩⟩,⟨⟨Z859,(R Z4614 u126 126),Z7602,Z859⟩,⟨(R u68 Z1853 68),(R Z5205 u26 26),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2805 u102 102) u126 126),(R (R Z5794 u109 109) u126 126),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,⟨Z3691,Z6680,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4054 u15 15),(R Z6981 u64 64),(R u68 Z161 68)⟩,⟨Z1121,(R Z4923 u15 15),Z1121,Z1121⟩,⟨Z2213,(R Z5339 u26 26),Z2213,Z2213⟩,⟨Z2999,Z5982,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z367 68),Z4218,(R Z7153 u74 74),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R (R Z5033 u15 15) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5474 u91 91) u112 112),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3260,Z6238,Z3260,Z3260⟩⟩,⟨⟨(R u78 Z680 78),(R Z4393 u112 112),Z7429,(R u78 Z680 78)⟩,⟨(R u96 Z1652 96),(R Z5132 u102 102),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2710,Z5572,Z2710,Z2710⟩,⟨Z3498,Z6470,Z3498,Z3498⟩⟩,⟨⟨Z914,(R (R Z4642 u109 109) u126 126),(R Z7649 u94 94),Z914⟩,⟨Z1931,(R Z5228 u112 112),Z1931,Z1931⟩,⟨(R u117 Z2847 117),Z5815,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3738,(R (R Z6738 u74 74) u94 94),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R Z6828 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),Z4678,(R Z7749 u94 94),(R u4 Z980 4)⟩,⟨(R u103 Z2025 103),(R Z5286 u109 109),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2905,(R (R Z5837 u109 109) u126 126),Z2905,Z2905⟩⟩,⟨⟨(R u1 Z193 1),(R Z4102 u15 15),(R Z7062 u74 74),(R u1 Z193 1)⟩,⟨Z1156,(R (R (R Z4950 u15 15) u26 26) u126 126),Z1156,Z1156⟩,⟨Z2241,(R (R Z5393 u26 26) u109 109),Z2241,Z2241⟩,⟨(R (R Z3074 u28 28) u64 64),Z6082,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4267 u26 26) u102 102),(R Z7228 u94 94),(R (R Z462 u14 14) u42 42)⟩,⟨Z1450,(R (R Z5054 u15 15) u126 126),Z1450,Z1450⟩,⟨Z2607,(R Z5494 u91 91),Z2607,Z2607⟩,⟨Z3352,Z6313,Z3352,Z3352⟩⟩,⟨⟨Z749,(R (R Z4484 u102 102) u109 109),Z7472,Z749⟩,⟨(R u106 Z1752 106),(R Z5172 u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2738 117),(R (R (R Z5680 u102 102) u109 109) u112 112),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3591,(R (R Z6566 u64 64) u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3837,(R Z6892 u74 74),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),Z4710,(R Z7786 u64 64),(R u53 Z1032 53)⟩,⟨(R (R Z2082 u102 102) u112 112),Z5304,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u57 Z2928 57),Z5853,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4142 u102 102),(R Z7095 u74 74),(R u78 Z262 78)⟩,⟨Z1189,(R (R Z4972 u15 15) u112 112),Z1189,Z1189⟩,⟨(R u106 Z2284 106),(R Z5409 u26 26),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u92 Z3096 92),(R Z6138 u74 74),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨Z546,(R Z4310 u26 26),Z7295,Z546⟩,⟨(R (R (R Z1523 u14 14) u26 26) u32 32),(R (R Z5081 u26 26) u112 112),(R (R (R Z1523 u14 14) u26 26) u32 32),(R (R (R Z1523 u14 14) u26 26) u32 32)⟩,⟨Z2665,(R (R Z5524 u102 102) u109 109),Z2665,Z2665⟩,⟨Z3390,Z6354,Z3390,Z3390⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R Z4512 u102 102),(R Z7551 u64 64),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u4 Z1822 4),Z5189,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2755 53),(R Z5697 u102 102),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3641,Z6646,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3878,Z6939,(R u4 Z143 4)⟩,⟨Z1087,(R (R Z4909 u15 15) u102 102),(R Z7848 u64 64),Z1087⟩,⟨(R u110 (R u106 Z2174 106) 110),(R (R Z5324 u26 26) u91 91),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u121 Z2944 121),(R Z5869 u126 126),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4181 u126 126),(R (R Z7135 u74 74) u94 94),(R u4 Z339 4)⟩,⟨Z1221,(R (R Z5021 u15 15) u109 109),Z1221,Z1221⟩,⟨(R u103 Z2445 103),(R (R Z5429 u91 91) u126 126),(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3230,(R Z6194 u94 94),Z3230,Z3230⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4360 u91 91),(R Z7410 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨Z1594,(R (R Z5100 u91 91) u126 126),Z1594,Z1594⟩,⟨Z2693,(R Z5560 u109 109),Z2693,Z2693⟩,⟨Z3469,Z6426,Z3469,Z3469⟩⟩,⟨⟨Z887,Z4620,Z7621,Z887⟩,⟨(R u68 Z1860 68),(R Z5213 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2810 53),(R (R Z5800 u112 112) u126 126),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3703,Z6702,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4062 u15 15) u91 91),(R Z7021 u64 64),(R u68 Z165 68)⟩,⟨(R Z1126 u94 94),(R (R Z4930 u15 15) u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2220,(R (R Z5357 u26 26) u102 102),Z2220,Z2220⟩,⟨(R u57 Z3003 57),Z6002,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4226 u112 112),(R Z7161 u74 74),(R u68 Z377 68)⟩,⟨(R u92 Z1316 92),(R (R Z5037 u15 15) u112 112),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5478 u91 91),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u96 Z3297 96),Z6258,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),Z4400,(R Z7444 u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u1 Z1672 1),(R (R Z5136 u102 102) u126 126),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2716,Z5576,Z2716,Z2716⟩,⟨Z3506,(R Z6490 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z926,(R Z4649 u112 112),Z7657,Z926⟩,⟨(R Z1948 u46 46),Z5232,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2878,(R (R Z5820 u109 109) u112 112),Z2878,Z2878⟩,⟨Z3756,(R (R Z6747 u64 64) u74 74),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,Z6787,(R u1 Z7 1)⟩,⟨Z940,(R Z4656 u112 112),Z7675,Z940⟩,⟨(R u103 Z2007 103),(R (R Z5251 u102 102) u112 112),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2891,(R (R Z5826 u109 109) u126 126),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z170 68),(R Z4085 u15 15),(R Z7037 u74 74),(R u68 Z170 68)⟩,⟨Z1132,(R Z4936 u15 15),Z1132,Z1132⟩,⟨Z2225,(R (R Z5362 u26 26) u102 102),Z2225,Z2225⟩,⟨(R u57 Z3014 57),(R Z6026 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4242,(R (R Z7171 u64 64) u74 74),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R Z5042 u15 15),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2576,(R (R Z5483 u91 91) u109 109),Z2576,Z2576⟩,⟨Z3319,Z6276,Z3319,Z3319⟩⟩,⟨⟨Z738,Z4407,(R (R Z7452 u64 64) u94 94),Z738⟩,⟨(R u65 Z1698 65),Z5160,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2724 53),Z5581,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3540,(R Z6538 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3806,Z6869,(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z4688 u126 126),(R (R Z7758 u64 64) u94 94),(R u68 Z1002 68)⟩,⟨Z2030,(R Z5291 u109 109),Z2030,Z2030⟩,⟨Z2910,(R Z5842 u112 112),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z212 65),(R Z4112 u15 15),(R (R Z7072 u74 74) u94 94),(R u65 Z212 65)⟩,⟨Z1165,(R (R (R Z4958 u15 15) u91 91) u109 109),Z1165,Z1165⟩,⟨Z2259,(R (R Z5398 u26 26) u112 112),Z2259,Z2259⟩,⟨Z3084,(R Z6106 u74 74),Z3084,Z3084⟩⟩,⟨⟨(R Z515 u15 15),(R Z4290 u26 26),(R Z7252 u94 94),(R Z515 u15 15)⟩,⟨Z1471,(R Z5061 u102 102),Z1471,Z1471⟩,⟨Z2623,(R Z5499 u91 91),Z2623,Z2623⟩,⟨Z3372,Z6326,Z3372,Z3372⟩⟩,⟨⟨Z754,(R Z4492 u102 102),Z7481,Z754⟩,⟨Z1789,Z5178,Z1789,Z1789⟩,⟨(R u117 Z2743 117),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3598,Z6594,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3859,Z6902,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),Z4720,(R Z7807 u64 64),(R u117 Z1053 117)⟩,⟨(R u57 Z2102 57),Z5309,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2933 121),(R Z5858 u126 126),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4160 u109 109),(R (R Z7108 u74 74) u94 94),(R Z304 u39 39)⟩,⟨Z1205,(R (R Z4977 u15 15) u126 126),Z1205,Z1205⟩,⟨(R Z2318 u46 46),(R (R Z5415 u26 26) u126 126),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6149 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4334 u91 91),(R Z7331 u64 64),(R u4 Z561 4)⟩,⟨Z1568,(R (R Z5086 u26 26) u126 126),Z1568,Z1568⟩,⟨Z2673,(R Z5529 u102 102),Z2673,Z2673⟩,⟨Z3418,Z6374,Z3418,Z3418⟩⟩,⟨⟨Z833,Z4598,Z7575,Z833⟩,⟨(R u4 Z1833 4),(R Z5194 u26 26),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2760 53),(R Z5704 u102 102),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3649,Z6662,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3883,(R Z6958 u64 64),(R u4 Z154 4)⟩,⟨Z1098,(R Z4916 u15 15),Z1098,Z1098⟩,⟨Z2194,(R (R Z5332 u26 26) u109 109),Z2194,Z2194⟩,⟨(R u57 Z2951 57),Z5947,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4194 u91 91),(R Z7143 u74 74),(R u4 Z347 4)⟩,⟨(R u96 Z1228 96),(R Z5026 u15 15),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2461,(R (R Z5448 u91 91) u102 102),Z2461,Z2461⟩,⟨(R Z3235 u64 64),Z6214,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4368 u91 91),Z7421,(R u78 Z627 78)⟩,⟨(R u96 (R u92 Z1638 92) 96),Z5110,(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨Z2700,(R Z5565 u109 109),Z2700,Z2700⟩,⟨Z3475,(R Z6446 u64 64),Z3475,Z3475⟩⟩,⟨⟨Z899,(R Z4629 u109 109),(R Z7631 u64 64),Z899⟩,⟨(R u53 Z1877 53),(R Z5218 u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2834 117),Z5807,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3726,Z6716,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3780,Z6797,(R u1 Z11 1)⟩,⟨Z966,(R (R Z4665 u112 112) u126 126),(R Z7686 u64 64),Z966⟩,⟨(R u103 Z2011 103),(R Z5277 u109 109),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2897,(R (R Z5830 u109 109) u126 126),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4090 u15 15) u109 109),(R Z7046 u74 74),(R u68 Z174 68)⟩,⟨Z1138,(R (R Z4943 u15 15) u26 26),Z1138,Z1138⟩,⟨Z2234,(R Z5386 u26 26),Z2234,Z2234⟩,⟨(R u121 Z3028 121),Z6046,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4248 u126 126),Z7190,(R u65 Z424 65)⟩,⟨(R u96 (R u92 Z1433 92) 96),(R Z5046 u15 15),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨Z2585,(R (R Z5487 u91 91) u109 109),Z2585,Z2585⟩,⟨Z3327,(R Z6292 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z742,(R Z4413 u126 126),Z7459,Z742⟩,⟨Z1724,(R (R Z5165 u109 109) u112 112),Z1724,Z1724⟩,⟨(R u53 Z2728 53),Z5585,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3548,(R Z6548 u94 94),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,(R Z6877 u64 64),(R u65 Z28 65)⟩,⟨(R u92 (R u68 Z1010 68) 92),Z4696,(R (R Z7767 u64 64) u94 94),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z2046,(R Z5297 u112 112),Z2046,Z2046⟩,⟨(R u57 Z2917 57),(R Z5846 u112 112),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4116 u15 15) u126 126),(R Z7076 u74 74),(R u65 Z219 65)⟩,⟨Z1178,(R (R Z4962 u15 15) u91 91),Z1178,Z1178⟩,⟨(R Z2268 u42 42),(R (R Z5402 u26 26) u112 112),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u92 Z3088 92),(R Z6118 u74 74),(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨Z526,(R Z4296 u26 26),(R Z7277 u64 64),Z526⟩,⟨(R Z1495 u94 94),Z5069,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2648,(R Z5503 u91 91),Z2648,Z2648⟩,⟨Z3378,Z6338,Z3378,Z3378⟩⟩,⟨⟨Z758,(R Z4500 u102 102),(R Z7488 u64 64),Z758⟩,⟨Z1799,Z5182,Z1799,Z1799⟩,⟨(R u117 Z2748 117),(R (R Z5690 u102 102) u112 112),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3606,Z6606,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3866,(R Z6916 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),Z4728,(R Z7831 u64 64),(R u117 Z1062 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5313 u26 26) u91 91),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2937 121),(R Z5862 u126 126),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u103 Z316 103),Z4166,(R Z7112 u74 74),(R u103 Z316 103)⟩,⟨Z1212,(R (R (R Z4995 u15 15) u102 102) u112 112),Z1212,Z1212⟩,⟨Z2401,(R Z5422 u91 91),Z2401,Z2401⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6166 u64 64) u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4342 u91 91) u112 112),(R (R Z7361 u64 64) u94 94),(R u68 Z581 68)⟩,⟨(R u96 Z1581 96),(R Z5093 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2679,(R Z5552 u112 112),Z2679,Z2679⟩,⟨Z3425,(R Z6398 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z849 65),Z4606,Z7597,(R u65 Z849 65)⟩,⟨(R u4 Z1838 4),(R (R Z5201 u26 26) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2780 117),(R Z5791 u109 109),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3675,(R Z6670 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3954,Z6975,(R u4 Z158 4)⟩,⟨Z1108,(R Z4920 u15 15),Z1108,Z1108⟩,⟨Z2207,(R Z5336 u26 26),Z2207,Z2207⟩,⟨(R u121 (R u106 Z2980 106) 121),Z5970,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4206 u102 102),(R Z7150 u74 74),(R u68 Z361 68)⟩,⟨(R u57 Z1250 57),(R (R Z5030 u15 15) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R (R Z5452 u91 91) u102 102) u126 126),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3247,(R Z6230 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z637,Z4388,Z7426,Z637⟩,⟨(R u96 (R u92 Z1649 92) 96),(R Z5129 u102 102),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2706,(R Z5569 u112 112),Z2706,Z2706⟩,⟨Z3491,(R Z6456 u94 94),Z3491,Z3491⟩⟩,⟨⟨Z908,(R Z4638 u109 109),(R Z7645 u94 94),Z908⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5223 u102 102),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z5812 u126 126),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,⟨Z3733,(R Z6733 u74 74),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,Z6809,(R u1 Z15 1)⟩,⟨Z970,Z4673,(R Z7738 u94 94),Z970⟩,⟨(R u103 Z2021 103),(R Z5283 u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2902,(R Z5834 u109 109),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z186 1),(R Z4098 u15 15),(R (R Z7052 u64 64) u74 74),(R u1 Z186 1)⟩,⟨Z1151,(R (R Z4947 u15 15) u26 26),Z1151,Z1151⟩,⟨Z2238,(R (R (R Z5390 u26 26) u109 109) u112 112),Z2238,Z2238⟩,⟨(R Z3050 u91 91),Z6070,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4258 u26 26),(R Z7201 u64 64),(R u65 Z431 65)⟩,⟨(R u96 (R u92 Z1439 92) 96),(R Z5051 u15 15),(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨Z2601,(R (R Z5491 u91 91) u112 112),Z2601,Z2601⟩,⟨Z3339,Z6302,Z3339,Z3339⟩⟩,⟨⟨Z746,Z4418,(R Z7467 u64 64),Z746⟩,⟨(R Z1738 u42 42),(R Z5169 u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2735 53),(R Z5677 u102 102),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3577,(R Z6561 u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R Z6886 u74 74),(R u65 Z32 65)⟩,⟨(R u92 (R u68 Z1016 68) 92),(R Z4702 u126 126),Z7782,(R u92 (R u68 Z1016 68) 92)⟩,⟨(R Z2055 u39 39),(R Z5301 u126 126),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2922 57),(R (R Z5850 u112 112) u126 126),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4126 u26 26),(R (R Z7081 u64 64) u74 74),(R Z250 u14 14)⟩,⟨Z1182,(R (R Z4967 u15 15) u102 102),Z1182,Z1182⟩,⟨Z2276,(R (R Z5406 u26 26) u126 126),Z2276,Z2276⟩,⟨(R u92 Z3093 92),(R Z6134 u74 74),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4305 u26 26) u126 126),(R Z7286 u64 64),(R Z543 u91 91)⟩,⟨Z1499,(R (R Z5076 u26 26) u102 102),Z1499,Z1499⟩,⟨Z2661,(R Z5507 u91 91),Z2661,Z2661⟩,⟨Z3385,(R Z6346 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4506 u102 102) u126 126),(R Z7511 u64 64),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u103 Z1808 103),Z5186,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2752 117),(R Z5694 u102 102),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3632,(R Z6628 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3875,Z6934,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4905 u15 15) u26 26),(R Z7842 u64 64),(R u117 Z1069 117)⟩,⟨(R u106 Z2164 106),(R (R Z5321 u26 26) u91 91),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2941 121),(R Z5866 u126 126),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z328,Z4175,(R (R Z7117 u64 64) u74 74),Z328⟩,⟨(R u96 Z1217 96),(R (R Z4999 u15 15) u102 102),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2413,(R Z5426 u91 91),Z2413,Z2413⟩,⟨(R (R Z3182 u46 46) u64 64),Z6176,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z599,(R Z4354 u91 91),(R Z7397 u64 64),Z599⟩,⟨(R u96 Z1588 96),(R Z5097 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2689,(R Z5557 u126 126),Z2689,Z2689⟩,⟨Z3443,Z6414,Z3443,Z3443⟩⟩,⟨⟨Z864,(R Z4616 u126 126),Z7603,Z864⟩,⟨(R u68 Z1854 68),(R (R Z5206 u26 26) u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2806,(R Z5795 u109 109),Z2806,Z2806⟩,⟨Z3692,Z6682,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4056 u15 15),(R (R Z7000 u64 64) u94 94),(R u68 Z162 68)⟩,⟨(R Z1123 u94 94),(R (R Z4925 u15 15) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2215,(R (R Z5354 u26 26) u102 102),Z2215,Z2215⟩,⟨(R u57 Z3000 57),(R Z5989 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4219,(R Z7156 u74 74),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z5034 u15 15) u109 109) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5475 u91 91),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3261,Z6242,Z3261,Z3261⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4394 u112 112),Z7431,(R u110 (R u78 Z682 78) 110)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5133 u102 102),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2713,Z5573,Z2713,Z2713⟩,⟨Z3501,Z6474,Z3501,Z3501⟩⟩,⟨⟨Z915,(R (R Z4643 u109 109) u126 126),(R Z7650 u94 94),Z915⟩,⟨Z1937,Z5229,Z1937,Z1937⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z5816 u126 126),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,⟨Z3739,(R Z6742 u74 74),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R (R Z6847 u64 64) u94 94),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),Z4682,(R Z7751 u94 94),(R u4 Z982 4)⟩,⟨(R u103 Z2026 103),(R Z5287 u109 109),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2906,(R Z5838 u112 112),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z202 65),(R Z4104 u15 15),(R Z7066 u74 74),(R u65 Z202 65)⟩,⟨Z1158,(R (R Z4951 u15 15) u26 26),Z1158,Z1158⟩,⟨Z2242,(R (R Z5394 u26 26) u109 109),Z2242,Z2242⟩,⟨(R (R Z3075 u28 28) u64 64),Z6094,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R (R Z4268 u26 26) u102 102),Z7233,(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨Z1455,(R Z5055 u15 15),Z1455,Z1455⟩,⟨Z2608,(R Z5495 u91 91),Z2608,Z2608⟩,⟨Z3353,Z6314,Z3353,Z3353⟩⟩,⟨⟨Z750,(R (R Z4488 u102 102) u112 112),(R Z7473 u64 64),Z750⟩,⟨(R Z1761 u102 102),(R Z5173 u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2739 117),(R (R Z5681 u102 102) u109 109),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3593,(R (R Z6568 u64 64) u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3839,(R Z6896 u74 74),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1036 53),Z4712,Z7788,(R u53 Z1036 53)⟩,⟨Z2083,(R Z5305 u126 126),Z2083,Z2083⟩,⟨(R u57 Z2929 57),Z5854,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4144 u102 102),(R Z7101 u74 74),(R u78 Z268 78)⟩,⟨Z1192,(R Z4973 u15 15),Z1192,Z1192⟩,⟨(R Z2293 u112 112),(R Z5411 u26 26),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u92 Z3097 92),(R Z6140 u74 74),(R u92 Z3097 92),(R u92 Z3097 92)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4312 u26 26),Z7301,(R u4 Z548 4)⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),(R Z5082 u26 26),(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,⟨Z2666,(R (R Z5525 u102 102) u112 112),Z2666,Z2666⟩,⟨Z3412,(R Z6361 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4590 u109 109),(R Z7556 u64 64),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u4 Z1825 4),(R Z5190 u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2756 53),(R Z5699 u102 102),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3642,(R Z6650 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3879,Z6940,(R u4 Z144 4)⟩,⟨Z1088,(R Z4912 u15 15),(R Z7852 u64 64),Z1088⟩,⟨(R u106 Z2176 106),(R (R (R Z5325 u26 26) u91 91) u126 126),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2945 121),Z5870,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4182 u126 126),(R (R (R Z7136 u64 64) u74 74) u94 94),(R u4 Z340 4)⟩,⟨(R u96 Z1222 96),(R (R Z5022 u15 15) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2446,(R Z5430 u91 91),Z2446,Z2446⟩,⟨Z3231,Z6200,Z3231,Z3231⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4362 u91 91) u126 126),Z7411,(R (R Z621 u14 14) u15 15)⟩,⟨Z1595,(R Z5101 u91 91),Z1595,Z1595⟩,⟨Z2694,(R Z5561 u109 109),Z2694,Z2694⟩,⟨Z3470,Z6430,Z3470,Z3470⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4622 u109 109) u112 112),(R Z7622 u64 64),(R Z888 u26 26)⟩,⟨(R u68 Z1862 68),(R (R Z5214 u91 91) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2817 53),(R Z5801 u112 112),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3706,(R Z6706 u64 64),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4064 u15 15) u91 91),(R Z7026 u64 64),(R u68 Z166 68)⟩,⟨(R Z1127 u94 94),(R Z4932 u15 15),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2221,(R (R Z5358 u26 26) u102 102),Z2221,Z2221⟩,⟨(R u57 Z3010 57),Z6006,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4228 u112 112),(R (R Z7162 u64 64) u74 74),(R u68 Z378 68)⟩,⟨(R u92 Z1329 92),(R (R Z5038 u15 15) u112 112),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5479 u91 91) u126 126),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u96 Z3299 96),Z6262,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z732,Z4402,(R Z7447 u94 94),Z732⟩,⟨(R u1 Z1677 1),(R Z5137 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2717,Z5577,Z2717,Z2717⟩,⟨Z3527,(R Z6492 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z928,(R Z4650 u112 112),(R Z7659 u64 64),Z928⟩,⟨(R Z1949 u46 46),(R Z5233 u126 126),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2880 u64 64),(R (R (R Z5821 u109 109) u112 112) u126 126),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3758,Z6750,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,Z6788,(R u1 Z8 1)⟩,⟨Z942,(R Z4658 u112 112),(R Z7677 u64 64),Z942⟩,⟨(R u103 Z2008 103),(R Z5252 u102 102),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2892,(R Z5827 u109 109),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z171 68),(R Z4086 u15 15),(R Z7038 u74 74),(R u68 Z171 68)⟩,⟨Z1134,(R (R (R Z4937 u15 15) u26 26) u91 91),Z1134,Z1134⟩,⟨Z2228,(R (R Z5382 u26 26) u109 109),Z2228,Z2228⟩,⟨(R u57 Z3015 57),(R Z6028 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4244,(R (R Z7172 u64 64) u74 74),(R u1 Z392 1)⟩,⟨Z1367,(R Z5043 u15 15),Z1367,Z1367⟩,⟨Z2580,(R (R Z5484 u91 91) u109 109),Z2580,Z2580⟩,⟨Z3321,Z6282,Z3321,Z3321⟩⟩,⟨⟨Z739,Z4408,Z7455,Z739⟩,⟨(R u65 Z1700 65),Z5161,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2725 53),(R Z5582 u126 126),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3543,(R Z6541 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3808,Z6872,(R u65 Z25 65)⟩,⟨(R u92 (R u68 Z1004 68) 92),Z4690,(R Z7760 u94 94),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z2041,(R Z5294 u112 112),Z2041,Z2041⟩,⟨Z2911,(R Z5843 u112 112),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4113 u15 15) u126 126),(R Z7073 u74 74),(R u65 Z213 65)⟩,⟨Z1172,(R (R (R Z4959 u15 15) u91 91) u112 112),Z1172,Z1172⟩,⟨Z2261,(R (R Z5399 u26 26) u112 112),Z2261,Z2261⟩,⟨(R u92 Z3085 92),(R Z6110 u74 74),(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨Z517,(R Z4292 u26 26),(R Z7254 u94 94),Z517⟩,⟨Z1472,Z5064,Z1472,Z1472⟩,⟨Z2634,(R Z5500 u91 91),Z2634,Z2634⟩,⟨Z3373,Z6328,Z3373,Z3373⟩⟩,⟨⟨Z755,(R Z4493 u102 102),(R Z7482 u64 64),Z755⟩,⟨(R Z1790 u39 39),Z5179,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2744 117),(R (R Z5686 u102 102) u109 109),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3599,(R Z6597 u64 64),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3860,Z6905,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4722 u126 126),(R Z7816 u64 64),(R u117 Z1056 117)⟩,⟨(R Z2105 u42 42),(R Z5310 u126 126),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u121 Z2934 121),Z5859,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4161 u112 112),(R Z7109 u74 74),(R (R Z306 u15 15) u39 39)⟩,⟨(R Z1207 u32 32),(R Z4978 u15 15),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2319 u46 46),(R Z5416 u26 26),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6150 u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4336 u91 91),(R Z7333 u94 94),(R u4 Z564 4)⟩,⟨Z1571,(R Z5087 u26 26),Z1571,Z1571⟩,⟨Z2674,(R (R Z5530 u102 102) u126 126),Z2674,Z2674⟩,⟨Z3420,Z6378,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z840 65),Z4600,(R Z7577 u64 64),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),(R (R Z5196 u26 26) u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),(R (R Z5705 u102 102) u126 126),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3651,Z6664,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3884,(R Z6961 u94 94),(R u4 Z155 4)⟩,⟨Z1100,(R Z4917 u15 15),Z1100,Z1100⟩,⟨Z2196,(R (R Z5333 u26 26) u112 112),Z2196,Z2196⟩,⟨(R u121 Z2974 121),Z5954,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4196 u91 91),(R (R Z7144 u64 64) u74 74),(R u4 Z351 4)⟩,⟨Z1231,(R (R Z5027 u15 15) u126 126),Z1231,Z1231⟩,⟨Z2463,(R (R Z5449 u91 91) u102 102),Z2463,Z2463⟩,⟨Z3237,Z6222,Z3237,Z3237⟩⟩,⟨⟨(R u78 Z628 78),(R Z4374 u102 102),(R Z7422 u64 64),(R u78 Z628 78)⟩,⟨(R u96 (R u92 Z1639 92) 96),Z5111,(R u96 (R u92 Z1639 92) 96),(R u96 (R u92 Z1639 92) 96)⟩,⟨Z2703,(R Z5566 u112 112),Z2703,Z2703⟩,⟨Z3479,(R Z6448 u64 64),Z3479,Z3479⟩⟩,⟨⟨Z901,(R Z4632 u109 109),(R Z7632 u64 64),Z901⟩,⟨(R u53 Z1879 53),(R Z5219 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z5808,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,⟨Z3727,Z6719,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3784,Z6798,(R u1 Z12 1)⟩,⟨(R Z967 u91 91),(R (R Z4666 u112 112) u126 126),(R Z7687 u64 64),(R Z967 u91 91)⟩,⟨(R u103 Z2012 103),Z5280,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2899,(R Z5831 u109 109),Z2899,Z2899⟩⟩,⟨⟨Z175,(R (R Z4092 u15 15) u109 109),(R Z7047 u74 74),Z175⟩,⟨Z1141,(R (R (R Z4944 u15 15) u26 26) u109 109),Z1141,Z1141⟩,⟨Z2235,(R Z5387 u26 26),Z2235,Z2235⟩,⟨(R u121 Z3036 121),Z6050,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4250,Z7196,(R u65 Z427 65)⟩,⟨(R u92 Z1435 92),(R Z5047 u15 15),(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨Z2598,(R (R Z5488 u91 91) u112 112),Z2598,Z2598⟩,⟨Z3331,Z6293,Z3331,Z3331⟩⟩,⟨⟨Z743,(R Z4414 u126 126),(R Z7460 u64 64),Z743⟩,⟨(R Z1734 u42 42),(R Z5166 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2729 53),(R Z5586 u126 126),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3550,(R Z6549 u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3827,(R Z6882 u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),Z4698,(R (R Z7768 u64 64) u94 94),(R u68 Z1012 68)⟩,⟨Z2047,Z5298,Z2047,Z2047⟩,⟨(R u57 Z2918 57),(R Z5847 u112 112),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z225,(R Z4118 u15 15),(R Z7077 u74 74),Z225⟩,⟨Z1179,(R (R Z4963 u15 15) u91 91),Z1179,Z1179⟩,⟨(R u106 Z2270 106),(R Z5403 u26 26),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3090,(R Z6122 u74 74),Z3090,Z3090⟩⟩,⟨⟨Z532,(R Z4298 u26 26),Z7281,Z532⟩,⟨(R Z1496 u94 94),(R Z5071 u126 126),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2649,(R (R Z5504 u91 91) u126 126),Z2649,Z2649⟩,⟨Z3380,Z6340,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4502 u102 102),Z7492,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u103 Z1802 103),Z5183,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2749 117),(R (R (R Z5691 u102 102) u112 112) u126 126),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3613,Z6610,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3868,Z6917,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4730 u126 126),(R Z7832 u64 64),(R u117 Z1064 117)⟩,⟨(R u121 Z2123 121),(R (R (R Z5315 u26 26) u91 91) u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),Z5863,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u103 Z317 103),Z4169,(R Z7113 u74 74),(R u103 Z317 103)⟩,⟨(R u96 Z1213 96),(R (R Z4996 u15 15) u102 102),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2402,(R (R Z5423 u91 91) u109 109),Z2402,Z2402⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6168 u64 64) u74 74),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u92 (R u68 Z589 68) 92),(R (R Z4344 u91 91) u112 112),(R Z7387 u64 64),(R u92 (R u68 Z589 68) 92)⟩,⟨(R u96 Z1582 96),(R (R Z5094 u91 91) u109 109),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2681,Z5554,Z2681,Z2681⟩,⟨Z3427,(R Z6400 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z851 65),Z4608,Z7599,(R u65 Z851 65)⟩,⟨(R u68 Z1848 68),(R Z5203 u26 26),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2783 117),(R Z5792 u109 109),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3677,(R Z6672 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4049 u15 15),Z6976,(R u68 Z159 68)⟩,⟨Z1114,(R (R Z4921 u15 15) u26 26),Z1114,Z1114⟩,⟨Z2210,(R Z5337 u26 26),Z2210,Z2210⟩,⟨(R u121 Z2981 121),Z5974,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4208 u102 102),(R (R Z7151 u64 64) u74 74),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R (R Z5031 u15 15) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5453 u91 91) u102 102),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3258,(R Z6232 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z639,(R Z4390 u109 109),Z7427,Z639⟩,⟨(R u96 (R u92 Z1650 92) 96),(R (R Z5130 u102 102) u109 109),(R u96 (R u92 Z1650 92) 96),(R u96 (R u92 Z1650 92) 96)⟩,⟨Z2707,(R (R Z5570 u112 112) u126 126),Z2707,Z2707⟩,⟨Z3493,Z6462,Z3493,Z3493⟩⟩,⟨⟨Z911,(R Z4640 u109 109),(R Z7646 u94 94),Z911⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5226,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2845 117),Z5813,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3735,(R Z6734 u74 74),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3792,(R Z6819 u94 94),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),Z4674,(R (R Z7740 u64 64) u94 94),(R u4 Z973 4)⟩,⟨(R u103 Z2023 103),Z5284,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2903,(R (R Z5835 u109 109) u126 126),Z2903,Z2903⟩⟩,⟨⟨(R u1 Z188 1),(R Z4100 u15 15),(R Z7053 u74 74),(R u1 Z188 1)⟩,⟨Z1152,(R (R Z4948 u15 15) u26 26),Z1152,Z1152⟩,⟨Z2239,(R (R Z5391 u26 26) u109 109),Z2239,Z2239⟩,⟨Z3052,Z6074,Z3052,Z3052⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4265 u26 26) u102 102),(R Z7214 u64 64),(R Z436 u74 74)⟩,⟨(R u92 (R Z1444 u91 91) 92),(R (R Z5052 u15 15) u126 126),(R u92 (R Z1444 u91 91) 92),(R u92 (R Z1444 u91 91) 92)⟩,⟨Z2602,(R (R (R Z5492 u91 91) u112 112) u126 126),Z2602,Z2602⟩,⟨Z3341,(R Z6309 u94 94),Z3341,Z3341⟩⟩,⟨⟨Z747,Z4420,Z7468,Z747⟩,⟨(R u106 Z1740 106),(R (R Z5170 u109 109) u126 126),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2736 53),(R (R Z5678 u102 102) u126 126),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3579,(R Z6562 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R Z6888 u74 74),(R u65 Z33 65)⟩,⟨Z1023,(R Z4704 u126 126),Z7784,Z1023⟩,⟨(R u103 Z2062 103),Z5302,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2926 57),(R Z5851 u112 112),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4130 u91 91),(R Z7089 u74 74),(R Z254 u14 14)⟩,⟨Z1185,(R Z4970 u15 15),Z1185,Z1185⟩,⟨Z2278,(R Z5407 u26 26),Z2278,Z2278⟩,⟨(R u92 Z3094 92),(R Z6136 u74 74),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4306 u26 26) u126 126),(R Z7291 u64 64),(R Z544 u91 91)⟩,⟨Z1509,(R Z5079 u26 26),Z1509,Z1509⟩,⟨Z2662,(R (R Z5508 u91 91) u126 126),Z2662,Z2662⟩,⟨Z3386,(R Z6348 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4508 u102 102) u126 126),(R (R Z7530 u64 64) u94 94),(R (R Z783 u15 15) u32 32)⟩,⟨Z1815,Z5187,Z1815,Z1815⟩,⟨Z2753,(R Z5695 u102 102),Z2753,Z2753⟩,⟨Z3633,Z6634,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3876,(R Z6936 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,(R (R Z4906 u15 15) u91 91),Z7846,Z1076⟩,⟨(R u110 (R u106 Z2167 106) 110),(R (R Z5322 u26 26) u91 91),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u121 Z2942 121),Z5867,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z334,Z4178,(R (R Z7131 u74 74) u94 94),Z334⟩,⟨Z1218,(R (R (R Z5000 u15 15) u102 102) u126 126),Z1218,Z1218⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z5427 u91 91),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R Z3183 u46 46),Z6186,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z618,(R Z4356 u91 91),Z7398,Z618⟩,⟨(R u96 Z1589 96),(R Z5098 u91 91),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2691,Z5558,Z2691,Z2691⟩,⟨Z3445,Z6418,Z3445,Z3445⟩⟩,⟨⟨Z871,Z4617,(R Z7604 u64 64),Z871⟩,⟨(R u68 Z1857 68),(R Z5207 u26 26),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2807 53),(R Z5798 u112 112),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3696,(R Z6686 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4058 u15 15) u26 26),(R Z7008 u64 64),(R u68 Z163 68)⟩,⟨(R Z1124 u94 94),(R Z4928 u15 15),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2216,(R (R (R Z5355 u26 26) u102 102) u109 109),Z2216,Z2216⟩,⟨(R u57 Z3001 57),(R Z5990 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4220,(R (R Z7157 u64 64) u74 74),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R (R Z5035 u15 15) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5476 u91 91),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3263,Z6246,Z3263,Z3263⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4396 u112 112),Z7432,(R u110 (R u78 Z687 78) 110)⟩,⟨Z1659,(R Z5134 u102 102),Z1659,Z1659⟩,⟨Z2714,Z5574,Z2714,Z2714⟩,⟨Z3503,Z6482,Z3503,Z3503⟩⟩,⟨⟨Z916,(R (R Z4644 u109 109) u126 126),(R (R Z7651 u64 64) u94 94),Z916⟩,⟨(R Z1945 u46 46),Z5230,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2859,(R (R Z5817 u109 109) u112 112),Z2859,Z2859⟩,⟨Z3741,(R Z6743 u74 74),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3797,(R Z6855 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),Z4684,(R (R Z7753 u64 64) u94 94),(R u4 Z986 4)⟩,⟨(R u103 Z2027 103),(R Z5288 u109 109),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2907,(R Z5839 u112 112),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z206 65),(R Z4106 u15 15),(R (R Z7067 u64 64) u74 74),(R u65 Z206 65)⟩,⟨Z1160,(R (R Z4952 u15 15) u91 91),Z1160,Z1160⟩,⟨Z2247,(R (R (R Z5395 u26 26) u109 109) u126 126),Z2247,Z2247⟩,⟨(R Z3076 u28 28),(R Z6098 u64 64),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R (R Z4281 u26 26) u109 109),(R Z7237 u64 64),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨Z1459,(R (R Z5056 u15 15) u126 126),Z1459,Z1459⟩,⟨Z2610,(R Z5496 u91 91),Z2610,Z2610⟩,⟨Z3355,Z6316,Z3355,Z3355⟩⟩,⟨⟨Z751,(R Z4489 u102 102),Z7474,Z751⟩,⟨Z1765,(R Z5175 u112 112),Z1765,Z1765⟩,⟨(R u117 Z2740 117),(R (R Z5682 u102 102) u109 109),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3594,Z6570,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3840,(R Z6899 u74 74),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4714 u126 126),(R Z7790 u64 64),(R u53 Z1038 53)⟩,⟨(R u57 Z2095 57),Z5306,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),(R Z5855 u126 126),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z277 u102 102),Z4154,(R Z7104 u74 74),(R Z277 u102 102)⟩,⟨Z1195,(R Z4974 u15 15),Z1195,Z1195⟩,⟨Z2308,(R Z5412 u26 26),Z2308,Z2308⟩,⟨(R u92 Z3098 92),(R Z6142 u74 74),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4314 u91 91),Z7305,(R u4 Z551 4)⟩,⟨Z1553,(R Z5083 u26 26),Z1553,Z1553⟩,⟨Z2667,(R Z5526 u102 102),Z2667,Z2667⟩,⟨Z3413,(R Z6362 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4592 u109 109),(R Z7560 u64 64),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1827 4),Z5191,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2757 53),(R Z5701 u102 102),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3644,(R Z6652 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3880,Z6941,(R u4 Z145 4)⟩,⟨Z1090,(R (R Z4913 u15 15) u109 109),Z1090,Z1090⟩,⟨(R u110 (R u106 Z2179 106) 110),(R (R Z5326 u26 26) u91 91),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z2946,(R Z5871 u126 126),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z341 4),(R Z4184 u126 126),(R Z7139 u74 74),(R u4 Z341 4)⟩,⟨(R u96 Z1223 96),(R Z5023 u15 15),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u103 Z2447 103),(R (R Z5445 u91 91) u102 102),(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨(R Z3232 u64 64),Z6202,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4363 u91 91) u126 126),Z7414,(R (R Z622 u14 14) u15 15)⟩,⟨Z1599,(R Z5103 u102 102),Z1599,Z1599⟩,⟨Z2697,(R Z5562 u109 109),Z2697,Z2697⟩,⟨Z3471,Z6438,Z3471,Z3471⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z4624 u109 109) u112 112),Z7624,(R Z889 u26 26)⟩,⟨(R u68 Z1863 68),(R (R Z5215 u91 91) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2819 53),Z5802,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3718,(R Z6708 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4066 u15 15),(R Z7030 u64 64),(R u68 Z167 68)⟩,⟨(R Z1128 u94 94),(R Z4933 u15 15),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2222,(R (R Z5359 u26 26) u102 102),Z2222,Z2222⟩,⟨(R u57 Z3011 57),Z6010,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4230,(R Z7165 u74 74),(R u68 Z379 68)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z5039 u15 15) u112 112),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5480 u91 91),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u96 Z3308 96),Z6266,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨Z733,Z4404,(R Z7448 u94 94),Z733⟩,⟨Z1680,(R Z5157 u109 109),Z1680,Z1680⟩,⟨Z2718,Z5578,Z2718,Z2718⟩,⟨Z3531,(R Z6533 u94 94),Z3531,Z3531⟩⟩,⟨⟨Z932,(R Z4652 u112 112),(R Z7666 u64 64),Z932⟩,⟨(R Z1950 u46 46),Z5234,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2881 u64 64),(R (R Z5822 u109 109) u112 112),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3759,Z6758,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37089 ok37089)
