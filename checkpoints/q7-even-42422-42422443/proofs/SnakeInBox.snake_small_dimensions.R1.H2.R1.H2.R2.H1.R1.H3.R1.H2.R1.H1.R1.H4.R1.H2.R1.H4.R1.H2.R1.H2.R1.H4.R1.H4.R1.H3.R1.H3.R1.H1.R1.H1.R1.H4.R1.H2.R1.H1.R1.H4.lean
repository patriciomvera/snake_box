import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s37271 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260685) (lf 846767999343181844) (lf 90117)) (node (lf 88521357615247) (lf 117656670355510) (lf 7674737355146901635140) (lf 88521357615247)) (node (lf 8523210783) (lf 9371900847131911159852) (lf 8523210783) (lf 8523210783)) (node (lf 1153042465383121056) (lf 1022418282294476848) (lf 1153042465383121056) (lf 1153042465383121056))) (node (node (lf 1253509) (lf 3260743) (lf 8117396137233185439766) (lf 1253509)) (node (lf 2751782949) (lf 1144030862041055237) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 1080981565829988406) (lf 14564270277) (lf 14564270277)) (node (lf 8855486620552901755048) (lf 6493893502061884063756) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5436219409) (lf 3449251) (lf 7674638256163890004000) (lf 5436219409)) (node (lf 61026184060967) (lf 125351036895260) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839167571) (lf 8855401042256591503444) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363505) (lf 8117396131735627300876) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3825475609) (lf 1080950781048127518) (lf 140750106181670) (lf 3825475609)) (node (lf 103915996995733) (lf 86866519310366) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108004270018969750) (lf 1022424877485293588) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17248985321) (lf 846767998940528654) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1597573) (lf 3277079) (lf 103364025892884) (lf 1597573)) (node (lf 1335331) (lf 1026922976333217797) (lf 8117504250012521594950) (lf 1335331)) (node (lf 55530505150531) (lf 837765193303277614) (lf 55530505150531) (lf 55530505150531)) (node (lf 130307766132933) (lf 1022425979412856888) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11476770955) (lf 3490133) (lf 8117540252421261557782) (lf 11476770955)) (node (lf 15637749925) (lf 1135032459349426276) (lf 15637749925) (lf 15637749925)) (node (lf 44535388872717) (lf 1135009369000869946) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859755) (lf 7674512144379207122956) (lf 1859755) (lf 1859755))) (node (node (lf 10134659219) (lf 113258623778823) (lf 1044938478381236256) (lf 10134659219)) (node (lf 1071953480082833550) (lf 131948912148508) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 51133264076821) (lf 9372026979807314968678) (lf 51133264076821) (lf 51133264076821)) (node (lf 679987) (lf 891789698342109196) (lf 679987) (lf 679987))) (node (node (lf 10404098780955983101962) (lf 1026915279751708679) (lf 7674728336952530599984) (lf 10404098780955983101962)) (node (lf 31339772698647) (lf 9371783745845017919518) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384921) (lf 1022435872735952918) (lf 14564384921) (lf 14564384921)) (node (lf 1024123) (lf 7305793436785970806798) (lf 1024123) (lf 1024123)))) (node (node (node (lf 565253) (lf 3309861) (lf 140747421237268) (lf 565253)) (node (lf 88255274414894044227608580) (lf 126450682920965) (lf 990910671586295896) (lf 88255274414894044227608580)) (node (lf 98531217785703672605851654) (lf 1144013269854765108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 17181409379) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 774698310208405636) (lf 3375461) (lf 846773497304055834) (lf 774698310208405636)) (node (lf 11068262641749675245580) (lf 1144052852273938437) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100948774286038799349235726) (lf 8486529196882861523002) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177901) (lf 6493947545257412608012) (lf 16175177901) (lf 16175177901))) (node (node (lf 83418980840616371656237060) (lf 116553869918215) (lf 1153042461624074272) (lf 83418980840616371656237060)) (node (lf 132503030849705) (lf 1135024762163740700) (lf 132503030849705) (lf 132503030849705)) (node (lf 134704738771093) (lf 124807187365900) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566517) (lf 7674512145478718750734) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237069845) (lf 927837189676056622) (lf 972880885953790008) (lf 51129237069845)) (node (lf 102816351084699) (lf 9298113863140357341214) (lf 102816351084699) (lf 102816351084699)) (node (lf 51132995575837) (lf 1022413883174158368) (lf 51132995575837) (lf 51132995575837)) (node (lf 2089087) (lf 5903633724897170210836) (lf 2089087) (lf 2089087)))) (node (node (node (lf 139269) (lf 3522869) (lf 720658410059857942) (lf 139269)) (node (lf 56628540153895) (lf 1080977167783411719) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646665) (lf 1080966172666970166) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 1022438075651555408) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 113811198828687) (lf 3359083) (lf 936833391197290522) (lf 113811198828687)) (node (lf 130304007577741) (lf 95661135872028) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523156041) (lf 1144046255204073548) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114734831) (lf 1153009474932572172) (lf 17114734831) (lf 17114734831))) (node (node (lf 118207768879251) (lf 783713205506916382) (lf 7674737337554715590692) (lf 118207768879251)) (node (lf 12148170915) (lf 783713200205316126) (lf 12148170915) (lf 12148170915)) (node (lf 52232641470535) (lf 1022418280012775438) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800631) (lf 846761401870663694) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214846487) (lf 954862082686615559) (lf 990900782289879110) (lf 2214846487)) (node (lf 483375) (lf 9371729710346070769708) (lf 483375) (lf 483375)) (node (lf 12913288357382309134366) (lf 1022424878559035428) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3162371) (lf 6493974571253223391252) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 90119) (lf 3244303) (lf 792714904586289172) (lf 90119)) (node (lf 87971601793174) (lf 126452763508790) (lf 7969930296323065118788) (lf 87971601793174)) (node (lf 3825606689) (lf 9372080991117006307372) (lf 3825606689) (lf 3825606689)) (node (lf 811043) (lf 936845486160740400) (lf 811043) (lf 811043))) (node (node (lf 1384593) (lf 3440973) (lf 972880883672088598) (lf 1384593)) (node (lf 3288670245) (lf 1026938369496236037) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 1080989262411497526) (lf 15638143177) (lf 15638143177)) (node (lf 909355) (lf 7674485122781442850828) (lf 909355) (lf 909355))) (node (node (lf 14026940559) (lf 3391869) (lf 1153018272367902752) (lf 14026940559)) (node (lf 3154436111) (lf 102259682131996) (lf 3154436111) (lf 3154436111)) (node (lf 1745107) (lf 9372026969911710318676) (lf 1745107) (lf 1745107)) (node (lf 132507057660081) (lf 891816089708183564) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805780631) (lf 1144001175831429150) (lf 140748629196838) (lf 10805780631)) (node (lf 101716973625493) (lf 1026907583170396190) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549287205854937160) (lf 124804502634516) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16443580601) (lf 1153012773601722382) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1597575) (lf 3195163) (lf 1153029266679037972) (lf 1597575)) (node (lf 12013838499) (lf 1144016568389681157) (lf 8117540278809540624454) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 8855274920576303972398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705543946405) (lf 124807724630084) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 13624270987) (lf 3211609) (lf 1153042460952985622) (lf 13624270987)) (node (lf 3154485291) (lf 1080990363332509798) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 8486430117691059191866) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194661) (lf 8559955859918876213260) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403111059) (lf 95660598853637) (lf 8117459193125526880288) (lf 10403111059)) (node (lf 62125695688749) (lf 963883575726948380) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726248130400632900) (lf 1022395190134030348) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007251) (lf 8117540246923703418892) (lf 2007251) (lf 2007251))) (node (node (lf 102815008776339) (lf 1080958476085460999) (lf 1153030368069730352) (lf 102815008776339)) (node (lf 3825655861) (lf 1080950779504328734) (lf 3825655861) (lf 3825655861)) (node (lf 1777817) (lf 1022405086678351898) (lf 1777817) (lf 1777817)) (node (lf 1711436586065756268) (lf 8117459183229922230286) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1613957) (lf 3227943) (lf 7674539171474529533974) (lf 1613957)) (node (lf 125906229436579) (lf 138547391594572) (lf 1044956066809102428) (lf 125906229436579)) (node (lf 118210990497987) (lf 8412670159695316156468) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108608413863) (lf 1022431477776384068) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1171471) (lf 3506533) (lf 846777895350632474) (lf 1171471)) (node (lf 11068532859376786243596) (lf 837756396002066460) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912858300559) (lf 9298194943326812946490) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135039063399366828) (lf 693631314737446924) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 954846693886673028) (lf 125353251864604) (lf 6789149506826970382372) (lf 954846693886673028)) (node (lf 797232803100295312) (lf 1144039658134208540) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134704470204565) (lf 1022435872064864268) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072821) (lf 5682272792713718054926) (lf 2072821) (lf 2072821))) (node (node (lf 51129505521677) (lf 1035923578652311557) (lf 7674728341350577111096) (lf 51129505521677)) (node (lf 846779546229620890) (lf 9298122870339612098590) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1567320846287667228) (lf 1022424878290599968) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 140754603131118) (lf 7969669061156398088212) (lf 140754603131118) (lf 140754603131118)))) (node (node (node (lf 204817) (lf 3350935) (lf 8117306065240637866006) (lf 204817)) (node (lf 88859811120682653817520134) (lf 1144027563976278094) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 117653516156982) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960348811304) (lf 1022438076188426328) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7600842271574581174406) (lf 3375473) (lf 1153040262198132762) (lf 7600842271574581174406)) (node (lf 130304812884109) (lf 837768490630152220) (lf 130304812884109) (lf 130304812884109)) (node (lf 12396576851988690042896) (lf 8412679181188222074958) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040911055) (lf 846767998806310924) (lf 16040911055) (lf 16040911055))) (node (node (lf 7895918115861830975622) (lf 86870478733342) (lf 1153042461892509732) (lf 7895918115861830975622)) (node (lf 837768498751226002) (lf 7822203200455068467230) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103367511432038939215151174) (lf 1022425976594284558) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089207) (lf 6125039686479826386958) (lf 2089207) (lf 2089207))) (node (node (lf 6375612447) (lf 1035926879268028468) (lf 990906279848018000) (lf 6375612447)) (node (lf 450591) (lf 963864884029079596) (lf 450591) (lf 450591)) (node (lf 17248788689) (lf 1044959919126413348) (lf 17248788689) (lf 17248788689)) (node (lf 3416479) (lf 7305631310497920057364) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 3195157) (lf 7674674278363839266836) (lf 155659)) (node (lf 1318945) (lf 138546787041285) (lf 1153035866970128452) (lf 1318945)) (node (lf 13356277955) (lf 837765192095285294) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 1022438073504071728) (lf 1859747) (lf 1859747))) (node (node (lf 1646761) (lf 3457359) (lf 8117450180428713984022) (lf 1646761)) (node (lf 7046832169) (lf 1135024762902249558) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 1135039055815114806) (lf 13893198019) (lf 13893198019)) (node (lf 1958125) (lf 5534689831825006821388) (lf 1958125) (lf 1958125))) (node (node (lf 11879587985) (lf 3506557) (lf 8117396142730743578656) (lf 11879587985)) (node (lf 131403519221927) (lf 1026922976333217820) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134467) (lf 9371972927815693402198) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464107210014928) (lf 103363489021964) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12416393365) (lf 94566925910060) (lf 1153022671488221232) (lf 12416393365)) (node (lf 6936804533563976614036) (lf 837756397210255390) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1549287205854838808) (lf 1022405086409916438) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17248755897) (lf 8117360104038119899150) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1335443) (lf 3178785) (lf 936830092662407188) (lf 1335443)) (node (lf 8338730055520019054755) (lf 116553870311429) (lf 140750776680518) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 1080959575597350958) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003056068993060733092) (lf 124808529936464) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1155085) (lf 3342681) (lf 6493974574551758274586) (lf 1155085)) (node (lf 12550774955) (lf 1144040757645852677) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939107644646129676) (lf 7896161328929044070458) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501029) (lf 846759202713157644) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161240211) (lf 8925921308) (lf 8117504229121800667168) (lf 14161240211)) (node (lf 62125695672361) (lf 963886874261880860) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726246480931749908) (lf 1022405085738827788) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023603) (lf 8560280119092047478796) (lf 2023603) (lf 2023603))) (node (node (lf 12550660251) (lf 1144008872278605868) (lf 8117540266714912718896) (lf 12550660251)) (node (lf 3825639449) (lf 7896134291938117009438) (lf 3825639449) (lf 3825639449)) (node (lf 14161633435) (lf 1022425977399590938) (lf 14161633435) (lf 14161633435)) (node (lf 1711436585663037532) (lf 1153035863346249742) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 319495) (lf 3440941) (lf 1153006177068728342) (lf 319495)) (node (lf 125906229502117) (lf 954876376337989637) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486173379) (lf 9372026952319524274228) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266394278) (lf 1044959921273897028) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81605370723237347941498886) (lf 3424615) (lf 972880883940524058) (lf 81605370723237347941498886)) (node (lf 103915460059301) (lf 1080950779503951900) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532684431) (lf 9372080998813587701818) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 6789122472035066576908) (lf 7584211023) (lf 7584211023))) (node (node (lf 1237015) (lf 131950321729564) (lf 8117360116132747804708) (lf 1237015)) (node (lf 1080961229026295952) (lf 1144052852273938460) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9002984002601856041108) (lf 140752723214348) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980549861) (lf 846759202847375374) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478164980977407000588) (lf 1135002771930857477) (lf 8117540271112959230008) (lf 10478164980977407000588)) (node (lf 139100906021037) (lf 9371972897029367824414) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980353237) (lf 1022438072430329888) (lf 16980353237) (lf 16980353237)) (node (lf 17249067261) (lf 5903651739295679725588) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 598041) (lf 3195205) (lf 8117315072439892623382) (lf 598041)) (node (lf 127005338443943) (lf 1026937269984591877) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973352521) (lf 963883575726948406) (lf 5973352521) (lf 5973352521)) (node (lf 16175145191) (lf 1044959922884509788) (lf 16175145191) (lf 16175145191))) (node (node (lf 2214731791) (lf 3482023) (lf 140747823890458) (lf 2214731791)) (node (lf 8707709976289488486540) (lf 1080962874132037660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448521) (lf 9371909873022863589454) (lf 14027448521) (lf 14027448521)) (node (lf 16040714415) (lf 7231916387398939181068) (lf 16040714415) (lf 16040714415))) (node (node (lf 1253401) (lf 927828393717252126) (lf 8560081975002093977638) (lf 1253401)) (node (lf 64324987297813) (lf 9371729702649489375262) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 124804099981326) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 7674566188674247294990) (lf 17114783959) (lf 17114783959))) (node (node (lf 2080595983) (lf 1144013270325116980) (lf 118759873036376) (lf 2080595983)) (node (lf 1040415) (lf 837764093791649836) (lf 1040415) (lf 1040415)) (node (lf 14564335777) (lf 103365233893414) (lf 14564335777) (lf 14564335777)) (node (lf 3211529) (lf 720657310548230164) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 882808890990297108) (lf 77978150488493595035746308)) (node (lf 10625473221738958618640) (lf 139646432886791) (lf 8560280149878373056580) (lf 10625473221738958618640)) (node (lf 14161600707) (lf 1035923578652377134) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 140749300523056) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1812045835) (lf 3260753) (lf 891795195900248086) (lf 1812045835)) (node (lf 12416524455) (lf 1035953267681312868) (lf 12416524455) (lf 12416524455)) (node (lf 1663115) (lf 954865381221695546) (lf 1663115) (lf 1663115)) (node (lf 1958115) (lf 6789068428839538032652) (lf 1958115) (lf 1958115))) (node (node (lf 1204243) (lf 3408255) (lf 936852087324147744) (lf 1204243)) (node (lf 792729753094504590) (lf 1144016568389681180) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1744981) (lf 9372081014206750490710) (lf 1744981) (lf 1744981)) (node (lf 9445818464106941382832) (lf 882782499087351820) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14564139161) (lf 927836090164428844) (lf 990895283926433840) (lf 14564139161)) (node (lf 9002857884217955877012) (lf 8412553054010376405022) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384969) (lf 103364160151574) (lf 14564384969) (lf 14564384969)) (node (lf 1153056760913395896) (lf 828740403070435342) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 1089541) (lf 3326241) (lf 1153040261795479572) (lf 1089541)) (node (lf 55528894341157) (lf 117656804573260) (lf 990906273539784784) (lf 55528894341157)) (node (lf 47834058006599) (lf 9371900848231422787630) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798918) (lf 124809335242844) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 80999653353768227677749252) (lf 3277151) (lf 720660609083113498) (lf 80999653353768227677749252)) (node (lf 12550758563) (lf 1135039056553410672) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 9371900854828492554298) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389500973) (lf 8117243009348296425484) (lf 8389500973) (lf 8389500973))) (node (node (lf 46732801187861) (lf 9060319260) (lf 972865486751203360) (lf 46732801187861)) (node (lf 91882494582086001678942224) (lf 1135023662652096540) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 117112149942421) (lf 1022413881831981068) (lf 117112149942421) (lf 117112149942421)) (node (lf 1108019663920054450) (lf 5534689832924518449166) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143888236565) (lf 95661135872007) (lf 140749300285488) (lf 18143888236565)) (node (lf 101716906541208) (lf 9298086841542593069086) (lf 101716906541208) (lf 101716906541208)) (node (lf 120960373571738) (lf 1044959918455324698) (lf 120960373571738) (lf 120960373571738)) (node (lf 1153060609204256988) (lf 1153042460416114702) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1368199) (lf 3309873) (lf 7305631311597431685142) (lf 1368199)) (node (lf 8412526040113556504708) (lf 1026933971449659397) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 954865381221548086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498697) (lf 124807858077766) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 113811198713999) (lf 3228009) (lf 140750106083354) (lf 113811198713999)) (node (lf 97318390243469) (lf 94561624227868) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416656526) (lf 1035945568885194828) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7449927727) (lf 7969714092754625363980) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517438318590189256710) (lf 139646432673797) (lf 103365099634724) (lf 84023517438318590189256710)) (node (lf 3959857203) (lf 7895981169550786134046) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 1022405085873045518) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443547829) (lf 675618015739559950) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022454287) (lf 1144009971319816199) (lf 990899682778251332) (lf 18144022454287)) (node (lf 138551150198956) (lf 9372026940224896368670) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364353055) (lf 1022408385884373028) (lf 69825364353055) (lf 69825364353055)) (node (lf 17249050865) (lf 8117261028144852451348) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1253511) (lf 3342661) (lf 8117360108436166410262) (lf 1253511)) (node (lf 1035920284480454790) (lf 1080980466318344197) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399367) (lf 1080980466318344246) (lf 14027399367) (lf 14027399367)) (node (lf 15638241481) (lf 140753059471464) (lf 15638241481) (lf 15638241481))) (node (node (lf 3288473613) (lf 3424627) (lf 846768000148488224) (lf 3288473613)) (node (lf 26941189349415) (lf 5100716060) (lf 26941189349415) (lf 26941189349415)) (node (lf 16174948553) (lf 9372026966613175435342) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510992464) (lf 1153018271025725452) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972893719) (lf 1026907583170199557) (lf 828753597209968678) (lf 5972893719)) (node (lf 103916265447603) (lf 8855247890182446678046) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108004270019068102) (lf 1022405086275698708) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17249001657) (lf 8560009904213916385294) (lf 17249001657) (lf 17249001657))) (node (node (lf 52228882882575) (lf 113254932594693) (lf 140752253845596) (lf 52228882882575)) (node (lf 8523309103) (lf 9371783753541599313964) (lf 8523309103) (lf 8523309103)) (node (lf 120960776274080) (lf 936839988602601510) (lf 120960776274080) (lf 120960776274080)) (node (lf 3326217) (lf 6789140490831622602772) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 846773496901402644) (lf 155653)) (node (lf 88521357582479) (lf 125351036895237) (lf 891820484667686980) (lf 88521357582479)) (node (lf 466993) (lf 9371972904725949218860) (lf 466993) (lf 466993)) (node (lf 827491) (lf 103365904982064) (lf 827491) (lf 827491))) (node (node (lf 1384581) (lf 3293511) (lf 828744801116946454) (lf 1384581)) (node (lf 3288670247) (lf 1144030862511161428) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 1135024762163740726) (lf 15638012101) (lf 15638012101)) (node (lf 893003) (lf 846754804666581004) (lf 893003) (lf 893003))) (node (node (lf 9731956877) (lf 3187075) (lf 7969786161343779700768) (lf 9731956877)) (node (lf 3288719375) (lf 131948911968284) (lf 3288719375) (lf 3288719375)) (node (lf 5704933443) (lf 9371909876321398472788) (lf 5704933443) (lf 5704933443)) (node (lf 132507191877809) (lf 828739303558807564) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972959257) (lf 1134993975837704197) (lf 891803991993270310) (lf 5972959257)) (node (lf 99517816152213) (lf 927828389891850270) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108003719927611542) (lf 1022425976996937748) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248985305) (lf 7674593210272011567118) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1138823) (lf 3293463) (lf 1044938477575929876) (lf 1138823)) (node (lf 2617548835) (lf 1080966172666970119) (lf 936857580453101638) (lf 2617548835)) (node (lf 46734412161093) (lf 7600896323561772761134) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132901) (lf 1044959920468590648) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13624254603) (lf 3424599) (lf 972859989193064470) (lf 13624254603)) (node (lf 12416589993) (lf 1144039658604183652) (lf 12416589993) (lf 12416589993)) (node (lf 51132727140365) (lf 1144016568389828666) (lf 51132727140365) (lf 51132727140365)) (node (lf 1663147) (lf 7969660049559096819724) (lf 1663147) (lf 1663147))) (node (node (lf 10403094675) (lf 131950321729543) (lf 140750106132512) (lf 10403094675)) (node (lf 1071952929991475342) (lf 138546787221532) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972254741) (lf 9372081023002843512934) (lf 48933972254741) (lf 48933972254741)) (node (lf 111830139851395718072385586) (lf 8117504218126684389388) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404224882845128286226) (lf 1035922479140667397) (lf 882802290296651824) (lf 10404224882845128286226)) (node (lf 3691405351) (lf 927828389892030494) (lf 3691405351) (lf 3691405351)) (node (lf 14564368585) (lf 1022438071759241238) (lf 14564368585) (lf 14564368585)) (node (lf 1040507) (lf 7674728318260832927758) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1155205) (lf 3326245) (lf 1153049057888632852) (lf 1155205)) (node (lf 95119098552483) (lf 131948912148485) (lf 8560280160873489334360) (lf 95119098552483)) (node (lf 98531217821732469624815622) (lf 9371783757939645825076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777063) (lf 17181728956) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 79174300680324) (lf 3391845) (lf 8117360110635189665818) (lf 79174300680324)) (node (lf 11068532859376786292772) (lf 1144052852743716988) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100949364581849158054887438) (lf 8855464078357723643962) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980484325) (lf 846761401736445964) (lf 16980484325) (lf 16980484325))) (node (node (lf 117110136283283) (lf 117653515763717) (lf 1044923081460269088) (lf 117110136283283)) (node (lf 132503030849681) (lf 1144031961552699420) (lf 132503030849681) (lf 132503030849681)) (node (lf 134705007206597) (lf 1022424876948422668) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852564565) (lf 8117234003248553295886) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129237069837) (lf 954858784151683077) (lf 990895284463304760) (lf 51129237069837)) (node (lf 103366643826858) (lf 9371900839435329765406) (lf 103366643826858) (lf 103366643826858)) (node (lf 68725718556701) (lf 1022418281220735008) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523800671) (lf 6789077440436839301140) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 204805) (lf 3178809) (lf 8560009908611962896406) (lf 204805)) (node (lf 56628540203047) (lf 1135020364721520718) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 1135009369000722486) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227497) (lf 124808529166416) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 6420178585566483398790) (lf 3391851) (lf 1153035864151556122) (lf 6420178585566483398790)) (node (lf 103915460010125) (lf 1080959575597105180) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434573) (lf 1144052852273938508) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194319) (lf 7305649320498383061004) (lf 16175194319) (lf 16175194319))) (node (node (lf 118208171548823) (lf 783713205641134110) (lf 8117459195324550135844) (lf 118208171548823)) (node (lf 12148170899) (lf 6862972508620426952734) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470487) (lf 103363623280654) (lf 52232641470487) (lf 52232641470487)) (node (lf 7986798679) (lf 8117261024846317568014) (lf 7986798679) (lf 7986798679))) (node (node (lf 52229017165847) (lf 1026919680013271092) (lf 108864268386374) (lf 52229017165847)) (node (lf 483359) (lf 810742496027377708) (lf 483359) (lf 483359)) (node (lf 14832836817) (lf 936838889090973732) (lf 14832836817) (lf 14832836817)) (node (lf 3195139) (lf 6789122476433113088020) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155655) (lf 3260687) (lf 1153018271562596372) (lf 155655)) (node (lf 87971601793166) (lf 131950321729590) (lf 8117504248913009967172) (lf 87971601793166)) (node (lf 175925618933792) (lf 810743594062610478) (lf 175925618933792) (lf 175925618933792)) (node (lf 1876195) (lf 1022431476434206768) (lf 1876195) (lf 1876195))) (node (node (lf 1646737) (lf 3457357) (lf 103364160110614) (lf 1646737)) (node (lf 3825541157) (lf 1035945568885194757) (lf 3825541157) (lf 3825541157)) (node (lf 8560262142083443769540) (lf 1144039658134208566) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1007659) (lf 7969633027961332547596) (lf 1007659) (lf 1007659))) (node (node (lf 10805715085) (lf 3416479) (lf 846777895753285664) (lf 10805715085)) (node (lf 97318524510375) (lf 927843783054671900) (lf 97318524510375) (lf 97318524510375)) (node (lf 14295916739) (lf 9372081013107238862932) (lf 14295916739) (lf 14295916739)) (node (lf 141303419314353) (lf 936852085981970444) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12416393367) (lf 783720902088310828) (lf 7674674293757002055728) (lf 12416393367)) (node (lf 134702591025317) (lf 1080950779504148510) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691760790363645214744) (lf 1044959918052671508) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16443449529) (lf 846773496498749454) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1204363) (lf 3244315) (lf 8117459186528457113620) (lf 1204363)) (node (lf 11476983971) (lf 1144016568860000314) (lf 972886377472131142) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 9297996778346138517550) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041039229124) (lf 108864268427334) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11476885643) (lf 3227993) (lf 1044917583902130198) (lf 11476885643)) (node (lf 3959791659) (lf 1080990361923141639) (lf 3959791659) (lf 3959791659)) (node (lf 100344237589254090412032012) (lf 8855364999165921312826) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389533805) (lf 1153002877862707212) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013723795) (lf 95666437472284) (lf 891800693458386976) (lf 12013723795)) (node (lf 3288719401) (lf 1026933971449659420) (lf 3288719401) (lf 3288719401)) (node (lf 102762089264516544363790356) (lf 1022398488668962828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007219) (lf 972854491634925580) (lf 2007219) (lf 2007219))) (node (node (lf 10671579283) (lf 1135001673023848492) (lf 936845485825196080) (lf 10671579283)) (node (lf 31339772813353) (lf 1134993975838081054) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832787659) (lf 103364428587034) (lf 14832787659) (lf 14832787659)) (node (lf 1711436586065756252) (lf 891790797853736974) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1105927) (lf 3309863) (lf 8117261029244364079126) (lf 1105927)) (node (lf 99517413531813) (lf 138547525812300) (lf 140752253075548) (lf 99517413531813)) (node (lf 127007486189767) (lf 9371900851529957670964) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 1022435875822960708) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 43433863667727) (lf 3539301) (lf 828747000140202010) (lf 43433863667727)) (node (lf 97318390292645) (lf 927828389891653660) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967751) (lf 9371981919621785370682) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 8559982881516640485388) (lf 1957999) (lf 1957999))) (node (node (lf 7822230218758660702340) (lf 126450682527749) (lf 7231916400593078714404) (lf 7822230218758660702340)) (node (lf 1080961229026328744) (lf 1144040757645852700) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9003002018649834406084) (lf 1022438071088152588) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007269) (lf 5903633721598635327502) (lf 2007269) (lf 2007269))) (node (node (lf 51129237020685) (lf 1035923580733145134) (lf 7969876246530466807864) (lf 51129237020685)) (node (lf 102816283967642) (lf 9371909846634584522782) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810645) (lf 1022425977802244128) (lf 1810645) (lf 1810645)) (node (lf 17181958390) (lf 8117243013746342936596) (lf 17181958390) (lf 17181958390)))) (node (node (node (lf 335889) (lf 3473729) (lf 738672808569372694) (lf 335889)) (node (lf 88859811120685952419553286) (lf 1144027564110495822) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416069) (lf 131948912148534) (lf 5436416069) (lf 5436416069)) (node (lf 13282160193960214593576) (lf 124809066037336) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7600842271574514024582) (lf 3408241) (lf 990876586725834778) (lf 7600842271574514024582)) (node (lf 6936768500368374268044) (lf 98961147199516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901283135817486237712) (lf 8486466157483194499150) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911023) (lf 7674593209172499939340) (lf 16040911023) (lf 16040911023))) (node (node (lf 963853893275631750) (lf 86866519113735) (lf 846773498109362214) (lf 963853893275631750)) (node (lf 1482805) (lf 7895990176750040891422) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 936826794463068174) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023655) (lf 6493974567954688507918) (lf 2023655) (lf 2023655))) (node (node (lf 17044242358287) (lf 1080962874132037637) (lf 114361826525264) (lf 17044242358287)) (node (lf 1040439) (lf 1026915279751790636) (lf 1040439) (lf 1040439)) (node (lf 14832771233) (lf 140752723410980) (lf 14832771233) (lf 14832771233)) (node (lf 3449251) (lf 7674566191972782178324) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548875) (lf 3227925) (lf 7969822183543728963604) (lf 548875)) (node (lf 2214846493) (lf 138547391594550) (lf 972885277960503364) (lf 2214846493)) (node (lf 13624713411) (lf 95662612332590) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1044959919931719728) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793767374980) (lf 3178833) (lf 882787996645490710) (lf 7379454317793767374980)) (node (lf 7046897705) (lf 1144031962157006934) (lf 7046897705) (lf 7046897705)) (node (lf 1695947) (lf 1144046255204073526) (lf 1695947) (lf 1695947)) (node (lf 1941731) (lf 5682263784414951669772) (lf 1941731) (lf 1941731))) (node (node (lf 14027071633) (lf 3539325) (lf 828750298675085344) (lf 14027071633)) (node (lf 131403519221903) (lf 1035930175722176540) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 9371981935014948159574) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107210014896) (lf 1044938477039058956) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14563877013) (lf 94563100622853) (lf 891816092124102704) (lf 14563877013)) (node (lf 9002857885867424759972) (lf 7600896314765679738910) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549287205720621080) (lf 1022408384944848918) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 15638143161) (lf 792711606051405838) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1597587) (lf 3211553) (lf 1153035863748902932) (lf 1597587)) (node (lf 1351717) (lf 116557158711372) (lf 8117540284307098763344) (lf 1351717)) (node (lf 1026937276495052932) (lf 1135002771931103278) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003074083391570215076) (lf 118759873077336) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 42333143932939) (lf 3342685) (lf 846764701210902554) (lf 42333143932939)) (node (lf 11745452195) (lf 1144040758250029158) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114897932) (lf 8412670162993851039802) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693645) (lf 7231799293808627335180) (lf 7315693645) (lf 7315693645))) (node (node (lf 7748434236364146507923) (lf 9060139036) (lf 936836689732173856) (lf 7748434236364146507923)) (node (lf 7583703085) (lf 1026937269984591900) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400518164) (lf 1022407284762116108) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1859795) (lf 1153042460281896972) (lf 1859795) (lf 1859795))) (node (node (lf 12550627475) (lf 1144008872412823596) (lf 1153040263674527792) (lf 12550627475)) (node (lf 11511025036863824265240) (lf 8412643126002923978782) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14765670602) (lf 1022431474957811738) (lf 14765670602) (lf 14765670602)) (node (lf 141304224653533) (lf 972855591146553358) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 581639) (lf 3457325) (lf 6493974572352735019030) (lf 581639)) (node (lf 6641602578041397330052) (lf 954876379626373198) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044291) (lf 9372080995515052818484) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 140752723673156) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044590043142) (lf 3457383) (lf 990895282450038810) (lf 81605370723245044590043142)) (node (lf 95119232770189) (lf 1134993975837704220) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416656582) (lf 1144027563506122828) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7584210991) (lf 846764700271378444) (lf 7584210991) (lf 7584210991))) (node (node (lf 47830836371475) (lf 131948911755271) (lf 1153018272636338212) (lf 47830836371475)) (node (lf 1080961228892078224) (lf 6641602572536254922782) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9003002017000365523092) (lf 1022398488803180558) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549845) (lf 7305586271203111387150) (lf 16980549845) (lf 16980549845))) (node (node (lf 10478164982626875768844) (lf 1135002772535476270) (lf 990893079400251448) (lf 10478164982626875768844)) (node (lf 139100905971885) (lf 9298194927933650157598) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364418639) (lf 124805307940896) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249067249) (lf 6493947549655459119124) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 598057) (lf 3227973) (lf 747680007824130070) (lf 598057)) (node (lf 127005338427555) (lf 1026937269984591879) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047094345) (lf 1080977167783411766) (lf 7047094345) (lf 7047094345)) (node (lf 15638257865) (lf 140752723869788) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288473615) (lf 3506545) (lf 1153049058291286042) (lf 3288473615)) (node (lf 8707709974640019669132) (lf 1135006070465789980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174948559) (lf 8486529207877977800782) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762097385646) (lf 7674638245168773726220) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1677910037) (lf 954849988058529797) (lf 1153018272770555942) (lf 1677910037)) (node (lf 11363716797751741530148) (lf 810734797969588254) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 135804250415255) (lf 1044959917650018318) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 7969714093854136991758) (lf 16577781975) (lf 16577781975))) (node (node (lf 52228882915343) (lf 102263507337270) (lf 1044953873423073368) (lf 52228882915343)) (node (lf 3959873583) (lf 7822257251347178405932) (lf 3959873583) (lf 3959873583)) (node (lf 17248755873) (lf 124807187578918) (lf 17248755873) (lf 17248755873)) (node (lf 3227913) (lf 8560009907512451268628) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 936852086518841364) (lf 1138821)) (node (lf 10805829785) (lf 139647037456438) (lf 1153042464039993412) (lf 10805829785)) (node (lf 14161633475) (lf 1080959575597170734) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 103366441852984) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1812062219) (lf 3342673) (lf 8117504223624242528278) (lf 1812062219)) (node (lf 15637749927) (lf 1080989262411497477) (lf 15637749927) (lf 15637749927)) (node (lf 44535388921869) (lf 963872580610654266) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958091) (lf 846758103201513484) (lf 1958091) (lf 1958091))) (node (node (lf 1543675923) (lf 3441023) (lf 972880884343177248) (lf 1543675923)) (node (lf 1071953480082866342) (lf 113254932774940) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 48933972369429) (lf 9371981942711529554020) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445818463007429755056) (lf 1153029266142167052) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7969822190145161576596) (lf 954857684640038917) (lf 103365904941104) (lf 7969822190145161576596)) (node (lf 9002857885867424645268) (lf 8486340030305348829214) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777879) (lf 1022424877619511318) (lf 1777879) (lf 1777879)) (node (lf 1108019664322756792) (lf 1153022669206519822) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 106501) (lf 3178789) (lf 990873288190951444) (lf 106501)) (node (lf 88253503491431971867082756) (lf 125351037075461) (lf 1153042464845299792) (lf 88253503491431971867082756)) (node (lf 47834057990211) (lf 9371972905825460846638) (lf 47834057990211) (lf 47834057990211)) (node (lf 108203214782563847118798886) (lf 12617277534) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000833945388945089052676) (lf 3318163) (lf 8560009910810986151962) (lf 81000833945388945089052676)) (node (lf 12550758539) (lf 1144046255673950320) (lf 12550758539) (lf 12550758539)) (node (lf 52232238784527) (lf 8412679170193105797178) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315497005) (lf 675616916227932172) (lf 7315497005) (lf 7315497005))) (node (node (lf 83417800140907063963435012) (lf 113254932381701) (lf 1153040262600785952) (lf 83417800140907063963435012)) (node (lf 97318524526761) (lf 1144030862041055260) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510599237829) (lf 792710508485935116) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007157) (lf 5903624714399380570126) (lf 2007157) (lf 2007157))) (node (node (lf 18143888236557) (lf 837765197128482862) (lf 1153049059767681072) (lf 18143888236557)) (node (lf 1531963) (lf 9371873817837565493278) (lf 1531963) (lf 1531963)) (node (lf 14094516378) (lf 140752723329050) (lf 14094516378) (lf 14094516378)) (node (lf 1153060609204256956) (lf 1044913185855619086) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1630343) (lf 3375413) (lf 7674566193072293806102) (lf 1630343)) (node (lf 8412526040113757855876) (lf 1035941170838618117) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466154191170060422) (lf 963872580610506806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498665) (lf 1044959921408114758) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 96217938911371) (lf 3260777) (lf 8117459189826991996954) (lf 96217938911371)) (node (lf 130304007577765) (lf 94563100622876) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416623758) (lf 1080981565829988428) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523735119) (lf 8117288045344570212364) (lf 8523735119) (lf 8523735119))) (node (node (lf 84023517546404981246148614) (lf 139646903238684) (lf 140750106165284) (lf 84023517546404981246148614)) (node (lf 3959873587) (lf 8855211861385427648542) (lf 3959873587) (lf 3959873587)) (node (lf 65427317923927) (lf 1022407284896333838) (lf 65427317923927) (lf 65427317923927)) (node (lf 16443416757) (lf 8559964868217642598414) (lf 16443416757) (lf 16443416757))) (node (node (lf 2214846491) (lf 1144009971924451374) (lf 107764756758596) (lf 2214846491)) (node (lf 1135011022429913260) (lf 9372080983420424912926) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1576312102153994270) (lf 1022418281489170468) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 2105597) (lf 693635712783958036) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1384583) (lf 3162439) (lf 792716004097916950) (lf 1384583)) (node (lf 1035923583082487942) (lf 1080980467727859796) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270279) (lf 1135023662652096566) (lf 14564270279) (lf 14564270279)) (node (lf 15638241449) (lf 5460875833932270125068) (lf 15638241449) (lf 15638241449))) (node (node (lf 5435957261) (lf 3473779) (lf 747685505382268960) (lf 5435957261)) (node (lf 26941189349391) (lf 113254932594716) (lf 26941189349391) (lf 26941189349391)) (node (lf 16174948497) (lf 9372081009808703979598) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510992432) (lf 846777894411108364) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214797333) (lf 1035914784774340638) (lf 1153022670817132582) (lf 2214797333)) (node (lf 101716973740197) (lf 9297969747952281223198) (lf 101716973740197) (lf 101716973740197)) (node (lf 972895731106496662) (lf 1022408384810631188) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577798361) (lf 1153009475066789902) (lf 16577798361) (lf 16577798361))) (node (node (lf 6375596055) (lf 113258623778870) (lf 127555966140510) (lf 6375596055)) (node (lf 3691372575) (lf 954857684640301100) (lf 3691372575) (lf 3691372575)) (node (lf 140752254075040) (lf 1022435873809694758) (lf 140752254075040) (lf 140752254075040)) (node (lf 3178765) (lf 846766899831537684) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 7674638249566820237332) (lf 286725)) (node (lf 87421577519247) (lf 125353251864630) (lf 8560181070686570725444) (lf 87421577519247)) (node (lf 466977) (lf 9371981911925203976236) (lf 466977) (lf 466977)) (node (lf 843875) (lf 124807187660848) (lf 843875) (lf 843875))) (node (node (lf 1646725) (lf 3342663) (lf 1153022669743390742) (lf 1646725)) (node (lf 3825541159) (lf 1144030862041055239) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 1144031961552699446) (lf 14564335817) (lf 14564335817)) (node (lf 892971) (lf 7231763265011608305676) (lf 892971) (lf 892971))) (node (node (lf 10805715087) (lf 3219847) (lf 8117360113933724549152) (lf 10805715087)) (node (lf 25841409253391) (lf 138546787041308) (lf 25841409253391) (lf 25841409253391)) (node (lf 5704933395) (lf 9371972926716181774420) (lf 5704933395) (lf 5704933395)) (node (lf 132507057856721) (lf 1153022669072302092) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5973155865) (lf 1134993976576671774) (lf 936839988267057190) (lf 5973155865)) (node (lf 103916265447589) (lf 954849988058726430) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 1022431474555158548) (lf 1777753) (lf 1777753)) (node (lf 17248985273) (lf 8117315068041846112270) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1204359) (lf 3326231) (lf 140750106034196) (lf 1204359)) (node (lf 11208532131) (lf 1135009369000722437) (lf 8560226107782356140102) (lf 11208532131)) (node (lf 55531042086981) (lf 7896044228741662457902) (lf 55531042086981) (lf 55531042086981)) (node (lf 134705812644005) (lf 140752723574840) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10403045515) (lf 3473751) (lf 990874387702579222) (lf 10403045515)) (node (lf 15637815465) (lf 1144039658738401380) (lf 15637815465) (lf 15637815465)) (node (lf 59928820162573) (lf 7822347331036307374138) (lf 59928820162573) (lf 59928820162573)) (node (lf 1071986468854513834) (lf 8117234002149041668108) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 12013707411) (lf 139646903238663) (lf 8117450185926272122912) (lf 12013707411)) (node (lf 1450033) (lf 139646433067036) (lf 1450033) (lf 1450033)) (node (lf 64327403610133) (lf 9372081028500401651824) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023669) (lf 936825694615896076) (lf 2023669) (lf 2023669))) (node (node (lf 10404224882845128286218) (lf 1080958476085460997) (lf 1153029268558086192) (lf 10404224882845128286218)) (node (lf 3691307031) (lf 954849988058906654) (lf 3691307031) (lf 3691307031)) (node (lf 1777877) (lf 124804636852246) (lf 1777877) (lf 1777877)) (node (lf 1007675) (lf 882783598598979598) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1220741) (lf 3162407) (lf 5903651740395191353366) (lf 1220741)) (node (lf 99517413499043) (lf 131950321729612) (lf 1153042465382170712) (lf 99517413499043)) (node (lf 98531217821735768226848774) (lf 1080962874132234292) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288199) (lf 17181409403) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 94567463469188) (lf 3424613) (lf 792718203121172506) (lf 94567463469188)) (node (lf 11068532859376786292748) (lf 1144052852877934716) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100949364644899552838074382) (lf 9371972912422530613306) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676909) (lf 7674539165976971395084) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136316053) (lf 117656804573212) (lf 140748226543648) (lf 117110136316053)) (node (lf 132503030833321) (lf 1080989262411497500) (lf 132503030833321) (lf 132503030833321)) (node (lf 121510330671253) (lf 1022425976460066828) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852564533) (lf 666610816484802574) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143888187405) (lf 963865986829303854) (lf 103366441812024) (lf 18143888187405)) (node (lf 103366643826842) (lf 8412679154799943008286) (lf 103366643826842) (lf 103366643826842)) (node (lf 68725718491165) (lf 103364831240224) (lf 68725718491165) (lf 68725718491165)) (node (lf 14093884496544902529118) (lf 846759203250028564) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 335877) (lf 3277113) (lf 1153009475603660822) (lf 335877)) (node (lf 88858040197222780681601030) (lf 1135020364855738446) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416071) (lf 1144016568389681206) (lf 5436416071) (lf 5436416071)) (node (lf 108807456308923179341512744) (lf 1044959922079203408) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7600770206283894702214) (lf 3457387) (lf 8117540254620284813338) (lf 7600770206283894702214)) (node (lf 130304812884133) (lf 1144009971319816220) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523155985) (lf 7896161339924160348238) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194287) (lf 7674584201973245181964) (lf 16175194287) (lf 16175194287))) (node (node (lf 118208171532435) (lf 86870344515614) (lf 1153030367264423972) (lf 118208171532435)) (node (lf 12550824099) (lf 783713201681711134) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 124807187382286) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 693632414249074702) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846479) (lf 1026919677798285319) (lf 140750777450566) (lf 2214846479)) (node (lf 1040443) (lf 94563100704812) (lf 1040443) (lf 1040443)) (node (lf 17248788697) (lf 936838890701586468) (lf 17248788697) (lf 17248788697)) (node (lf 3260675) (lf 846764700808249364) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286727) (lf 3326223) (lf 846777894947979284) (lf 286727)) (node (lf 87971601760398) (lf 131948911968263) (lf 936856480941473860) (lf 87971601760398)) (node (lf 1597507) (lf 810743595539005486) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 936845487771353136) (lf 1892579) (lf 1892579))) (node (node (lf 1384601) (lf 3490125) (lf 140750106050582) (lf 1384601)) (node (lf 7046766629) (lf 1080981565829988357) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 1080990361923141686) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 8117206980551277395980) (lf 614443) (lf 614443))) (node (node (lf 11879456909) (lf 3441021) (lf 7674674284960909033504) (lf 11879456909)) (node (lf 97318524510351) (lf 954865381221548060) (lf 97318524510351) (lf 97318524510351)) (node (lf 14295916691) (lf 8486529212276024311894) (lf 14295916691) (lf 14295916691)) (node (lf 132506789224625) (lf 972880883000999948) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14563877015) (lf 810742499852582956) (lf 7969822198936891752496) (lf 14563877015)) (node (lf 134702591025301) (lf 1134993975837900830) (lf 134702591025301) (lf 134702591025301)) (node (lf 1549287205854937112) (lf 140752723279892) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 17248887001) (lf 7231916388498450808846) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1335435) (lf 3277083) (lf 891794096388620308) (lf 1335435)) (node (lf 12013854883) (lf 1144016568389681159) (lf 990900775981645894) (lf 12013854883)) (node (lf 954873085387358340) (lf 9371783754641110941742) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9003074085041039229092) (lf 124807858847814) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13624369291) (lf 3277145) (lf 140747555454998) (lf 13624369291)) (node (lf 11745468587) (lf 1135033558256893957) (lf 11745468587) (lf 11745468587)) (node (lf 100344827885064449117683724) (lf 9298086856935755857978) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194637) (lf 5903633720499123699724) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161207443) (lf 95666571690012) (lf 8560181050895361425440) (lf 14161207443)) (node (lf 3288719377) (lf 1080977167783411740) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726248130400632852) (lf 1022399588180606988) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023651) (lf 1153040261258608652) (lf 2023651) (lf 2023651))) (node (node (lf 102815008776331) (lf 1135001673158066220) (lf 8560226095687728234544) (lf 102815008776331)) (node (lf 31339772813337) (lf 1144001175227039774) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832787611) (lf 124807187480602) (lf 14832787611) (lf 14832787611)) (node (lf 1711436586065690716) (lf 1153030365788028942) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 122887) (lf 3326247) (lf 693636812295585814) (lf 122887)) (node (lf 125905692598437) (lf 139646903238732) (lf 1153049062720471132) (lf 125905692598437)) (node (lf 127008023060679) (lf 8855401024664405458996) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805189808295) (lf 1022438074846249028) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81604190059559036492267526) (lf 3359079) (lf 1153022670011826202) (lf 81604190059559036492267526)) (node (lf 103915728511147) (lf 954849988058529820) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858267791) (lf 9298239979323086733370) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211047) (lf 1153006176397639692) (lf 7584211047) (lf 7584211047))) (node (node (lf 954862087049461892) (lf 126452897726492) (lf 7674638258362913259556) (lf 954862087049461892)) (node (lf 8855234388183685070992) (lf 1135039055815114780) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8117540287063797563540) (lf 124803965763596) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007253) (lf 6493929531958414721038) (lf 2007253) (lf 2007253))) (node (node (lf 10478164982626875818004) (lf 1080959577006932014) (lf 8117450199120411656248) (lf 10478164982626875818004)) (node (lf 103916399665325) (lf 8855464062964560855070) (lf 103916399665325) (lf 103916399665325)) (node (lf 2072797) (lf 1022431475360464928) (lf 2072797) (lf 2072797)) (node (lf 17181958382) (lf 675621314274443284) (lf 17181958382) (lf 17181958382)))) (node (node (node (lf 598033) (lf 3547567) (lf 846767999477399574) (lf 598033)) (node (lf 96218610196643) (lf 963886877416013908) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973286981) (lf 138546787221558) (lf 5973286981) (lf 5973286981)) (node (lf 15638257893) (lf 1044959922616074328) (lf 15638257893) (lf 15638257893))) (node (node (lf 1187857) (lf 3441009) (lf 1153042461221421082) (lf 1187857)) (node (lf 8707709976289488486564) (lf 954862082686615580) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716465226540187664) (lf 8855401038958056620110) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17114718415) (lf 747674510265991180) (lf 17114718415) (lf 17114718415))) (node (node (lf 963857191877664902) (lf 86870478913566) (lf 8117360117232259432486) (lf 963857191877664902)) (node (lf 29140480991253) (lf 8855220868584682405918) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 1022431474152505358) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023639) (lf 6789122473134578204686) (lf 2023639) (lf 2023639))) (node (node (lf 2080595991) (lf 1080962875541815348) (lf 140751448539216) (lf 2080595991)) (node (lf 385055) (lf 1080958476085542956) (lf 385055) (lf 385055)) (node (lf 17248788641) (lf 1022413883576811558) (lf 17248788641) (lf 17248788641)) (node (lf 3383707) (lf 7969714097152671875092) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 3277077) (lf 8117396136133673811988) (lf 286739)) (node (lf 2214830105) (lf 139646432886789) (lf 8560262135479863541828) (lf 2214830105)) (node (lf 14161584323) (lf 927837185984872494) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 140749300326448) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1138699) (lf 3211601) (lf 1153029266813255702) (lf 1138699)) (node (lf 11342766245) (lf 1035953265466703877) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 1144052852273938486) (lf 13893197963) (lf 13893197963)) (node (lf 1941707) (lf 5903624713299868942348) (lf 1941707) (lf 1941707))) (node (node (lf 14027202705) (lf 3359103) (lf 1153022670414479392) (lf 14027202705)) (node (lf 96218744414351) (lf 1080966172666970140) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728707) (lf 9298239994716249522262) (lf 1728707) (lf 1728707)) (node (lf 8892402629997261095088) (lf 140750105968652) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416458905) (lf 94563100622855) (lf 936852088397889584) (lf 12416458905)) (node (lf 9002857885867424759956) (lf 7822257243650597011486) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384981) (lf 1022413882503069718) (lf 14564384981) (lf 14564384981)) (node (lf 1153056760913527000) (lf 1153018271159943182) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 1597603) (lf 3244321) (lf 8117540251321749930004) (lf 1597603)) (node (lf 55528894275619) (lf 116557292929100) (lf 972891875030270032) (lf 55528894275619)) (node (lf 1026937276696404100) (lf 7896134300734210031662) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1892455) (lf 124809066807384) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 3162463) (lf 7674566195271317061658) (lf 42333143965709)) (node (lf 12550791339) (lf 1135039055815114757) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 8486457139288823463994) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 7674521151578461880332) (lf 7315693613) (lf 7315693613))) (node (node (lf 1220629) (lf 102258473926661) (lf 1153035864554209312) (lf 1220629)) (node (lf 7583703081) (lf 1035944469373550620) (lf 7583703081) (lf 7583703081)) (node (lf 119311307530437) (lf 1022408384273760268) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859763) (lf 140746884366348) (lf 1859763) (lf 1859763))) (node (node (lf 12550627467) (lf 810743599364210734) (lf 990888681353740336) (lf 12550627467)) (node (lf 12416622761) (lf 8486430102297896402974) (lf 12416622761) (lf 12416622761)) (node (lf 14765670554) (lf 1022435873004388378) (lf 14765670554) (lf 14765670554)) (node (lf 141304224522429) (lf 1153040261392826382) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1171591) (lf 3506477) (lf 6789122477532624715798) (lf 1171591)) (node (lf 8412490009117514285188) (lf 963883575726948357) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023109831) (lf 102259682132022) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 1022431477910601798) (lf 1908841) (lf 1908841))) (node (node (lf 96217938927759) (lf 3178857) (lf 103364428546074) (lf 96217938927759)) (node (lf 103915460059277) (lf 1144001175226662940) (lf 103915460059277) (lf 103915460059277)) (node (lf 936862535504150670) (lf 963886874261880908) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523735143) (lf 7305631306099873546252) (lf 8523735143) (lf 8523735143))) (node (node (lf 47832447049751) (lf 131950455947292) (lf 7231952429390097743908) (lf 47832447049751)) (node (lf 1466419) (lf 774706000950558750) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 1022399588314824718) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980549813) (lf 7969669057857863204878) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302559) (lf 1135002772669693998) (lf 140749837156408) (lf 1302559)) (node (lf 103916332548268) (lf 9371981904228622581790) (lf 103916332548268) (lf 103916332548268)) (node (lf 52232641437727) (lf 1044959918857977888) (lf 52232641437727) (lf 52232641437727)) (node (lf 2105599) (lf 846761402273316884) (lf 2105599) (lf 2105599)))) (node (node (node (lf 79791760605869320014184452) (lf 3260741) (lf 1153012774138593302) (lf 79791760605869320014184452)) (node (lf 783718705347707014) (lf 1035944469373550597) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047159881) (lf 1144027563506122806) (lf 7047159881) (lf 7047159881)) (node (lf 15638257833) (lf 127558583386206) (lf 15638257833) (lf 15638257833))) (node (node (lf 5435957263) (lf 3359091) (lf 846766900636844064) (lf 5435957263)) (node (lf 8707709976289488437388) (lf 1144013269854748700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448465) (lf 9371972923417646891086) (lf 14027448465) (lf 14027448465)) (node (lf 1974385) (lf 8117360102938608271372) (lf 1974385) (lf 1974385))) (node (node (lf 2214797335) (lf 954849991481524254) (lf 846777896155938854) (lf 2214797335)) (node (lf 11363716797751741530132) (lf 7822230222052832739358) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 118211661586583) (lf 140752723230734) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249001705) (lf 8117288046444081840142) (lf 17249001705) (lf 17249001705))) (node (node (lf 6375596059) (lf 102258474139655) (lf 140751985410136) (lf 6375596059)) (node (lf 3959873567) (lf 8486340038001930223660) (lf 3959873567) (lf 3959873567)) (node (lf 17248690337) (lf 1022424878693253158) (lf 17248690337) (lf 17248690337)) (node (lf 3260681) (lf 1153009475469443092) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 972880883537870868) (lf 1204357)) (node (lf 10805829777) (lf 927843783054671877) (lf 140750642462788) (lf 10805829777)) (node (lf 8338874188302428700867) (lf 1135002771930923054) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598382910851810972958756) (lf 124807187726392) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 9597722763) (lf 3375445) (lf 936831192174034966) (lf 9597722763)) (node (lf 11879653541) (lf 1080989263820882020) (lf 11879653541) (lf 11879653541)) (node (lf 42336231399437) (lf 1035930175722324026) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958059) (lf 7231790286609372577804) (lf 1958059) (lf 1958059))) (node (node (lf 1812111379) (lf 3473791) (lf 990895282852692000) (lf 1812111379)) (node (lf 8781442908838841073806) (lf 116553870311452) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 46734814781461) (lf 9372026978707803340900) (lf 46734814781461) (lf 46734814781461)) (node (lf 958547) (lf 7674737324360576057356) (lf 958547) (lf 958547))) (node (node (lf 1269787) (lf 963864884028997637) (lf 140750106263600) (lf 1269787)) (node (lf 3825655847) (lf 8855274911780210950174) (lf 3825655847) (lf 3825655847)) (node (lf 14564384921) (lf 1022425977131155478) (lf 14564384921) (lf 14564384921)) (node (lf 1153056760108089528) (lf 103363623239694) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 172037) (lf 3195173) (lf 8560280123490093989908) (lf 172037)) (node (lf 88255274378863047984037892) (lf 125353251864652) (lf 140751447769168) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 9371981913024715604014) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214755541699262988326) (lf 127555966140515) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81000834017446539126980612) (lf 3342687) (lf 1153009475872096282) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1144046255204073479) (lf 1417261) (lf 1417261)) (node (lf 52232104501263) (lf 8486466146488078221370) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177957) (lf 1153003977374351372) (lf 16175177957) (lf 16175177957))) (node (node (lf 83418980732527781374738436) (lf 113258757996572) (lf 990879885260718112) (lf 83418980732527781374738436)) (node (lf 97318524526737) (lf 1026938369496236060) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510599237781) (lf 1022418279878557708) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389566565) (lf 6124985643284297842702) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129505521691) (lf 837765192095219719) (lf 891816092660973624) (lf 51129505521691)) (node (lf 103916399648923) (lf 7896161313535881281566) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 1022407286104293408) (lf 1810525) (lf 1810525)) (node (lf 1153060609204125884) (lf 140747018584078) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 204807) (lf 3424565) (lf 7969714098252183502870) (lf 204807)) (node (lf 1368103) (lf 1080977167783411717) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 1026922976333217846) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243913) (lf 140752723689542) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 113810124955787) (lf 3309929) (lf 891797394923503642) (lf 113810124955787)) (node (lf 103915728511117) (lf 1080958476085461020) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071970524325265550) (lf 1135024762163740748) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449731119) (lf 720652912501719052) (lf 7449731119) (lf 7449731119))) (node (node (lf 84023517546408279848181766) (lf 139646432673799) (lf 7674728330355460833316) (lf 84023517546408279848181766)) (node (lf 3691405347) (lf 9371720695450234617886) (lf 3691405347) (lf 3691405347)) (node (lf 52232775720983) (lf 1022408384407977998) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800679) (lf 1153003977508569102) (lf 8523800679) (lf 8523800679))) (node (node (lf 52229017165851) (lf 98964972421172) (lf 140750643232836) (lf 52229017165851)) (node (lf 138551150149804) (lf 783720896786710572) (lf 138551150149804) (lf 138551150149804)) (node (lf 1576329145188270110) (lf 103365099675684) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 17249050865) (lf 8559982885914686996500) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1646727) (lf 3211591) (lf 1153018271696814102) (lf 1646727)) (node (lf 1035923583015338118) (lf 1080980467862077524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012103) (lf 1144030862041055286) (lf 15638012103) (lf 15638012103)) (node (lf 16175145161) (lf 5903597691702104670220) (lf 16175145161) (lf 16175145161))) (node (node (lf 3288604689) (lf 3539315) (lf 846773497706709024) (lf 3288604689)) (node (lf 3288719399) (lf 116553870131228) (lf 3288719399) (lf 3288719399)) (node (lf 1080978823360086160) (lf 8412679184486756958292) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 13577312605488510795824) (lf 7231952416195958210572) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825410069) (lf 1080950780913909790) (lf 103365233852454) (lf 3825410069)) (node (lf 101716973740181) (lf 9371756724247253647390) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270019068054) (lf 103364025933844) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577798329) (lf 7674584203072756809742) (lf 16577798329) (lf 16577798329))) (node (node (lf 6375596047) (lf 113254932594695) (lf 17181409374) (lf 6375596047)) (node (lf 8523276335) (lf 1144008871808434220) (lf 8523276335) (lf 8523276335)) (node (lf 140752254009504) (lf 1044959919260631078) (lf 140752254009504) (lf 140752254009504)) (node (lf 3195149) (lf 7231862348601457147924) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 8117360107336654782484) (lf 548869)) (node (lf 720663361889681550) (lf 126450682740741) (lf 1153030369411907652) (lf 720663361889681550)) (node (lf 401441) (lf 9372026947921477763116) (lf 401441) (lf 401441)) (node (lf 811075) (lf 1022424879364341808) (lf 811075) (lf 811075))) (node (node (lf 1253521) (lf 3391821) (lf 891816090379272214) (lf 1253521)) (node (lf 7046766631) (lf 1144030862645379156) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 1035953265466703926) (lf 15638077641) (lf 15638077641)) (node (lf 909387) (lf 7305550241306580729868) (lf 909387) (lf 909387))) (node (node (lf 11879456911) (lf 3375485) (lf 792721501656055840) (lf 11879456911)) (node (lf 3154468879) (lf 139646432886812) (lf 3154468879) (lf 3154468879)) (node (lf 14430150867) (lf 9371981933915436531796) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856689) (lf 882808890453426188) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893333) (lf 1144001175697211422) (lf 990883183795601446) (lf 10268893333)) (node (lf 103916265447573) (lf 963857187447685150) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603545) (lf 1022435872601735188) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443580633) (lf 747675609777618958) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1335431) (lf 3162395) (lf 8117450179329202356244) (lf 1335431)) (node (lf 11476967587) (lf 1135009369605242938) (lf 1153035867104346182) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 8486340039101441851438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474179749) (lf 107764756799556) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476787339) (lf 3178841) (lf 8560280124589605617686) (lf 11476787339)) (node (lf 15637881001) (lf 1080990361923141637) (lf 15637881001) (lf 15637881001)) (node (lf 51132458639373) (lf 8412643141396086767674) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 666609716973174796) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 86863432089605) (lf 7674737335355692335136) (lf 14161191059)) (node (lf 3288719405) (lf 954876376337989660) (lf 3288719405) (lf 3288719405)) (node (lf 51132995510293) (lf 124807724097604) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007267) (lf 1153035863212032012) (lf 2007267) (lf 2007267))) (node (node (lf 10404224882845061103626) (lf 1080958477495304236) (lf 891809489551409200) (lf 10404224882845061103626)) (node (lf 1515577) (lf 963857187447865374) (lf 1515577) (lf 1515577)) (node (lf 1777865) (lf 140752723296278) (lf 1777865) (lf 1777865)) (node (lf 2072701) (lf 1153029266276384782) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1351813) (lf 3211559) (lf 6493947550754970746902) (lf 1351813)) (node (lf 125905692565667) (lf 131948912148487) (lf 140751984640088) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 1135006070465986612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805324288167) (lf 1022425980218163268) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 94567664820356) (lf 3457381) (lf 1153018271965249562) (lf 94567664820356)) (node (lf 11068532857727317475340) (lf 86865042718748) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912858300615) (lf 8855473085556978401338) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484269) (lf 8117261023746805940236) (lf 16980484269) (lf 16980484269))) (node (node (lf 810731505810817156) (lf 125351036682245) (lf 1153049058693939232) (lf 810731505810817156)) (node (lf 132503030833297) (lf 1135032458745249820) (lf 132503030833297) (lf 132503030833297)) (node (lf 134705007206549) (lf 1022431474018287628) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852433461) (lf 1153002877996924942) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521685) (lf 1026916381478387758) (lf 140750106329144) (lf 51129505521685)) (node (lf 103366643761306) (lf 8855401012569777553438) (lf 103366643761306) (lf 103366643761306)) (node (lf 1567303803253391388) (lf 124807187529760) (lf 1567303803253391388) (lf 1567303803253391388)) (node (lf 140754603131118) (lf 7674521155976508391444) (lf 140754603131118) (lf 140754603131118)))) (node (node (node (lf 598021) (lf 3309881) (lf 846766899965755414) (lf 598021)) (node (lf 88859811084653856798556166) (lf 1144027563506122757) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 116553870311478) (lf 5973286983) (lf 5973286983)) (node (lf 13282128667113555558440) (lf 140752723771472) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 972862188216320026) (lf 7600842263877932630150)) (node (lf 130303739076749) (lf 98959670804508) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434513) (lf 9371900865823608832078) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718439) (lf 7969732107153134878732) (lf 17114718439) (lf 17114718439))) (node (node (lf 711652314142883974) (lf 86865042718727) (lf 990882084283973668) (lf 711652314142883974)) (node (lf 12550824083) (lf 7600842271570151194654) (lf 12550824083) (lf 12550824083)) (node (lf 65427317907479) (lf 1022424877082640398) (lf 65427317907479) (lf 65427317907479)) (node (lf 7986667575) (lf 1153006176531857422) (lf 7986667575) (lf 7986667575))) (node (node (lf 52229017165839) (lf 1035926877187244037) (lf 972891881338503248) (lf 52229017165839)) (node (lf 450607) (lf 954857684640120876) (lf 450607) (lf 450607)) (node (lf 14832836769) (lf 1022435873675477028) (lf 14832836769) (lf 14832836769)) (node (lf 3293443) (lf 7231844334202947633172) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548871) (lf 3178773) (lf 7231952420594004721684) (lf 548871)) (node (lf 87421510402190) (lf 131950455947318) (lf 8560226106682844512324) (lf 87421510402190)) (node (lf 4765294659) (lf 9371756733043346669614) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 1022435874480783408) (lf 1859779) (lf 1859779))) (node (node (lf 1646745) (lf 3440975) (lf 7674728322658879438870) (lf 1646745)) (node (lf 3825606697) (lf 1080981567239487574) (lf 3825606697) (lf 3825606697)) (node (lf 5302231115) (lf 1144040757645852726) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 639588119208902668) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14026940557) (lf 3473789) (lf 7969822190140798730272) (lf 14026940557)) (node (lf 97318524477583) (lf 963872580610506780) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761491) (lf 8855464093750886432854) (lf 1761491) (lf 1761491)) (node (lf 141303419117745) (lf 990895281510514700) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805780629) (lf 94561624227845) (lf 828759094768107568) (lf 10805780629)) (node (lf 103915996881045) (lf 1144001175226859550) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691760790363645214744) (lf 1022401787874983958) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248886969) (lf 7674638246268285353998) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1597579) (lf 3490077) (lf 8117504222524730900500) (lf 1597579)) (node (lf 12013887651) (lf 1144016568994218042) (lf 1153042464174211142) (lf 12013887651)) (node (lf 1026930679425286276) (lf 954858784151928878) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8707908163813707907236) (lf 114361826566224) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7453250302387237781643) (lf 3293529) (lf 1153049058022850582) (lf 7453250302387237781643)) (node (lf 11611234467) (lf 1135033558861054054) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947084) (lf 9371873833230728282170) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194605) (lf 6051207673089068548108) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013756563) (lf 98959536390151) (lf 1153030366995988512) (lf 12013756563)) (node (lf 7583703087) (lf 1144027563506122780) (lf 7583703087) (lf 7583703087)) (node (lf 102762974708232082422267924) (lf 1022401787203895308) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023635) (lf 990868890144440332) (lf 2023635) (lf 2023635))) (node (node (lf 10671579275) (lf 1144008871808172037) (lf 1153035865627951152) (lf 10671579275)) (node (lf 3825639465) (lf 7822347315643144585246) (lf 3825639465) (lf 3825639465)) (node (lf 14832722075) (lf 1022424877887946778) (lf 14832722075) (lf 14832722075)) (node (lf 14020088513050675347548) (lf 8117504219226196017166) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 188423) (lf 3375405) (lf 8559982887014198624278) (lf 188423)) (node (lf 125906229469349) (lf 139647037456460) (lf 140753058463838) (lf 125906229469349)) (node (lf 118211393151171) (lf 9298122882434240004148) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870068535266394310) (lf 124807723860036) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81605370651179753903570950) (lf 3408231) (lf 936852086921494554) (lf 81605370651179753903570950)) (node (lf 97318390292621) (lf 1026907583170199580) (lf 97318390292621) (lf 97318390292621)) (node (lf 113813078204559) (lf 9372026955618059157562) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523751535) (lf 6493974566855176880140) (lf 8523751535) (lf 8523751535))) (node (node (lf 954862087250813060) (lf 131948911755269) (lf 7969786163542802956324) (lf 954862087250813060)) (node (lf 1080961229026328720) (lf 1144046255204073500) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002018649834406036) (lf 1044959917515800588) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007221) (lf 6789077437138304417806) (lf 2007221) (lf 2007221))) (node (node (lf 10478164982626875817996) (lf 1080959575597105159) (lf 8117504242315940200504) (lf 10478164982626875817996)) (node (lf 139100906021045) (lf 9298185920734395400222) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980353237) (lf 1022435873407041568) (lf 16980353237) (lf 16980353237)) (node (lf 17114775790) (lf 1153003977911222292) (lf 17114775790) (lf 17114775790)))) (node (node (node (lf 335897) (lf 3178821) (lf 7305658333195195957270) (lf 335897)) (node (lf 127004935774371) (lf 963886877550231636) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047028805) (lf 139646433067062) (lf 7047028805) (lf 7047028805)) (node (lf 128108608659625) (lf 140752723837016) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1140973581) (lf 3457393) (lf 1044919782925385754) (lf 1140973581)) (node (lf 8707655931444491223180) (lf 1035926877187244060) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226405969936) (lf 9298122896727891165262) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114718383) (lf 846773496364531724) (lf 17114718383) (lf 17114718383))) (node (node (lf 963857191810515078) (lf 927828389891653637) (lf 792724800190939174) (lf 963857191810515078)) (node (lf 31339638464533) (lf 9297942726354516951070) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 1022435872199081998) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783975) (lf 846764700405596174) (lf 17114783975) (lf 17114783975))) (node (node (lf 52228882915351) (lf 1135006071070359604) (lf 990910677894529112) (lf 52228882915351)) (node (lf 1040431) (lf 1144008871808253996) (lf 1040431) (lf 1040431)) (node (lf 17248755921) (lf 1022418281623388198) (lf 17248755921) (lf 17248755921)) (node (lf 3178761) (lf 8117288049742616723476) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548883) (lf 3293461) (lf 828743701605318676) (lf 548883)) (node (lf 2214830097) (lf 139646903238710) (lf 990899676470018116) (lf 2214830097)) (node (lf 13624729795) (lf 963865983540707374) (lf 13624729795) (lf 13624729795)) (node (lf 64328208785445) (lf 140752723509296) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1006739467) (lf 3244369) (lf 8117459187627968741398) (lf 1006739467)) (node (lf 11879653543) (lf 1035953267547095140) (lf 11879653543) (lf 11879653543)) (node (lf 1663171) (lf 927843783054819386) (lf 1663171) (lf 1663171)) (node (lf 1941675) (lf 6493920523659648335884) (lf 1941675) (lf 1941675))) (node (node (lf 7674638256168252850316) (lf 3383707) (lf 882808891795603488) (lf 7674638256168252850316)) (node (lf 131403384938639) (lf 1135009369000722460) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728659) (lf 9372026971011221946454) (lf 1728659) (lf 1728659)) (node (lf 9445818464107209818288) (lf 8117450174931155845132) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14563942553) (lf 927836086473162757) (lf 972880885416919088) (lf 14563942553)) (node (lf 9002839869819446395028) (lf 7896044219945569435678) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384981) (lf 1022418280549646358) (lf 14564384981) (lf 14564384981)) (node (lf 1153056760913526968) (lf 7674674275065304383502) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 7158066364012550996100) (lf 3277089) (lf 972858889681436692) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 117653516156933) (lf 8560262142076933308496) (lf 55528894308389)) (node (lf 1630279) (lf 8855392014166615818286) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 120958896332892) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42334217805837) (lf 3244383) (lf 8117288053041151606810) (lf 42334217805837)) (node (lf 11745452171) (lf 1135039056419192944) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784583) (lf 8855392020763685584954) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501005) (lf 7969669056758351577100) (lf 8389501005) (lf 8389501005))) (node (node (lf 46731190542357) (lf 5100503045) (lf 8117540257918819696672) (lf 46731190542357)) (node (lf 7583703057) (lf 1080980466318344220) (lf 7583703057) (lf 7583703057)) (node (lf 119311307530389) (lf 792710506875322380) (lf 119311307530389) (lf 119311307530389)) (node (lf 1728691) (lf 1153049057351761932) (lf 1728691) (lf 1728691))) (node (node (lf 837756402512576650) (lf 95666437537838) (lf 1153042462697816112) (lf 837756402512576650)) (node (lf 12416622745) (lf 8855364983772758523934) (lf 12416622745) (lf 12416622745)) (node (lf 14765605018) (lf 1022438072027676698) (lf 14765605018) (lf 14765605018)) (node (lf 139104127525053) (lf 990869989656068110) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1237127) (lf 3522861) (lf 846764700942467094) (lf 1237127)) (node (lf 8412526037914533249156) (lf 963883579015348302) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7896134315035445444742) (lf 927843783054671926) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243941) (lf 1022435875957178438) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 113810124972175) (lf 3211625) (lf 1044938477978583066) (lf 113810124972175)) (node (lf 103915728511141) (lf 810742494416699420) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781587041621250719886) (lf 1144030862041055308) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927759) (lf 7674566187574735667212) (lf 7449927759) (lf 7449927759))) (node (node (lf 84022336846697872777953286) (lf 138547391594524) (lf 7305739405685070168100) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 7822194193255813709854) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1022401787338113038) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 8117243010447808053262) (lf 16443547861) (lf 16443547861))) (node (node (lf 18144022454295) (lf 1144009971790233646) (lf 972885284268736580) (lf 18144022454295)) (node (lf 138551150198964) (lf 9298239963929923944478) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364418591) (lf 140752723378208) (lf 69825364418591) (lf 69825364418591)) (node (lf 17249067249) (lf 7674539170375017906196) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1187975) (lf 3293509) (lf 6789194535126662774806) (lf 1187975)) (node (lf 8486285992611741450374) (lf 1035944471454072916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 963886874261880886) (lf 13490512069) (lf 13490512069)) (node (lf 16175145189) (lf 17181728862) (lf 16175145189) (lf 16175145189))) (node (node (lf 2214731789) (lf 3391859) (lf 7305649331493499338784) (lf 2214731789)) (node (lf 1433647) (lf 102258474139676) (lf 1433647) (lf 1433647)) (node (lf 132505178595473) (lf 9371981930616901648462) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129454063665) (lf 792710506539778060) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825410071) (lf 963857190736281630) (lf 8117396146029278461990) (lf 3825410071)) (node (lf 11363716796102272647188) (lf 7896017198347805163550) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135804116066455) (lf 1022401787740766228) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001689) (lf 720654012013346830) (lf 17249001689) (lf 17249001689))) (node (node (lf 2080563215) (lf 8926101558) (lf 120958896291932) (lf 2080563215)) (node (lf 8523309111) (lf 8855274919476792344620) (lf 8523309111) (lf 8523309111)) (node (lf 140752254075088) (lf 1022425978204897318) (lf 140752254075088) (lf 140752254075088)) (node (lf 3293449) (lf 6493992585651732906004) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 990895282047385620) (lf 1335429)) (node (lf 88521290481808) (lf 927843783054671879) (lf 1153049061109858372) (lf 88521290481808)) (node (lf 1613893) (lf 1144009971319881774) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 1022424879901212728) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403029131) (lf 3424597) (lf 1153035863883120662) (lf 10403029131)) (node (lf 12416524453) (lf 1080989262411497479) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140421) (lf 1080966172667117626) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859787) (lf 7305577262904345001996) (lf 1859787) (lf 1859787))) (node (node (lf 1812127763) (lf 8925921287) (lf 103364831199264) (lf 1812127763)) (node (lf 1071953480082866318) (lf 117653516156956) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 51133264076869) (lf 9372081021903331885156) (lf 51133264076869) (lf 51133264076869)) (node (lf 974931) (lf 8117459182130410602508) (lf 974931) (lf 974931))) (node (node (lf 85231410240267290920763402) (lf 1026915279751708677) (lf 7305793455477668479024) (lf 85231410240267290920763402)) (node (lf 3825655831) (lf 9297996769550045495326) (lf 3825655831) (lf 3825655831)) (node (lf 14564384969) (lf 1022431474689376278) (lf 14564384969) (lf 14564384969)) (node (lf 1153055660596461752) (lf 140750105985038) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 303109) (lf 3260709) (lf 1153042460818767892) (lf 303109)) (node (lf 88255274414891845003001860) (lf 125351037075463) (lf 1153049061915164752) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 9372026949020989390894) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563297027211302) (lf 127558584074344) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81000834017453136398098436) (lf 3514795) (lf 747682206847385626) (lf 81000834017453136398098436)) (node (lf 26941055082509) (lf 1144046255808168048) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465414) (lf 9371909862027747311674) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980517101) (lf 5903651734897633214476) (lf 16980517101) (lf 16980517101))) (node (node (lf 83418980840614172431630340) (lf 116553869918213) (lf 8560280130087163756576) (lf 83418980840614172431630340)) (node (lf 132503030849709) (lf 1080981565829988380) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307415701) (lf 103363489062924) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566549) (lf 846758103335731214) (lf 8389566549) (lf 8389566549))) (node (node (lf 15944730714125) (lf 95666437718062) (lf 936852088934760504) (lf 15944730714125)) (node (lf 103916399583387) (lf 8855392005370522796062) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556749) (lf 1022408385615937568) (lf 68725718556749) (lf 68725718556749)) (node (lf 1139544861982818492) (lf 1153049057485979662) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 598023) (lf 3473717) (lf 8117288050842128351254) (lf 598023)) (node (lf 30239724216359) (lf 1080977169192976462) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 1035930175722176566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243881) (lf 1022435876628267088) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 113811198697611) (lf 3342697) (lf 8117504225823265783834) (lf 113811198697611)) (node (lf 130304812916909) (lf 1144008871808172060) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712209) (lf 1144039658134208588) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 8560009903114404757516) (lf 16175194343) (lf 16175194343))) (node (node (lf 87421443301523) (lf 139647037456412) (lf 1153029267752779812) (lf 87421443301523)) (node (lf 12550840499) (lf 6641611579735509680158) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 1022413881966198798) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 5903651735997144842254) (lf 8523800663) (lf 8523800663))) (node (node (lf 18144022421519) (lf 98964972601396) (lf 972886383780364358) (lf 18144022421519)) (node (lf 483383) (lf 783720898263105580) (lf 483383) (lf 483383)) (node (lf 1576329145188204574) (lf 124807187562532) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 2105585) (lf 1153006176934510612) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1187973) (lf 3227975) (lf 846777895082197014) (lf 1187973)) (node (lf 1384489) (lf 1135023663256404052) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 1035945568885194806) (lf 14027399365) (lf 14027399365)) (node (lf 16175145129) (lf 6124958620587021942796) (lf 16175145129) (lf 16175145129))) (node (node (lf 5436088337) (lf 3252619) (lf 7305703374689027883040) (lf 5436088337)) (node (lf 26941189316623) (lf 117653515976732) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 8486466160781729382484) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 7674674273965792755724) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5972893717) (lf 1080950779503951879) (lf 1044938478783889446) (lf 5972893717)) (node (lf 103915996995749) (lf 837756396002263070) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076770979996205891734) (lf 124807187431444) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577667257) (lf 1153011674090078222) (lf 16577667257) (lf 16577667257))) (node (node (lf 88521357615255) (lf 116557158711350) (lf 140753059151976) (lf 88521357615255)) (node (lf 8523276319) (lf 9371873825534146887724) (lf 8523276319) (lf 8523276319)) (node (lf 140751985574048) (lf 140752723427366) (lf 140751985574048) (lf 140751985574048)) (node (lf 3244301) (lf 1153011674492731412) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p37271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f5c3e492e527bb0fac4ee52e593e2285c97293db87d2261a972c2b506be4b923e4c7690f91214e4788852a7af4f14040836b01060ee49db83dd27ad4f661f58990a7af011402393d5a2b640941b791c6a7a716942a653d1837e36a29e7c3ef136d4f363a7927ea79342c47f081bf1d9d4f169e493c4a7971b8c27984daa7930fbc9e3c3eb136d4f1699093c3942e0f9c4eb47ab8f421eaa9e0c6710ed64eaa166c2cd0d494efe7fa8ee1037e42f29dec6e309e61c5a9ddc6710dbe1c4a448c8f111213b0e7618ed3037e42ca761c1b9038a3b0a9c6c52327194ee612e831a8c3708e430d53b584724ed2463c2012551217e1af83f3144d186e35a86030e8a0d5c1d4861b06e6231c478885ea76f010c023833f055a0bba9dac7450c061ad419382a90c360b0c9d9c8c5120221429d8c69d0e2d4ebe1408dfca75b0c341e5538b80ea4e2c05f4ffb808a011c09c83dd1ff54eae36f8650a7531b8c2798710a74f1db42cd879491a3182c9d3488f91a2240444753a78e9619dc31553a587d6284a9d1c5970af14e8647888c6a73f16942a8539d8daa18e23f9c8ff0fe601d241cc89b043221a441c536589da4d9403a536980ea4da411d539b918a24044865399a72616429cbc18b01254e569b993710f314e4e453881b9206206a9c8c5a901254dc60ca937091ef242c47b8722a6ef08649bb881ea71b4e3409e938f915220464828810a71b11b42c9538b8ffa1fc29c4c11b02b14e1e0c68166a70b16a49c1c4fb01254e061ef8c9491f3240447c8722a6ff2024455c8ff11554df64188805920620129bdc21926f322ac9bbc8ff1069318e1f283eb18c54dd644a87fd920a1ff29b9c19726e30444049536f890a1e529b6c11301254dae03a823d26d320f43f847f58b2601d43fa88aca6cb4d943f9536791564d9647f8896a6c70dac1dc536180aa0c8a552caa3154a024a9afc10901254d760cc8092a6b70cfc372831e8aab143c20c84568a9b15343948554a6b31cbc2d953578d721eb23e4c6ef0f91228e48088a2a6ab06641519353822a024a469c8f111a54d462dd872f0f9d4d3e21e8e5ca5d31814974534d8eba1b543e2534b820e03929a4c69f0e6616e29a3c43d0c714d1605b842509614d0e2418092a68320c4413c903104d4cfe3fa807490cf22ec43353278b2a4c9a99ec6cf0f89239637287168d1f2394347533b8dc21f1a99cc7290b654cde3b887c6a66b10f4918530f8e6e0d941b3930f0b754cce1e593318e6e0d941b39313a62616ea997c515006d242628485b28fd31fa4484532d89c61bf2995c2b50d494ca607084d8a64f141c2be5325836a4a1624c928526470aec0da83c8a6431b843e6531f825205ba98ec3cb0e6e16d21a7c7530a9d0d2e1a780890695160636083dc84db09b4191457b8b021cbc2bd531b892a124401b463f8c0a18fa98cc6b70f631cfc3d848e18c1a184413b47ed8fda238434753178d1e241c48b88e0a62b223445f8854a62712649875311815a06cc987c497006d4c361e886c705d94c2e19986faa613195c31d5307a5d6246a982c60f0c2200da981c75f0ba61f12980c90f111723c444552ff8d5e138c24780b7095d4bf60d481ad006d4bee484890b11d54be692e88e8a5ef0ccc37e52f5856a4b92979c22d04f94bc607092ef856a0c7a976c60b0d8a4ada96fc1b124c5245696f8914a5d7240446848e391c61a3a974c43d0c7d229646988f111494b9e0868350a5cb06c41e552538a12494a3e2c7a30f894b8e2de85b2a5c317443a987b8a5bf245c48352dd81d603a4015808702d14b6e13a86eb04f14b6602c82750dd64a7a96bc07510ca1fd647387f4a5ab104422c52d380b2190c18882768737011c14a822504ad0e461c8872b0735030602182dd01814b4640889051065069628785b48347069400881a2a59f049c0928738a59b0d7c1e152cb808a1d343a7814ea59311e426584fca58f1cc439b8578a58b01140c88092a587192423e92aaa583183432586a4a57f089412a52bd8e9e0e5295dc60b0c1e10ba95ccdcb08ca373295bc2b10d494ad60cc848925614ace00980010a4e109a955c05925554ac602c829901254abe0918146a55b048c0c88146a55709e401a845aa553065410f514780b611f40495135a28e1bdc89a52a785ba0d4a1ccc74f07314a960918389028d4a8e085821ea543010c060483d920a20f294ec05925394a7e14a8059044a09e294ec279003e024a94dc059052e09ea004c0130012000403a843f0fde21ee481887aa53308e43f552978d861d443dd5295890e024a949c5cb0b4a17ea948c121029949b628485cb24e91fae2e084250e8602dc301861f118a1fac444c851111249b434684b0a51f1bc426e459f8eda167c2bc528d835606bc01b528b8a1e49942dd9289892e1162943c48f095d4a1639b85baa5070ae415d9257a4ae16ea940c44f006d49b635d926ca4d7180c3a286b524d549fe1af8398a4fb182c315527b8d2e1efa93cc4810f2949de2879275892616ca939c4930b7549c63a086b90f5149be28485b8a4db02dc163526b8472187a934c42523b1499e40289031125499624992638a1e16ea471c90b11c549861b28278a4bf104423b874b0e9a10c292ec9171229496e05b81cea4b3143c2d952578a2a145c01b5255882e117a929c5cf0b654946043808d06a5) (ReplayFast.packedGroup 6 0x50fe09481b6a87b1db42cd93fb281e059c0948900a87716943ce54398ec6247448d88d3114623d42b494378caa50d62c2879ca867124c92954318d6e1eb299acc73191a320422e9334a85f186429488a1119150b635b87aea857124c2e685b28cf731ac249926d0cf631e421a8c89284b109490e467b8e9619ec3cb879d0e5e178c2d9541f8d361f1a9a3d347283e5092a14cf7b03c23d72a13c7490f2d508e1528680a83f1dc42cd87c7281e4fec37684590066059aa0dc12902cd503e2bd85790a26059aa06c74b0d014fde2128618a7bf175c2ea8c9318e64e763b49370a717041c074538985521a3a26ac69b09a94e16208845aa6e31bb43e353578fc21f929a3ca0f283d4b763a492a78b9a1ee2952c03b27153fee1b58ffaa5170154a0d4ec7867a503248bc60b27bd242e03c93f6920b13e49c2462b8c1618aa481c763268d240602d928a8fd71aec3f548ff8c0a503a47ec1c71d8d23ee027938891eb18149ce48f185464dc2477c7a126ad239e0c583b891bf015c96e426d856609b246dc1912549236608692a68c7b181431e46198c06186209dc03d027518e63028638847b00fc11e423f807e08fa11dc03f047510a60208428884f0104213442b808210aa05ec03b017902e601d80b8817700ec05d40bf807602fa0adc04f02b50566027815882bb013c0ae4157809e055a09fc03d027d033602680cc81a3013406840cf809a033a069c04d01a5099e028826684d30144134426580a209920a0c03d0281090601f824084d70144135413d807a04f2220c0530881110e0298442887f014c21f444780a6111a222c053088918ee302863a910f242c44348c39216230a3fbc9170fed233648b88cc8033239c00c487591ce21d241fc8e7107d20064738800917f239c46d480b91ce202a44cc8e711312206473888090ff23fc46c487391fe21ca424c8ff1091207e47f881e902723fc409486d91fe21fa430c86d10c1215e4368856914322fc450488d917e2232417c8bf105d1a3e478868e918b23c4477485d9202217244fc901113d22f648088c490d321a445e48b390d222ca43cc86910f1237643488de916321a4458489b90d2226a442c869110922ee45d88dc90b322ec42c484b9176212a420c8bb10811f8e48287e290e324144384829920a20a23f0c9030fc122d648188b4908b240c422472391fa1c8a3fcc8fb0e451fde47a872280eb1fe403a47f18fee01d23f7c7f100e91f963f7807480331f9400c47e78fce00623f1c7e300314c26366860526111ebe3d087ae8f5b1e843d6461d8c06187230fc6030c3d4a6635d9298a513016c944540b80b6502aa03c055280d49e63609278a70f015c9c3534b80aa4d2a9d5c60d2755155602d8554a6b70ab49ad52f380b24bca969c29725a54b6614a92d8a5b7016496d40c1821a030296ac05b25a94c36158930ca5e31bc4978531f80ae4c7a981c6db26054afe14a92bea55b011495652c385364b0a957c045255d09d602c827484ef016413b427980b209e213ec05904f9116e02d845a88bf016c22f445980b6116222bc05b08ad117602d845ca4ab016c92a427b80b209ea12ac04704a9498602c9260818b010c06240c38086030a118c61104611076307841c829b01140a64149808a05220a3c045028d039e02a80e681d7015407546538c1a194a948c045252105a602b816882d7015c0b5416f80ae05ba0b6c05702d903a602a80e881c7015407140e580aa0392063c043018d052e022814a82cf015c0b3414f808a053a316c60b0c5918c630586308ca31834328464f8c1a193a129c04704a5096e023825a84af011c12b4259808e0962217c049085d10b6024842c886701242194431809210c221ac049086949c63d092708c5f182c31746338c1618ca264c05509914f9e02393e691a31af446853b78d824eda470c05911c14aee02492baa4bf012492f541fa83e508ca12cb8b1926100460d5423990232345c586ed08ba31cc2ea9334a8431adc63547e18fc20062a0fcc1b171650742008c92a83b1da43e3541b81c6029ca0cc0a90d49505e22d860f08321ce2a0ac7390266504a288c5110a2600daa09c6a128254e360bf80412719504e34f80af2609504689191c7081246728a4c3a90c3608e48ab86372291503e36a863a899304242649406a81b0ab4084810f063a4a7c177540b898e4a22a04c7270e5a1e52a03c0a901c9501602a80590639500ea0185d30bb22f22a01cbb92803175c67753ff8e9619dc3ca42c38d6a08e4161539fa73e016c2bd53df8c221a8412b82eea4f30d1c9ef5249a3aa10248a25167a492459c30a92168c571d2c93c862aa7fb431c0dd8ef8a7f71db42be87290f314fe63b6874d0b2e1e629fbc1630b424fda9cfc76d0af64e7c2be53f78eda15ec2be8479273f106422c479f8e9a4e7a3cec79d0e4a1e7a9fac6012723169c9c84ec78372071476353f3831a062c3cc53f18f2a1e5c0cc83b8a7df16a42ff53ed8b4215ea9f5c74d0a121ce29f4d3e9038e072475353e9a076071479753e780f6009c12b53e3a0623d1425c902ca7bf1b8c27b8716a7a7011402493d2a78b1cf435887a98f421ea29e0c60d27814b969e292e507d64f5e1f289f2a78b4b949908a2b07be285a972d3d7278a1f2497293df06be4f8a9f2c3eb14094f8e1f593e1a5ea0fc44b253dfa78a)) (q (ReplayFast.packedGroup 6 0x13a2ac8c3610771563e0c78148ab1b1b14316484d8c6e099c22288851099562e40d884502ae09940ea82f701c5562601d80fb0fc9561e07b803b009e046c3f788112b05561638286ff0d49560e0e2813cab0304740dc813caaff0e240a5557d8bca178c38b557b8eb218caabcc8851049136e04380c289ab135426d49d980a6013c84c48598dce1f3a19cc7f110b20ce24dec3ef07c20f9c63249b993b226f41fb89b8a6d7014401f822326d6099c422883b0fca198411e555daaba20ea401c42710f2200aabbc487090a024404783b90e9e1e52a6ac08d29a955d61a882a3054a1e72ab9c47d08b955c6392872f0a9d55be43c8818a49f1bdc927536b807e197432b936aaadb143c2bc538782524e1aab5d4f102921d3c967556988d21fcaab3c09106a15596355886b8e821ea2205c40b0df6231443555638d2a1a8c17655618d8e1d543df555f8c4210baaaec84504cd556e4098808aab3104421685952841555e3138430aaab189c2175553825e1ce2aa8c11b0279553e09e94e911f5553611482568c4b189412b554b806610b2aa4c29504e9551e29f8148aa8b15c40b555438e9618b2aa0c77b0e7154fe0918148aa7b166c0b554d7a9ae04f2a9dc11d037e04f2a9cc80b117154de04f80c2aa6b1dcc2be5533908a20ea40bc841102d54c61d0822304d154be20893850cda10c2a96c097019e02eca95c7fd100d54a609d94e902b1549e04b80d0aa4b14f40a4482b823e06840ac881f10551fee0d088270ff5548e04e810301c95486050951f821e030a940c51129f215e40b29280aa3b0a7412b551ba636539aa8cc29f04a9545e1ab83a906e554560ef81752a1a047c404881f02b14d0e0249342aa274e6c30c5511823e055aa87c0f301e24402a86c09b019d542e07f80f51ed53ff601e8041007e3ff2a84c6e309b1541e2388e64aa0b395c6fd86371cd9540e290813caa031fc445d866aa9ff367c2ae8e62a9fb143c2be54fb90d22092a7cc5110af951763a0945ca70b11dc9c254f7844608eaa7ac2d904a953ce1ff859ea9e3064c0a754ef8216031aa76c18902d903a608280e8a9d704eca74c8111039539e37486a4a9cb040c06354e390ba0dd2a70c755079e0d7c3dd86970791537e3a394dd87520d5ca6dc13906e95366146933ea8931cfca2454b98d6652e2a6bc8011029535604383508b1f4cfc456858ea9a71d243ca54d18d8e0f443dd54cf81f613bca66d3750179532e0948168a9931a741e554c78eb61ce2a62c6e90ee6115432754c38e7e1eaaa60c7550f7552fe15682f0a97b0ab418f54bb8dde1f3aa5cc4250c3d52de1de8738a92f4c6c35247cd8f961f343989496a96b1dcc39c546f8dd251baa59c75924f952c63a09448a95f1da43e554ad8e821ebaa52c3570e825292a55c155087a15aaa54c18702cd529e128862ca94b18143b288f8a9470d7c1e254a187ea333a9c4c6dd2711527e3fb8906a93b1a8c178549b831a05b2391c8610e45526614c827aa92f1a741e15495811610baa49c757085d52463a6854ea91f141c2a7548d8abe48b2a45c35f072952263b887cea90f1ce41b29310a90b428c0ef8fb2a9070b943524b8b8312059a2cfcb8b0b3e0fc4649459f8faa167aa40c25128ff1b14319547d8de21a92a3dc5010a5151e615883c2a8ef0d7c39c54758d621cf43d7547385624b322cfc59f28d2324c1f88b8aa8e30654049546f88aa134aa36d2530d2a4b82a35c415085951a63b786e70f8d519e35c87a8a8cb195421b864ea8c704e40e654618a12152a48ac9150f51517e375864ea8bb04e429887af284b228448854218822115aa07c5a70ce61e52646c5070a953206217854a98f30a6c13a467ba59e0df40a3459f8b3e19ec2788c73811e022c2d394208b3f19ec0478b8b18e6167c2ea85d91902324c2878599266e1dc434d940e8b3f31cc33d808f191a167c640843d246211ec23c845f08ee491c2fb8033243a172c0a48c790a4641022cfc67b0b32143c047808b0b3e11e4a10c21f0bfd503e2be941b0b754f7e36187510f714cd623d847d0f2944be89d912f0abe4192315c6790c5531ae15a832291bf0294071467ba7be19ec99a88df1926503c6489447191249b463c8435284a31aaa07cc8d269a24643f4933524da31e439f94212496170c58153df971619ec9ef8c808cf719ec3b6859b281e143c932857d28b704a4a2cc18b02cd237e6408c8d17164e743e48c7308ba306c21e80cb1f56237c074810501d6426489581d721b9503e3b6939f0316059ca07803308b1515e1538680a8ab0a8c1dc54538fe2212c1325451863e0c841598278a89f06440a3544d856a0f0a075c0a501d5512e96781468cf72e2c33d944b289a4d1c64085d7273a324a924d24923715136646867b268e32043b1944b0b524e743ce92471926195436a934d123a234c31c855f215a06240c3931f228a410487881b916054fde35993f6a89719ec5c5944b268e4cd2a25cc73010e17542ec8c811926143c2ce87710afa062427e85fea8931ae43d7543d884a486aa1cc7e3100d50363ab927ca68f1db404685a1141f1e74a0687988cf732345078a0b17164d1c3e48c93287a32042eb9335269a1bc4249926d18f21404a1c843709a619ec27a8092a84316f4a1087aea88f1d4436192a6a88b02949a55443814a0392a20c6950f71) (q (ReplayFast.packedGroup 6 0x2e2b50ce1d08123812a8ec60b0c225472b4fc481085d5a760c3812102915a6e2919646ad3304247df5697851a0a1c6ec5695808200fc6f0569388e611bc724536984464da20a0c1410fdd5a4607b80ff1a8d05064088140ad1f1514219568d807a01046c0568b9a8207146bf5689804601dc061565d8e5a1ccc2bc86990d3e134c6bc8dcd1b96373cb2e96471ba55a1e1c49640ad0b01440268d5cad07027407356558dee59526fed6831c260a0c6fe568385220a1c6f6568190420562b3fcdc9037236bab3ec70d28ad39860dc811d2719384673086f71c21591e25b855919c94a9e39386c72c8e4a9ab3dc18f029d59e60bc855d2cef05649c9858aaceb048c0a6567381de4cfa02fc18700bd590630586112c8159c601580c2acdf133422c566d8c2a3722b35c17502b14d26061809f269159a6061802b028d599e39687330af9599606b84d8acc7182c30882a104ad598615082eea85f1acc212942eacbf394c2918e6eacbb37242918dce89b7027c26d565b868e1c5ab2cc60b0c1e14ec218565791761fc2b2ac2ff0671594e061809f0b7524ae495892d0125594623f842eac9f0d141538712ac5f0114b17564d8322053ab25c60b0c1a341468486571a0d5926305860d00fa01ec34056478f6a529ab22cddb0c2a387ab18ce71037a58c2b21c39b06354dbe3968727090e4dba99ac72d0e4e4cd2b1fc1af2c7d590614f8256ac7f06ac982563d9bae38942048e16ac773964735855f1b4958e619f8712ac6f0674b1ac69f0e6616eab19c2a7077158c66dc8e71038e07246c58d4f2c5f048cb13c09f26095896305860d2a8b023c0468680a94f1a7c39985b2a86b14f4a784fbf813a030a7dac7510f7d3e6e3ac94a6801f013c0078f5c9eff1a4434b831e93c32204456400f9aea014c0288fad1f122784324864d001e1e543cb85712b513dee362927c93c301447c480531f5a35d44f08279006208b4007962d2c4e05aa007c74d001d27960c6954493c3014c7d68091011a27847da857108b600cc0b549e180a23e2414c829b2869017e0908146801f3dec0298fad001e497c7d3400fac4a3d1c0298fad13ca15c47da85571ef601447c4852300be2784007861307363dfc30a836f1f7e1e247cd405f8a46155c005805d00be0dac09f962b903222c42c556259ef61d3c9485617882210c2007c00f00ba017c539c58b085621d643a88ac93cb3dec0288f8900a63eb49618fbf13ca3ed4b0b808f012205ac018812114e609e2b0bc9e51f6a014c7d680511f124b0c7df96172c4a05aab0bcf7b00a63eb401980310242116c539cf4700a63eb40288f890c961c943a7925f0e96585c7d38f7f0a46185453949e580a63eb40288f8925863efc7bd818d02d604843a7925f0f161d2c7a38fa71f360e6c7bf836f0c2a27927bdc0511f12014c7d68d751ef606342b8847b02d600ccad2864d08b5588e24984d89ef7588c7bd80511f12014c7d6961d00a23e240298fad1aea58ac0198031025609e4b16809108b558ae0c480511f12014c7d68d7502d658b41168279052e0a647ca84031f35588e0298fad1aea58acb16962300a63eb4028961d1f1158b62ba85770e7158ae0288f892c56014c7d6822d2c3a09e2b15c29705323e542048f9aac5320cc408813aac4701447c480532c463eb2b13c08f011a4aaab11d2c32c4658960c5879cac4705ac96180310f3a588614c8278ac3f04840c3816aac3b19243268794ac3708941295619821a4a828b5c30922d5585e12b839b05421942b0ac36505720f0ab09c18f028d31e63298c790c9d58460c992aeac1f3c448ac82bf233558363bc87850e71582e7bb81f720c1582608288deac0f1c2438186a4ac0b015c02a820eac0706c49989320ac031a8c15c932f0b6557fe94183c8a64306c41e592838d464a0a3ebc7d726411b863e986e0abfb00c412b55fb8e925342afcc6df0ce21c42afbc60d0ee61c6aa63c80b10591c6e28394c68e331c6c34887189207181448155f5831205a2af9c6ed0f9d57c6a3392fb261557be1ab87670fed4dae146936aa2034404201910cabdb062c0b655c5ab8a2b94af5c7690f971f543e555e98faa1f1aaf3c90f118a1be2af2c2452b75115622a87730af1578e36282f0a61f4b7c0d886a309324c3c1e555e1a5be06c435183ca922b24543e255df836249caaeec49309a5576e32b86cd26171abc985459d843616742ff46e18dc24cdaaecc5cd0f79575e34787f88e47545c1ab8722abab0a8412d55d3890610d2ae8c72f0a161e54ae7c483085d5736336879aab9710f498185d3123a224425f55c98fbe1af433b862d07121e72479c88d11e5571e28485b4ab8b0fac57055c3892e10baae0c2a10d0156fe0aa9064ab671cc41c94c2f985e1aac3d685c52b6530be35587ad0b7a170c2e28c2f2b7a0fc45b255bd8a1206c42da55bb86be49fc1c98191029156e635587ac9187230c47555b78cae1862adac72f0f3556ce61083f718254be697c87c4ab63143c39c54a78d8a529aad7c12b025a55063c3954082c300c4015816129f156b6967958eab570dbc11d55a983161e2c3bf95a782d65696096812b0e71568e04e95a18206030aacfc017002212e4067959d887e566e442880cab3300c41018b8aab2f0414100821eab2b14f4ac7558bab161f92ac9c18d0ae205a241cc0ff1072) (ReplayFast.packedGroup 6 0x5c2aaa3c1932a8d5d4e14d9752ae1f1204b8754f7850253dab52c1bb2d4955fe0c8957e92071b5c481552781de549aa24c5c3289153d614e94f4aa1f03d4a87550b8202542a47fc75d11fd23ee0b988fa91eb1d7447a48db808a236a46cc2a311b15ea63ee97a8b00f063ca9f400f809a003ab0bc4772c2d5a0e0819682acb31204b2c48598ede2162a40c7592901508623b9420a81711e4a0552d9844a4b6296ac47725a94afe02392beb00b1bc407083229f33077c0f18f98af7f0d8cbdf5803838a4032b15c17f2c5552fe19f94bea983028c06143d387a653029aec2a326b96006217802f25415ffe14e82d906a5163614e8252871b06440a7838d071516262c480710b195ff608780c6aff71d5c31857f990e2235a2a4c76d02d514e629c85490e715fde37888deafeb0814a2157f38ab25fc44f0c9e10b155fc62ac84b7087d5fbe018816aa967094ca598254afdb024404583490dca0d4abf5c2870c2a088c11e56cf8122022c37886e306a1506608380e72d9e5062bf4c2b7062e5062bf3c64908b15f9625d81f901a55f8e37187152fc31a5426c57df8c4e095aa81c11d02fe0704a81424b8292053c015801d04964a82beec5590b215f6e0c28592afb30434bc957d7820e237abeac0ef012e12ecb7f97d3a4ce13a2be8c69d0d461372be7c5272d995f360879536af97129ca9657c98d221a7417657c78eda160a94ac2a525295f1605680ab0d495f0e29d9748af8319042658458af7f0d8401b5549844a5522b63c4112d8d5ef692b936d836600da99dc18926d921d643a8426a5171f4c99d430d861a041c945547b8b7e51eabddc48f09515ee619994672f6f4bec37e57b5865e1beabd9c7290e5e1e62bd8c60f0c1a1ccc39685792f5f11e422c57ad831e087abd5c0f110120fbc069475b8a9a152c3ad92aeaf531afc9704321900a206c067801102ad0c66190869d06315e9e3a487bc9f6b1b0c7da527ba59a1d5493d57a58baa032c7ac8fb30abe3eaabd1c18902d2145c2d957a1848e08c2bcfc90f2742187abcec60f0c1610c2adbc6a92b6d5e6e0829442af33063cbcbc1492a7e049c2dc579582165e4e04f92a0a6431cdc99057919f6648d425c922aaf1f0684413880eaf1b11ac20784b72e4955460b99550af175d2426a5789885a5d2420984d2909b039407184b505ee2132b2bd6570ccd554e22b970508b504c60989552af0f128c0e59785812e03bc05d42d385a61a92bc1c40f2e815e0625b9740aeff0234044821eaefb0104235933eaef711ec049577981365beabbbc77f0f164b3abbac1f12df55dce0879670aee311e42668456aedf4cfcbb6c8ad0b215dae4428074aed31dac3275767832a0ee2bb2c1d5043d5d8e99f9761906e0862bafc7830eee5692baec1b903ae0862badc1eb03410bd6241842c85d70bac34b82f4aeb31df439c555589065552babd57908855d560cb94cc90eb21d42c556eb88865bac21557538c9209e2b14d62904315d460df9744ae9f120c218574d88fa116a7bdc2531ef6095aba5c10b01855d262088477085954e607a84bb019e54e42ef574781f6128405d5745813202eab95c17b03c65caaba1c7712be55d06232843eae7f05d40eb937702b15cf61538092ae770a641dc573981de128425d952cae6f07fca655735812e5cce07780ceae6319dc35e8712ae5f56940b4572d88f6115ab95c11b2d995ca6094816aae4f0814b7657258aca10fab91c2a1228d5c862748897112621cc40284270026033ab8fc989130e024ab8ec1232a4955a60299568803b00740128092ae3708a41b457198036008c0495711ae2205221c5d2cf02910dee1c5837b0e715c5e25380baae2b004405d5713828e5c4696592ceae1f14ec216570d8eda1dac22d570b86f6095ab84c14b06fa0e3439c570789ea4e42b82c6e90ca15c0e2b7876b270956060bd9580ae030e1c95640a18142028c35256ff8976079c06755578906555ab7ec3090199586e14a961aadf712e406756f983d60bfc06656f781120244950802f08595bd60f5950cad5700f4b5556f3807a05fc23896aaaa8f048caa356f1812e128405e565b8d82596ab77c5d10ea61ef2b76c18d29955336021810b012513ae23580f50942025ca6684eaadd721c443e556187a65582b74c41508655b9e35e93a8899f133c26886a4861b0c3418986a48d0b157c0ac42c9823a0dbc09d42c185821a1416456e588fa1924944537984324de42c556e3806a095aa6cc03f02f2013c23a94d8adc305d408f81d726ee055ab6fc11d03825b760bf85212c5758ac09e552583265492b6dc281044608fab6cc2a7053e18b2b6bc5070b2e1d342a8554f82e6046c0f781c12a9d5b56a74813cada7220499f8007087d5b4638284fcad9f029c18680e6ad9b071c968c21925a204f294ac11525295b2e24384fcad930104236933ead8f11fc2a2842cad8b026c06656c3880a3beab60c2ed05e6043406156bf8546239ab5ec14d02920e240c9879aad770294982551581e25452b13d6892c4d5ae602a807706460d42b5bc0f11ad94a9e3638727254e1f6c3dd56b5ace2513ab59c6f71b995ac629e969cad5f21ec22040bf894203ec05f569782e6046c0ab5693ad2639442358e64a75f5a5c9d78de8ad5b060c0bd8d86ad574cfcb54c81502795a9e023804305e55a9607b96a38132)))) (q (q (ReplayFast.packedGroup 6 0x17a42fa84f509e2083494780c3302e49dcb4e845b1e1e00dc139981507b160b639f8b1918ca1aac2e187af121a2174a6e8c43121e23144458ca329fb4bfcc6b8bf8a787166c4c4c76d29f91a260e787d517420fa463241cfb0561f54355873f27860ad40e783cb0f520d7c486885d0d120754b02960331a2633c4ad4689856a0f2c39b85bb0926126434d835f319a4d2c1f48059142e4cc20e7d3c3056a1aac39f87a70a3206740d881b5036663742e187af121e2434488888b10a6231442e882f31be1d3ca39986331b2073c4c48689310a2eb24c4c989130e4c1437d86fd0caa137cc168bbb25fe2eb2c16c4930de2626c2698bad016e1b24ba4982d0581073e1f48213039e638605b8c6eb1bf6374c6683e90426518c62058dd95aa60e61f48b06a78760e40d896052786580ac6dc3e7142d0f1e1e583c706be0f72c66d8cd15a954f62d4953cb1b363645ae58638666618cc6cc3e917dd56d639495b49db706fc76d58d78da2138c37c97bb0caa10947cd8cc4b1ab1094bdd58d38de21362c68c9f12c062df2c67d4dd142d63365c794dd16f9632e236976e980b300c32b8c04b1931cac398879ab18f16fc2e18b24b18b123c34758c383d63eda96bd2d7076563061d483748ca7016402d8652b17f1a8c17758bd812209dac5dc72f29754dd69ba84e8b173089413b58b798aa138c62b51f7a3ee17a48f558b5819e4df410c58b3823a04eaa75d4eb02ad58a608e817b2c5162c601e80410a6162be36886fab1231814c4858ad810e59c2c55d2cf02991f9e42587e6b153124c2db582b8fb660aac53c4e32f75629609881b6b143124c994582b8faa60ac9c098a0b14722d42ef58a18fb63342c4fc0d5022d627630286d70d1d62563689894b1371bc424986a4b133445c0e29018b12f1bc42694efd9dfe127c77e42c590a60b12c4ac4e30df1624e1ec95b2b1231d8c47c588f90821f9ac46c6551f3560561b09814a3a31b9c3b786509f3b12042164f999f3a3e648e84f79a2863de40fc9062b02b0abcc0a44138c161b14a408413310d55ee159827304610bd6abd82f50c59622e0178033036d622620a82f4b10f520417a8f9aa39f473c2508f00b10b02dc35d82c4b107123c2584f0fa03e3c3c0e2911ca0a7441c85881ef20a5620635d868eb0ff0a8c1a44f73a0ba07e47b9587d9ede415c0fc911ea397072c88e4f9da3a2148429391ca9edb3dd482f81f922793d467b6908b03ce3d427b6c1e303be3e727a7cf4f1ed93e66807851f20253db6889905503f23db27a7cf992106079c7a7587b9f823fc40fc8f3ab0f33b7473e81f91d5961de0c8953eb0eb0ac41af83cd079151ce1e69472a65b1b449965873a20e414c0fc8f6ab0e34a0cc3853518b6a16dc39b86a30791430e1e5869d0d464d4277ad007218606fc77a5871a6620f22c37d4d5309161b605080c2b0d75b0404f82f28827104c3525859821a031ac2bc413086560f6c1e9857038e6162c34c6d30df5619e3b58650b0cb092401b586397b20ccc5ae5861882610b2c2fc075113613a2c2ec08b30b7023c10f5859b0ae070485858579fa606f47f0583da20a401c0dc90c2a31b4634c1e8c06acaf11ccb2b58558326052ac29c05b08a600dac28c7310e6e1f3c34d85ba9a47195c691584f86360c643789442b09b06340b4584ba4a26126088821eb08f0a941a9518d86660c9c61f5103a31a100c2029102b08b1bac13982312baa19428e8d1d1202a148c8e6518da31a101c887582b8fb660aac21c2f12b4652f2c20c05700aa0832c1fc11506a54c7698e86a30b6d60f61978be0a65f0f2c39c8131036a4cba9a5c31b26960c8ac1dcc9307d22f62c1cd835306f0fb41f48c1eb06b2dc41f38b8eb06760cc1f383e916dd60ce5c683ed183960c6191982f820e0d4ac15c7d515862b14b01982aa6674a0c999582d846618c2c15c7d530532f6c1f48c94a6531bc49945827856a0f2ac12c09f018956ee1af95bb024649fca8c8394ab770d7cadd8255011a0a7c0a48394b0471b0438b55b38e4a56cac10c18b02d1607ec0f83e507be31f2c0fccb918b30fac62c52cd856a4b32affc1b12bfd60760908168a6270c9438c43638e6e0d8c98957b58da65ed2c0dc5b50b6e145cc0cc499006d605e28a84970b6560561228230b0270c9c15482c2b0231f54a0e580f855a1b04352580d8b9a5e9ac05c02d055e5b02be7c79d0be21c629c1c4f92705546e306951aaf5705ecbe7487588da21d2b84c1e52f554b460bd92d0ada70644b8456b980f65ae2b00c2bb2c015b3602996d2aba305ecb6645358a6a5742c04c479085956a630695a8a82f016ca0b57dd88ce5f72be5c0ef2f9551ee39f947aaf731aacbdc57b58d565ed2b9fc11f2e7d5dd607a9774aa73026ca9c56f981365be2baec1752eb9567e07a959eab931d3cae4416181020582ac3c1752b0d52a609094a8ab971b6cae5555988fe55629a3c08f268d245e34989168a93062c2a457f188ce5fc2bedc4752fb54cee02b933a859305f4164577981ea5de2b7dc0f52df55bfe07a96fe8d0b05e434256f181ea5bc2b68c4872da1589e0219626ac9f1b04b27558382f6560aa96c0ef2a5956ae14595aaaa5f120ca97540f8ed6503abffc10d2ffd5f9e23e97e6afbf0a84bef555f890e557abe0c47d2f8149ee1e7927a8c4b0a84312570b853e) (q (ReplayFast.packedGroup 6 0x33243e58ccb0faa1f2461383e718bd660628485cb0b651f2ecc48c9d196a507c483925d0ee232f49818ca90926243c46286b70f96309c37880e12652542426f8cc70d9e1bf419294bd3301662e0709329251e13c422d5989b31249b465459898ee232f43af85d30db6327435b87c512321fa458999878b8a1eb2cc2c7df27fd660e159989a91ef0d5c3a388f6b3030ccc5fa47718ee2332c1f58c5e8f970ff462f47718ee21f2acbfc7d5266d0c2e14b822b061609d2cbec3f116314da61409368b2f7025c066597985ba5f62cbbc5ad0e7165d60b681670eda5692cb9c7490f7165c6240804900aa041c9ae596fa366402c29191a4b2db0fa45be596b8b96571c2fc9969831e4abacb3c367079560f606280c7304a6164a77802b010e051cc1e5965821a0d4a768ced103963f8a444c0b70d76222215dc0c5304a0aec1e459638056021c0a3547d856a51f2cb0c5cb2b8d657eb3b80030b1d142e2a6850b085d643e08d96aaac9f0d14b27555d85025572c84c73532111eae39f87aaa39707148e5550989e65422bf2c0f52fc95dd604d9774aa7307cca9c56f981e65be2acfc4652b3d058603c8160a9731d0ca5c59078eba643aa0fc73f320d4fde3a193f68fa31f44a0f570b84525c2aac5c0512b152136143884cb2bb63b4083820ca7d34fa489e8ff103963b72a0fc5cd26b21ee499c8725283d4d66348869526b21f1a327c76f0c9d2bcecae85c10b7e2bcacaecaeb0b86311a66eccdd0b8616fc58f4cdd9682170466e594f811e653acadc22b04f9656636194fcb2af02dc78a59558a3e40a2a37c50f092649dc22a85e328dd654ec1280c50932498aca8c0e1251d653e04384fcb28b026cca25529823654a2996c6ad2659653656f83d315e9652e9cd87aeb2930abc13a5947882210bab1cc6c10dca58e2ca2c1eb1055631636786f8a92f1b8ca4b567782f259da2d1c54f0aa6168c21747bd8d6e63123aac7550f79650e2c285fab28312042a9588fb11e08f2c9fc05702c64e0a1e9c6c707a54a1e05b86bb250d64f62be993b8ee64b52aaec2232aba08faa20c5b50b6e1ca4a20593989e617f2c9bc2ad06390b6e34a869b0e250b2e16582db0d490d76304835d0fed64d639b8230abc70ac4af154b58ba62c2a229c50f0ee652d42298578b2070aa41949884a66f640c99b54dd8eb25372c99c0b71e0d52d630694b4b263107cbdd5339a6721ee2c97c6ab0f5d64b615192c4b257113c20e54e3a9c62432229c36106c6114c94654b58a1e52d2b27c29f2f92593ac94c031036d519624786f928ca12fac93d5a502dd649618c829b28a1648e0c5816ab2434a7c18d47a58f4a0aacc40c48f3101647e0ce81a4b23b027cba55313816e109435a93a11116214c9fb84b3310a195426f9312b2375f140db55d78f46181436a95d68fdb1b7424787ecb233038410642f18d3a0bc2c8bc1393225645636082eeb227243444f852cb033605cc0c85b2b2231b04178590f8daa18fac86c4330915642e08280e4b2131c9c30592bf0725641e2df942cb20b615cb7485bab2071a6c9315901816e3be2c7fc1b1034953eea7d85dab1fb609477054dda9fa53721bfc37f0e7163ee0dc901cb1f35ff4b11581d830e6072c7bc0b72cea609475258f581c20c62c79d5d3086a11fc38858f1a07e4914291921ab0870ab4360833f30851eae2e187aaa00f401c7f758ef827240fac76c20d04120294073532b8dca4caac75d1f531d347742919024817b025c07780bcb01f1b94c0758e788fa15eac72c2970691638ebe298a4b1bf0d7c86155678116559ac6cd141207e071479958d7a3fa3e7c0fc908c87630ec41e550c38362430ac68c3bf0d49628e23f8434a00f101c8035869880e46c2a75c11b02e653aa327c6e70c9d61961979868b057120421a56298ee252ea369c32f0da61bf2a7ec049008e18caa6ed86505e9073e3ef81cea8cf126406251179da644642509116922706e4b14414b8322052a162c6b928ce0c9c15482c5121d218643089128a231024864413380b61444b168132a3ef0aa4193988486eb028406241cf839e1f541ba8c3f999e1a1e1ef8c9289531a7c39c442388ea5dba1bad82b039e1f545a78ce10b861cfc3d5890d10ba324ca6e8c51121e214cc1d81b106e90ec615883dc86eb0d7cc3a9827180e30fc8c682a9310a2d3a0e7c1cf07be1f5463781cf07c260ac3ea873f0d561ea41ba83df0d0e53f448788c5091e1aac63a8c1f01c21bc4c6886fd2f720c94a5e8bee86eb073c3ea8375075f0f7c6374375839e635ca7e87d5305616fc1ef83bb0f4e0f5c355873f0f52243c1f081d5121a2174462888b160e310460f8a19142a04e41ac98d106ea12bc25491f7075e0ec420180b508461f9499698a2b1af60ac0e794fd0faa631c1ef982b0d561cfc3d4890f07c2222c60f98cd18de634425784a9016e107c212982db05a2fbac68c4df09c6628463a436386c20d8ac66c3df160d618ebdf8738b05b520464554fd839e1f54a7e83df171d53f61f181ce8d131cfc3d085013121073e34487d5039e60ac355873f18ca26f46168b190b861ebc487890d1116231442e94dd188660b465194fd195e124cc5085e90b6d60b60e787d530561cfc3d38a2b145e1a244de8c2d1632319435585c30f5e243442e94dd188614640d781ab305a32bc24998a101c2) (ReplayFast.packedGroup 6 0x59b6b368dbc9a47348c68f59dd95be08e45a440dd81ba1362ca5d94b0c31676e6968d9f0942366a62fc8eb0fd223b445e87330e4e1cf4a3a86190b7a317aceac60b0c1a674e04580890d016396306860f31c9672e1998c00b3570a5c1a94c058c161834602599b89025e72cb5c6f71c2d64ce396869f0e661c9c3cb879b0bca16cac7bc72d0e4e16943cd56a1ad42371ac1dc60b0c220b5cc0dc29d04a938467088e70ad673754b598dc0afc31cb43938796af8f1ccc305860f0e4e12042a78432ae471e642449422ad7704a4b5d55f789121a02af0c1cf2c95534e2cd94d2a9fb314c5a881391a15538e34b869d0e25536ea6d90bd03863b82a6dc1bd03923b32987d30f1fea0724755530f838e4c3aa68c11130fd4d7e242935ea90f4d349839906a61f072c7705169a47649348db916924363ccc7dc924b09761bdc15f84eaa4f704e411c8ffe87630ec41e252698d225f82929c6c50cda550a913c327066627327dad4e30f5d3ec62cb87949dd70f7c5f74d15870e0ee2687c67d0cfe024a67cd141038a06ec81f953f21d9336e3928729151d314691c8fb7097248b2626cfb1097a489a5e3d23d246212e47de4b5b80b6015c28797c68ddb124c3764abf891e572a3b7c6e70ede194a55cc47b090a134a4bed817251a606a430c6712ed11efe43083768a07011cb9144e588f627942b8803308ad0d567758eff05770a6413a4039abd6140c01c84e506aa0aec68a8ab71572175cb018bd6857725f462881b10a0a2f1c55f942b24da173462687290e6e14547da87bf08661b1c15d8cdb0bae2d6cc998bcc99b717049348d0e98a317349a8497d8b9a1f6c4be4c4d8a0a49b4626497d879e51b4a2081b12cea25f455f8bc724a6313668085d7177d2f1e56885d7167d2afe5d485d719b525f65bc85d718990d562728d251a2e2d3cce98bd90baa0d5467c8d090b9a50ac3948ce1039e60349ef94d1079e3474603929918a113962728d250e921db455d8abf0a1e17340d292590d3e521a272c50f12fa65842e5926d0b2a06c41d6874f09c90eb6cc0869f0d461a542ca85cb32c2143c1d64bb78d8a091cc05497d976e25f455b8bc692fb173493d98ff034a49645bc898112fa2b445d48bbf262204e42e0961507a263dc5ad4bc797ae2ae49874bb783aa53ca547c05700b6160a01cc0392bd62a3a54ec6e908b52a3ec1d895187d6167a282c5050bae174c5db4505978e176467644e58a9e152c1af95f72952672a1d6d96b0a9e15343ab99aa86ab17549368cf8807357ac0ea99d50a0606c498e96052c0616f401c89230a0a2a3c96f92652bc21a545228a5f0e560d541af94fd0d6e1eb44f68a0b153a243c48687410b964e84445889f10ba254453d94b931aa04e4a6d8425046e138427283ad2ede14ca282c1b12c0a580c2ab850524e61cdc97a83ef139950e6a1c80ce8a0b2a3c2e98a5e8a0757ac667823587d6318205ac139295a244441781d1016602d40e6890d113e243c9d0873f0d6e1094ccd94b928ba14cc1468475046a140c282818326ad65ae2ca805f255e65ac2bd8087098d66ae2ca81a50a1e570c0478477255e66ac2a74c2987de30a2cecc5c1084a669acebc7db27bd61463b495f2abcb4c143a787390a2a1424af28036a18706c4c2890c2b3ab333c5ec99d3957e2aecb0159d18ab2157c85658b5838a025cc5a59cf8186031c36080a0b39b128ca96c4bb2a594b260bc882a898f11e496484fd098e1a92bbdc3a104d147be02d977aa3b3476480f852323dd672e96a857ab39313c42fc59c78b86492a376c6ed09b9618e23c845aa5d31d8c97454dd8e9e1a7c24c9862895312a42dd53178a2a145c284869529b91a0e08383508967180c3589317278912ae259868309556656a0f939b29716546ca899953009671635587a8b3870a8412a59c186ca0ae41e552e98dae4ba2cdfc497083966f63a3813906ed52b62e286b7295966ee04f8036b373641c44784c4b36f0824052820cb36b1d3c0238045072d537624c94dcb367407429391d6b36301449b458e588fa1162a5fc6c1297d4fdecd893f6b133469430a9152af37041c18798e4a8f70804bcd4c1387fe304a783d8991e0d5096212941f284a51eacd8d39b283d2da65b483fd17090cb6196933eb35f0fc41f58ac698330ffc60c59ad889e134acd5c7290e4a15e2a84c4932a114c4e2df94492626243acd4c10d2a6d669e05b8f16b34b1c949455933884a64cacd1c7290e4a160accec6a90b7e1094cce941eb343195c4814b9b973650b2ccfc11509f9667698098a6b33716fcca593f6b33362842f49274b32f073c3e35995886e0974c8359938bda3cd2cc8c90f118a5ed2cc7c5a50e9a1e62cc3c08f011a1a043ce573d8cee1c62a1fc2110bf54d56052943e99971b3c2eb875f0f89331e2698cbd88f6116a65ac32f265932a605281b6993b1db43cd4c5f883e152a315c6bd0cee5cc49ff862b0e224d543cb4bf582220d4a5cdd2fb0da52c4e35b99868ee31dc45cd83e918bd1f2e243973c8ee31f2c5898cb50ee250cc65447718f961dc43e88cca8ee31dc465e87cb162632d4bd48cc7260624744628c9d184e2fd4363998d8fb64b82589cc9d0f961f6c5894cc189266542589c7cb0b9a605c28c93df1626330421999898b8250f2929c1390b8240fa664c69524a5309e199932c8f97))) (q (ReplayFast.packedGroup 6 0x1c9c2a787bb02864c1404a80d105e60d4c71f8e391bbe38146a08e3109460afc37b94ce81a338b46f980d11c61349630586930c1e4b842194d23b3365022690c477257530166028dca9a2b182c307969e9a0f341c23a84731cbd341ea838e6c9a0b182c3079650980b36fc31b8dd48817102cb2083851c85102e3ef9687042a102c6bd979c8817085420587912d0e08cc19581cf180a11dc23f86990d3e134c682964b19ce396c25b8e749a0b107c399860b0e4e153c2de8ab31a3a33d42718cde980b085423f9641070a38c2205c29f0f2218443058255254e5a1c10a832b0d321a7c399860f0e4e073c685854f0bd210bc671847709a61f7c67d8d2509c6102c7324ab38d621cf4bcf9474950b11bc23a8e4a8f77064468a44d78c1a1844b104215842a1f7c26b47658abe5dba26bc4d706561a4c10a86990e2660ec388811505461cb4abb860b2812066468d8aa48c37350c6a485231a55135e10a87df09ae0caca0444d7842a0cac34c86930f22135c242871089af066426b821506561a64349860d0c22183c39387910e221c4c3dd82a3022a09e400e971925ca00dc8f78ab31bfe18dc72e4617835a609a26bc32b042a1f7c73c44218e5a1c9c9f84215842a59041c487330f3e108410a9641070a57847214421842a59041c2861a8817182c3068d2284c30a8cc1f4215842a135c399872704c21e442058d210a9617a42f68617180a0ccc21046178d421a4c3068611057a0bb417982a32b46043413c8d6506a238d46ef8e311b8e37cc07a82f703064daa210c60b1bbe38a4702861530b267cc66f440b89ae5784130c21509ae0cac305860d1ca2108430b8ded1a0a2a146838c7d0d521b343b28e3f042e362c2058d0b0f224f14736890f08da05fc46988c50b264c2437c86fb115a098419b977c88170cac71f860d1a0e1b343058d050d522a0c54383a7254e1ed4ce59631081537b619584d71c7e348639986a10d2634843da879f03220e1c68a83dd01120a8cb5a82ee9a431ccc39387910a95185e26b832b1ca210846f482150e66182c3938b4916761aa430b861b1a424a9c3da99dd0aa60e1c57a4d21960e0e9c399872716a21e443cf854b026a0e1c2de8af506ae3ed230dc32b1c7d10861958e3f0a32085c6c585230f2239b210bc3872c9908563058d1d157a183469084d72d2a0cac3998727039e3424210865b0cb21e442a585ed0c362d3c10a8217267e22b42c98e4b0c2a379a210c4d7039e0cac7288d091926183469087650c16347455e87330e4e1f6c3c88d251cda152c23685bd0bd217b4a3a8e650c3639d4670890f030603fc21088d30b265fcc456863d04c25df268dce791ca618546f544d789ae183430882a304f20cac39687350c161c9ca0485a70b36505c73c8e531bd637fc72e86370c2a346a30dd66d1ba9135e195872d0d321a8430586930c1a183c73c8e531bd6385c30a8aa31a3a346c37b8333065e50247338c0318760664abb8ec7256237fc18e86372cde39720d6c1a9035a4c12068cddf0d421a4c06395a3057a0bb46b294f706a203d425c883b05ee2014068432b8f1e390c153832b2c4a0ee4305860d28ae121cb2499d526861e3c3c98733070e1e7c26b88d933e1135e195964933aa0a9cb12934307720e1c1c2836b0f1e182c3069457090e11843c9861104f237ac26b8e671c2e5a340808e6f1bfe36340bf83333361135e195964933aa0a9cb1293430f261e3c399879f2cbe3422196cd8d1cc236ea195c78f0f260cacb3e832d0e5a1a6434f87330c1a015c02a805b1566135c2bf8a6b269e2a4a196c78f0c1a184415382791bfe0cb46f6860b0c220cac6fd833f0c1a0a9c13c878f340219f43c9860f1af65d3cb2f8655150630046828c7d1a1e186c1db8c4a9bf737b433e878f0f26182c3078d7b2e9e67ea6f6c32b2cfa19f43c78793054e1cb43938045272a17fa196c32b2cfa1e3c3c9832d022217fa6bdc7330c16183c6f6432d8c1a19f415387330c16183c962832d1af637b6217879e9af7341c1318c7c865b1e3c3c9860b0c1e1464ba7965e865719f43c787930c1a184415382790d321ccc30586930c1e1c5c9de84fb085e6394d019a05258a1e7c195832d1af6098ccfc4d7b8c16183c33e878f0d3210bc39982a70d261c5c27d860d0c2209e43c993bd31ca680cd0292c50f3e597c683432d8c16183c33e878f0d3210bc39982a70d261c5c27d860d0c2209e43c993bd31ca680cd0292c50f3e67ea195d68d1bf637b46fa8df71af611b4029817f0a4630e42c9832b065a22b2d02c60d00ae286c55989db2cce098c5498dfb1b26157c6fb4a2b87be28aad01c699054e1a84306861104f20c6ad00c6990d421a4c1a1831d02121c5ab3ec60b0c1a121cb3e59ff85fa385acfecc1f07d22dc297ec6a10e6a184430789d7183e276c1ef8c2d25fa0f2acfac78f054e1cb4305860d0e4e515c9ca99f4b3f7597c61c59f9acbe31f29e8d3d133ef07140dd8d76b037182c308981ab3eb1a6434987150f1e1c5acf9cd411c52128471859f19cce354472999f12cbf597c6c659f18942335acf7cd311b820afc6de59ed85fe36facf5c29b04ed4f469e88d78b3d3020c03f8348b3cf073c6854e019c02376c15f8d3cb3cb21ec21f4e219bde18dc71059e38c1a183c2b8845aaa030a4ca8059e18a7e666acefc189043d) (q (ReplayFast.packedGroup 6 0x372200ec72d0d3200743e780d0803b394c151818b1bea0144423803d0c1a1e3c7008e5107721e441438e4b02fe1fbc0768e231c921c3c1308351003a51cc723863704d60fdc3b8401d8d4218343078479003a1164c0281669c4703fc07d80f51b92350c6b382032545388607f82189c3b155c306860f0aba15947258cbd1c8d384e0fc8e4e9c0b014414387ee9b731e3c7294c5f9ace075462f997b2ab604ea431cd811c5a37d439a860d0e4e0e9c431839504c637841cb836f15dd1c2e729870b074e1cb43938e048e17044443182f7054a394c385835090c7394c4318181030a37242f98e4a90c7218c1ce8db9050a014430586111c2653d4a8e8d4306d600ec96b4e1380a23784b4a822328a536e6305860d08c2394c6dc8e512d2617bc5424e018c1618342308dff1b7239426ffc461150a11a46f7d9e31c8d0e5639a872730760e54a8e4863850a37bc6f082231bf6381c4318845073a09926fdc0fd020237247248de98bea394a431c8631bde378403482851bd237246fd8d6701de350c6ff961900560e741d9836b06de584c6c04dff85ba38a26fdc83b1bde378411186a10e6a01546fd82bd254e53dcad5836b1b0238a460783cb07ad37ee02a88631bde378403482850d421cd41ce83b31c520dac1b78d81181e0f2c1ea4def9b2e381c07980f91ace350c71482e329c937a607880f71bbf38a46b38d43018302740604db9854a1c2c3404d97b07638a26cac0970c1a183cb7f97331c9212d425e97af1c8d35eea0b8e469acb0a141d082649abf10246e44c5f8d321a8462f8d23864638b418f4c5f9ace261c04b80ef03aa317c4048849002a1834308827d1bea348c6cd811f02360e946d78d8104ca0a141408e1f11b63782691cd67130e046405880571a4636bca09811d008a3602691c0570e5a1a643e780d1278e06b41f28c1187d630424c3c60d0c220bdc184898698bf183430880cd2dfa0bdc4c3c27d1be90cae07880fd1abd034606887bb1c01034634c86a11a460caccfe83231aca317c10a80d10e6a0fa45f0898716fa0f2c1d496bb1b2e0e946f74d658d321a8402a805906450cae10a8d6518be0cac06883df18860ea41eb8e1c9acb348c97e81d518be0cac10a80d10d421cd430586930c1a0f0c30b8e13010a0124023804313e20f741d493b705de5914a118e229a470f9c10a4c5f842a0f9c62f92fd33f9317e34c86a10c1a317c94f831b303651cc10a83df1a45317e0688735042a1a643508727072e317ca3983df145e348c18f8c0f2c69348e3058cc50656334439e86b10c1a1dc4192833f199e195c36686fb25f6671262fc0d10e6a1c9c1cb839306561a643508c5f00b238b418f8c0f07960f6262fc0d10e6a1c9c1cb839306561a64350831b0646015462f4be187d226ce1ef8ba086570cac10a8d23073a100c6ff8e2d1c2d0cae953821501a2182c3068d7b1b720cac1e78771198a2fe41f483e7174230b44d98be13076362a5f0c6a10c1a2f847168cf1300a388c71092d52c892f8634c86a11bf60c7a4d9cd7b254e36e419583cf042a0f9c61683e917421a643508403080a0e7c3ec8d65063e36541018dc086574a9c195821507ce2f82195cd7b042a034439a832b1bbe310c30b996c86571844953860b04b235ec6f486a10e6a0f2c10a80d107d2384c19589b316ba26c40d64e138c162a8c30b8bd09bd30854068860b198a0cac5fc4db9842a034435087350c1618441e18cc517f20f9c6168db904b20cac6214db98d321a8439a872732120e4cc0d831a9af70f7c10a4c938e5a1c9c3cb87990326343a10ac2151c01317e60793ad07b108563058c8b1af632543588215064a183464786551b721c2c3c68c930d9a1bec0e78c5f18f936e66bd86990d4208547169361183e0c8c50d860b1916034439a87271cea0cfc5f7981b1bd6390c11c8c4107b20e5c60783ca9af708549538d7b19e208549538bef0d321a847169361183e0c8c58394e531c235426bdcd7b042a4a9cc0d8bef0d321a847169361183e0c8c50d860b1916034439a87271bd208e473c8e3f18821ed41cb8e71160e53946078d4f038636e26bdc60d191e182c64580d10e5a1c9c32a865719261f643cb4215a6d603447098d7b0429384e71184031c254dae34c86a10f760c6c9b08c1e842b1834308936b04fa085460f536b81a21cb434c86a10e4e0c6c3dd8796a6c3285c50d86a10e6a26f41f683cb035a2e3a9a7d62f2c694c262e18c7c99e31c2c6784ec78b8a31ba73ac0d11cb71cb4305860d0e4e5c8c3cb4e2d8c1a1844712c29704f1185e30b80590d321a849b086169c0b17cc3cd4e0181a264ca6fdd4e51c01185e39a86169af7195406887df1af537b6cf0879a9bbf66d44f84ddb820a5eb26c5c6a10d321834c904d7bb1ee5782607c0450c22183c0528123006d2f865f0860b1876034430882590656303a6b2d2a701a21cb467887db284d348e06887db1c4933c6cea98468f771834308829b04f10cae1d482391bb50856cff8dfe81a30cac10a80d11a461694a0440d18656085439687330c160344ccd979d2c2e11fc3ef95e11cda396c73287bb0af239d42ac84b719e11eee34c869f09a5034610a860b0c1e0344217840b811e02441dc40d1876a1f7c3c885cb042a182c307842f08ee11fc230808b00fa0dac205804909ae0cac39986a10d26) (ReplayFast.packedGroup 6 0x3472488c7007a085400e8e1f02fa002c6b3804d0fde1ff4120881500ae04d434c86a10c161a4c308860f008e0e5470388e106d604ec08c8011023a00dc6d7809f1a8602e415e99c3257e394438a8df5063a1bdc17f8ae291c3007409a83951c0e013470f817d007a182c308839b2cc609646fa8e51057a5952005c00d1c92231c1208815042a015c00e8e1f02fa00f4305861111c2381c0058de1008e5aec6d7811d02760dac1cd966304b238a46fa8e51057a0b8c7028d430ffa317a005c241102a2384703800d1c92231c10a8057003a387c0be803d06de0b2409d8daf00160054b5d87ef008620f46a182bf0475238602b801d1c3e05f409a83951bc20dbc164813b1b5e046470096ba918f007470f80ed020203d407d80ff1c0e359c6a18dc90e1602741018df5061e038a120c00d1bbe090232cc297061e2382120c03d001a392410a801d1c3e05f499f80511bea007470f860b04820e6c6f0836f125d090609a87350c1a1c9c94f8396842b118423884651bde392a006c01d026a1cd4393800d072e0e547038e1f0812231a006c00d150a3722006c01d1c3e00343858e2d1be900366bd8de1130e36bc08e801d1c3e05f456b813b102a2004703800d1a860afc62f400daffa381c6bd8de1130e36bc08e801d1c3e05f456b813b102a20fc40882150c1a0af412094f72b5637d40068aef0cb21eec7284659803a387c0be803d0cb237ec3f74d7b930e36bc08e801d1c3e05f456b813b102a200409a860b0c220e5412c8e07057a317c6a182e31c51317e04c80f901712b5e4c38daf003a387c10a817d026a00f439687330e6a182c30686110c1e1c9c1b78de11c52011c1ca82572cc64f9c12c839b05c6381c0488e51057a37d46a180f900a25a8c3ff87f32ad237fc723966f2829261e00e8e1f150a37244c3836b06de3784b3185f52fc1261e00e81350e6a1c9c4c383972f9a387c56b886315cd2b5e6f08d430d421a4c70382ef057e2b5a4c3ca851b925f346a18d7b003a387c0be8de91ace384c4c38c5e9c2737a46b3801d150a372470f8e751b36384c1cf94ea9ceb044ccef4de9803a011c70f817d00aa5aec7278d9b1c3a07eca944d7b803a387c07c80ef1c0e359c38582011bea0c3cb044a85803a101470f42158c16183413f8293051e3944703870d090e1a0200ec01d1c0e085496b426b896a10fa10acde90429007610a801d04d6231e6f48dc884d709ac10a81c52f9a350a00ec26b003a350c210d9791c51007610a801d0ffa2a144638d67012e108405c48c7918e09ac00e881100aa02946bd8dc902f604ec08c811b260a366c700c081040a059a6bdc19504026122542c8c7042a0454135801d10221cb4399806901ee03bc09d8dc91ace046408d8195040202946cd80e502d217c42668578918f085408a826b150a03dc0778dc9118e359a542c01d0ffa35ec05c80111cea0dacb208de1042a59f4728828d25fa392c542940902fe5aac29085e91c9935ee10a8421857a35ea135c26b1c02372400e8daf0842350c0df811d042a204409d817f0be2392a135c01d0ffa36bc2108d43037e09ac9b18e0684d703e413596a2a6c738046e4836b26c30654a2a4e019b5e10846a18215003a1ff4b5282bd04d6381c6bdc2a3022a0d4c3878e52884336bc08e92fd042a00744088e011b9259fc0bd813b06d659046f08d7b08420a241468e072cfa39426bdc2150c1a183c230806d26c21e4c7288dff08d2366c6bd8e471042116440584b5099a5bd46b35361821e010c7258a851836119c728818b1c8e0a9c8a352fd80a24bf2700c215003a20442f885eb1c96540c7264421842a36bc08e801d10223724b3f817b02760dac7148e011c0e0a8cb3e88d90e1e108297ec4d71be9380601e8dc902f603f43f988351b5e59fc72781dd0431085610a8e071c024b5e2038dc89ceb1e447294e018d3e1ccc6cb85b29b7307040e58daf2a6e350a6cbc5ed1ca50d2608292a884d7182c30882bd057e54646f04215842a3724088826b1ace0d246a180970546007426b8ddf0ffa1a643508693064653441a882bd0172072c72685ed1b721c4210ac26b1ace0d246a184d71bea377c0288215007a05ec6cb81c51bc20a043f9883503ca08621a4c26b1ace0a8c26b8df51bbe014410a803d0c161844a7a810d1bc20a0471482dd32f20d246d782f7013653bc6e4817b03b21fcc40480cc84d709ac01e84d71bea377c73a8de1050208540288e011b9205ec3f988351a86071472781e9043139d6b2083851c51380608382a3003a20f426b8df51bbe08546f08223050238041a48e23007a080410180db1b5e366c08e81731ce30e94ac54e23832a6122700cdf51bc20a04111819505460af49b1823a9bbf392408080f501f6377c703426b818238a200ec4d71bea00746cd881d04d6046c0b983a502b535ee6cd860d0c1e118410a8c1b0f2639442348e4708b2116c26685571c9e359c0fc88fa9837118439687350c1a1c9c72584672cce35ea10ac2151c9109ae70e8e4e842b11c4b4987931c9500766fa801d130e0bf46b38e07020e0a8c17b83e707de0d443eb8214803b1cb434c86a10d260074703831b04d639247298e010f9e36e4068871507d6306a700c6f70f1e3942135ce531bea0074703828300a200f43c78e511bfe38043f780fd04d538060bd826b8bea))))) (q (q (q (ReplayFast.packedGroup 6 0x11e468a927733c617a4a044d21899a3456306860f2f5d303e2438c0e9a0b34140ac4d07881e10fa682c821110210fa195c0fd01fe0cac6bd96991c1510863c6963c8017002c68a84209a03119499f486388d24cfa210c00b0c16183cae7842089af351c0e28d848843108443182871912135c6fe84d7275e60ec6f94863884232244319641070a38fa431c4d7275d108600594a70c16183cb47800b0c16183c6928d011b0e1084b568c891a42306c0058d051cbe03fc6838db91b6a35dc4318d489aef3404210800b1a0a341cb568d871cbe03fc6448d21183600f43f788111cda395cab48835038a561cac182191b4204646abc1d528b13406644800b1a0a341c69084210c16183c2198dbd1a02306c0c18519074e370c3fa4d01a94e002c6828d0719123484307860b086614642a28dbd1a0210bc047808b183610840c188632b46030c01580951aee00f46dc87f30b1e36c46ab88090aae157cb7d8d8f03aa05a26bbc1831b0635dc6a98d9b1b7e2022680cc1b0842060c0058d051a02361401e858e9b9306ecba24dc3807a00fc01d8d3d1a55306e26b8c1a9b7f22ac2c94d01801634146808e549b7306e46dc4dbd8016341421080ed15ba3efcb484d219a42002a6dcc11d2d5536be15393429a7b34ccb438d3c9a0315647314cff96622cd421e8b2699fb1cb4305860d0e4e33fc67e86570f2a1f7c6804d9d88e213a49b3858a9b370764bbc4d9783ae1ed26bdc0fd01ee34e260dc05300a237da56ec0ff2d6d10866bd842115af1a7c39985ed0b651ed608f96768843002c6bd84211ab2182c30795cf1a0a1ed430799e10c165a3c2fc47b59baa37342398d792b4634c407d87b515ae05f40bf8dc332e2373a56bcad71b7a19646df822300a23754146803f0092182c30787ef10222b746d48d252a752b7632c8dbf020e0154308860f014a5aec01b8d91023239c23dacdcd2b4634c407d8d791baa11cc56b8dbd051a00fc02a80490e5a1a6435086930c1a18443938dc12d661c54cf782ef13522b74b5d8d9102e60ce417b8c1b039637446e396590f6a1e6c1ee836b076a4da413b8dbe9837182c3078d2518352b7669893d115b92b5e6cd8ad71b2e1cb43938dec9b37365c39687272cb21e6a6cbd641070a371a6cac2a7258935ee0058d151af5360626692d49af7002c95d84832811359e1fb80d09abf05cca944d439a8a12f46a64d278d321a7c26c4d258a3210ca644c72d0e4e1e6a62fc113043d306e0b9990e905715944154c0f8c161834386942295df1514c034ae38a0214c256bc7330c16183c3938433085e12042a74a858dea1a024c3c10b2f59196e0858197043d186673c996b1ccd1086b1a84210cb6002c305860f0c325f1c21746198192002c34c869f0c1a341426c92d50c32007600e8e630972396230cc00b2cb2183496a87330e5a15e443288e10c3124be39e86b13295186600596590b7a17b4692861891c358ec463c8c70ab215746ce48c79cae15946d0486583125cda30cc60b19d233bc358873d0f5e243c9d086190caa502232dc421009a0324005872d0d321a7c399860b0c1a374c6bc803d1a0a13646e692d501ea12ec6e592b9294e16f4b2c8dcf0af205fc2ac8ce919d617fc6e387b519de1ac439e9475121e4e8430c86570cb64d92431c60b0c1e1c2e04f9495018515fe02b8129125d1086005812308421514a534421af3a097e0478148842b1a7c39992e2803b12ec25e8e5480171a7c399800b0b650056a9580b8801b531c0d0400b842a002c6c0872d0c16183430796371b5e5c74725800d08c211c423a84671c92394472385e918361164b4e84f328ae663a006c00d08423922006c00b1b0258dc6d7971d1c9609046b38123003a137c7278015001a097c6cd80572d3a58bc28c8d430b164dfc6ca425f801636041208d671c9e12ec006869909be1a7c26c8e4b02460054078872d0e66183430781510afa117c52a8e472fba01343068611114e22b4402881b267e05740ac827f002209e4066825f1be910862f48e52803b002c00e8d80872b1cb4399830180ae016c2bf4259839205d410c424180aa303a06ec60d0c1e618a00ec1750306366cb588e4a802b393c0058d81008a1a6434f860d0c1e155c70e85591b36391c02b981d08be0374982400d8016360402281e303ce366c6b380572d75002e00e8e1f002a381c6af82411a86042c006800b1b2e36e47264241801a002c0e58e4d038a08566cb8dc8802b0034005801d1c3e183430880151a86071410a8dc8802b007470f860d0c22005410ac70b1c4a37d200ac00d00161084b3f400d803a387c09a828f0516381c1ca8de08017003400e8e1f02fa002c6cd811b042a350c120813b1bbe0052120c01d1c3e182c308836b06de378471482e304b108560058d9b0236013c0068e49003a387c0be8135007a349c34c860b0d26184407d801502760dac1b78de1072a0e6cb3182591c0e37d472896930e2a0af495383a10dee4a9464483391922126c18082f90965005608d804f1c92007470f817d007a1834307880f102a206c99f84612d261194723845b0aae056c1d087bb1be9002e0068e49003a387c0be8135007a015c10a824110ca2054463800b1ace01343f7883d11c237841b782c9027636bc08c8015047624bc6a182bf1c0e218c1d9492f8c22183c02199ba91c3) (ReplayFast.packedGroup 6 0x192e4ec805120e6029c36086c50c9a42ac2608ebb0b42128452344c1862a029c0268f5900a241cc4ec9683099a427432582e70d821b14835864d215616842608a9e8c9b0a6c23e86490d01192e02694e51eb1133e23c8477213a12848494315809a3d640289073061e41ec18a804d1eb20414053805120e60c3c83d86950806420c85692a90bda08042db44c18c2a1136849831788ee651a18ac40720c1029e0268f5900a241cc4ec8da5014e022c0838109213a113418a831701aa036435296e5251242ac38a88590b42167c55e83ff12fd11360268f59014e042484e81031d76041c83d808900a241cc4ec827504f65524115864b0c9241ac17790ab0e2a0afc2d089a8814f01347ac805120e627646d2844d014e133c11584c104e9168634186f720f513064ec805120e6130432490ab009a3d6422680a70c9a1344266909d052e41ec38a86f7139e28341fe95f3157913064ec805120e611340268f59014e3694cad84ce814f039c017802d014e02a496098bd08b111360268f5900a241cc4ec804b1b4a0c5418783172fd2133c83d86a501ca1234b7284172156321c22687150e26137c23c940b08ae1934138827310b2130449285ef29f113064ec84c113fa24841fb98531556287a260c04d0096014c26086db112224743e28761123e024c2d094f8889b276420b848d0096248c5308c93089a49541398859141a00dc55e83f714462aae0d48367304d1136026805100a61134b148aab157a1b5ccdc4c939246105c025928908ae1934138827310b2024ca7c9853141a2af40cb83f7041206a45114c87809a3d644ec86f50dee301484e46838dea0144839804d1eb20c3c14b8682980b11e4588c4cd09f92ba601d804d2ce52b760f896c495334b6ca5e82748f9f0fc41f18c2c8c370234048954b0291150629b85410e71160e3a78ae90e4a1d243a6874b07ae2c5c5868b110c362c54ab2890f11a61c3c58c81cf26e251a42c18b0b0ee26684587470f87d62bda30dc61b161613cccd28b190fbe1d3458691fd0b062c3c2eb8ac90cb30fbcc5095c48b071d3c39487250b05186e3a58b110e9e1d2458b99a516324f14483925d0fbe1d3458687290e4a4c0c58785838b3615e42be91f524be017cc7445518aa2483425c92028aa312f425d920084d709ac076869f0e66594a195c00b083e597a135c26b01f203bc07d80c10016183419585830aa217c406e85e31b2235646e08dcb1ba2374c60786590aca129c6028cd88aa303ec06085508b07154439687330be2356469085828aa337342f98e6686571cb4399857d04d603e407780c10016107c39987270aa20cac387861b1b2217ac47087cf1b451c3e005860d1b9e35bc70785eb181e19644708e692a0a129c66c461b81f203bc060806900da002c305860d0c3635646e08dcb181e1964207855f180a110c66c8d0d10f61094453858a8c37002c20f87330e4e17d42f588e10a961c3c739432b8aa209ac07780fb01821a6434f8dcd1b3e35b472f832b1cc6134c30d47cf8a961c3e253851f19a9186e03680ed0c36510c6d9455184d603bc07d80c100da002c20f87330c1a183c39380dd2e9a37346cf8d6d1cbe3994731855d0656186c6d982410aa236142918cfc86571a7c39982010b7509ae060800b0e5a1ccc6988d2d04d635146a6832b1a8e03d40808d291a72196469a83a51aa217cc2f68d490afa352c2ae849f18d10cae2f8832a8c371574005860b023e07bcb3b8bc5084a2e9a195d66701b909ae696872d0e6610dc1958d4d0b061594695811b0016103c21b80c11a62107c13581d51a0a12dc6a18d471a5217c42f582010c36352caa78d2e84d70304698869f0e6609ac2f385b284d71594005840f00d201b4076841f0e661c9c30d8d490aa22ef42c581ef03f2229c6978d2910f609aca21432b9a5a2b74005840f1a5a0cac6a380f51a520904697811f1a9a12dc0f78d04865703b41958d2901e634e46a68c0f1a9e34a4022843700161cb434c869f0e66182c30684bd0b0613746748a5719d6185432b8d3d19da0e9c3878c9286571cb439987350e4e090425440c180da002c07b80f106560304b488d29181e19646a78d351a42351420786370f9e34b454c8d2f023e075c64384432af259aa643cd211a8a2b762b28d4c9533002c6908d45081e09046958d4d03c6159454bd75711f51f3e07b80c106565a446078d4f01e234a432c8d351a42351431b8a9700aa5aec3e74a978016182c3068047152e185469947cf81ee030419580f11a52196469a9691181e353c6908d450c6e002c39686990d421cd4305860d1a8260ec699861507961dc43e78d67190d030619580ff15322b740608e3095330cac71680f12d322a646928d6900160cac6078d730c22182ca7a8d5b0c2a01b4035872d0e4e357431b8c890cce1e5446b870f107a098415e97ea953303c4b4c8d251ad2002c1958c0f1ae6184430594f51ab6185402180ed0c1a12146798d551c5a357431b8a9926ba35841d08c8699e712146bb800b01e25a646928d69081e0cac6078d730c22182ca7a8d5b0c2a010c03680ed0e5a183402b818d01260a5c6ae863719e635ec27e928b110635c406885d3088535ee036806b1176199a6bbd6991a4a1a6434f84dc9a0b01a40368d049a4b1cb439980dd1a2a49dc69285e30af934961958c0f01ba)) (q (ReplayFast.packedGroup 6 0xbe627186ad0dba123c03f8085058a127427e851d00360db4073801f0106243c4838891118a1bf437c865505f6130c6b584370fda193c17c82771f050bee27186ad06da007c04182fb05fe1fb413a8df88a3b1f643268ac3143e2a0c49287d9058a2aec24e8a6907a2193456186ab0e820db44eb8a4d09c62e6a259c741325d1276c2887d9058a2aec3268ac306da275c1e89565121e2314bda865500fe020c1a880470092127428e8aa2893b1f641b689d70c9a2b0cab2890f118a5ed41978047009262640e7926d15050f461b689b507ce2772162c9910c9a0f444f787a106da26d43ec89f1009223443e9867113c64b944f4873d0d821c1c36c89df131a0aa419382c5096612748d249918c9a0f444c8836d136a1f644f887d325ca1b04cf4898d064e46ea4c8c7d907a227c41b689b50c9a011c02486551322278c3e992e50d8267a44c6832731312646023804914ad0f4632687d906da012446883d11586274c55087d30e8a4b9436089ab302608e4428885d2a2e284a1e8c7d913221f5c5418a4d0fb2020c040807f010a01244688aa50c9a1e8c4d886c107a1264602480452dae1d343ec836d0102007c0108083010a09d41dc93c108b627dcc6d80830c9a1f4c3b492e527e21b0432a804911a226449da83e7140926461f3899093ef020c1b6801f04ea4f0402488d10c9a1f6402389d7138e26dc4e587d322924b94360898a93db07140dc8ec0932b09d48e849538f721b1c1ea4949808a010c9e4464d8fb6193435f92dc8aa315447d18fa5096e3e82326c9530fb6285c32687d900fe0084041808512922a0c5198a7b0ed24dc4a348a5309fa29dc22c868109c6195ca699225087a29b24a4c5cd0fb20db43e889d71576254c52687db0e9201fc04187b90d8e26c41a683291292256a4a9c64d0fb2020c040807f010a1f445524949808601244ca491f8dc613ccaee48ff837e431a47cc6bf0b9a247a430c6df10c11f661f5836d279d1e8e21285bf180914763a5863086db254c555836d0a3a4f844f9451d87ca254a1b6c36d12a60d7c9eb43d18fbe4b921b6c51d12920db41e885cd13550f461b6895307d6284c1e893d686db25242de851d11fe254c040807f010602143589475121e241c46988c524ba282c4f682ad0fb21b3c1f589dd06da282494e875d07e24d3432b8965318a18e4c0284b713f50db64fb9475121a227c4ff87430c06254c3d18425332a4fdccce865513f65314500875f0a022b8c1b688f88fb31f644a94a0b92a64edc9ec4949941627fc4a48045009223fc21285bf204e66544a9808101060fac1dc89dd06de4732505c95307d627da4a4c9491556284a4a4c94913db14749ec895292931b1c3a847d987d6282a391c6bf123d147647f89490e461f6411c89ff0e86180c04080830772147449847d984720af44ff8045008e49ec3ec8ffa8a3b27fc4a987a3008a011c024851c8e47252447f823913da27fc3a1860312a61e8c0408045008e012404183b9141614763b083a90e463fe428e915493db0af44ff807f008a011c02480830dea0ccc1a9915322963fdc293852322a217948a74949a7ba254a47fc9ff12a6011c02488ff13c61934468874b0c6226a44f789ed0caa263439f86cf2be123fe4a988ff27ca254c4d493d891ff254c47f89490c9a4e924a4c8ff13fe2a8451e87db129201140218139016e3aaa649d1a509423be247fc047009249c448788d3118a3354649874b11fe18ca66ac04911a2324e5558a0491ff1a5c34887a7057a254c03f80470092020c1a986c90e9618c43368655190e2aa49dc88fe990f1b3c98549a9808e01244d44c05a9624e6c9354b118d764d1255ec76b0ce22982555c3eb12a52a7e3b586710f2927fe50f895307d627fa530c74d0b4a1f7c3ca4a578d7a18ba523c6cf0d56245251fc523242d28ae28485cb0b71288e02180491e6e487c250923e92a7254c50fc5cb27a5285e02280490ea614242e78552941b07cc0f59060939f3ddc0f78f4a8f8f17943e349538dde254a4d0cfef1db642da377c6ef3021254e4a989a1139e26c44fec6c713b317343a849cf9506256c3268aa313e24a6452649a19342256a4d4c74b28fd26864a98a831586170c4f894c3121a21743a398ce932b109405b8ef092a7285c4a9835f1455254e50b8a2b25ea4f6a492c5c312b5248e74d8fe503763f52310c18120250f461e8862092431d0ca17491f8fb265ca3a8c7db32e51a0e212926a8c9b1d44cac464b8fb6534a310c2ad0d8e5a9a2d0c05900aa1a8c34d8322898311344bb85d312e111362eb85d914ad0c56bc284b926e9029e05389d9062a1af422685a1213a0144839864b014e0c5435e92bf20d6130475d84a1132a28fc15f861520f61c1c85545a180a241cc32580a7062a1af495f906b09823aec4ec84790e121c14ca3907b2156424c15f861513410c560268f5913b20c5484e84cf8212301218ac315215616843264315899e192c2608ebb062a029c0268f5900a241cc14d86210c46424c83584a1132a0afc83d81070699193632584c11d7626a452380b712a5133e32584c11d76014483989d9257e193483590ab0b422a7c5238615099e651c849464b89823aec053805120e6276436086c50c9a42ac3258479099e42742d08a468c97029c36286c1009a3d644ec99472126192c84e81091621) (q (ReplayFast.packedGroup 6 0x170ca2e49b78d5a629a4dac01b09120a949b949b1adfe4df43de49ab83fe52a24d4c11b0275269e16c97d8934b03fc680451d894214724ccc1f902e6046c2b2888f2d0126568918405238d1c6e3b6871a932307940fb905a931b055421e90989317016c02b857a92cb3acc251908e92c3426425c909c92b707940f08f5892af006c15c936c9293006c372929f0ed619c4b1c961b257e1d3c315493187b20f741de83978e9e0e5a164c1b9059124ae9bd85908a8f1d3c2a39290924b0274ba547cb80361f2a474c5652e7d15060c985412ad5238e0eb8158911f202c44080cf002610fa435c11b0d09217e14c88e6909f103c231842a8fdb00ec07d87f08fb30a7c1c495fd2afd1f4e235804101fe06043f747bd83ce0862373c03b01de1f9236ec4cd01c91b66206842c8b1f05e42c7464faffa030c17080a08c9b2ad436389a48c73141c3b693a2897f18e444784be8c5f006c39787952f660a9ca3845378a126584cb4854e8a67006c94a870d24a114ae07086f118d5147607b8dc8893b11ac239920487a300f401d8e9486e3064c29b956a86db1b44462889109c651921aac48f0da212fa1a6cf9105fa3e12194c76d0e9a3ec2183d025038a3c5217dc74f079a0e4a17cc40708064452162c01b0e621cdc547992b006d0aa60c588e70e9e65d206fc17902b102be15b80df015d098e8db98591e650216299871d0a55020e00d809326ba0a943cb40818036045494a935d0f2d01fe35e86772a85012600d8057272d011e2b889e50066116a022c1bf059100861cf9696803f1a4434e82f28037006c1b6801f13760f7c4db401f80360f841f389f28037007c00d874f008a011c93f83cd0fb200844d886b912b60db44eb8a4d0b8a47dc4298043921e1eb2010c01b0e9e0114023927f079a00841b6804313161f5c91340438042006c3a78045008e49fc1e6832f064e1f5c4d340218ed2008400d807f01021d3c022804724fe087c1b683cd33d2010c041804906da084c4b083e712c9020e040807f06da020c042892b07ce24c2024cecf1fc237044a481cb28ee16b48824021b1be006a00fc01b0e9e19343ec836d008a010c0238ac313a6292400f802124fe0f344d589570d760aa419380b723ee34dc69d884f0fda614453140218c9a289c509836d07e6274a00fc01b04c619343ec8ac30092520400f8ab70d820082131c36d33d1008632687d325c9007e326836d13a60cbc37a836d00fe020c1a8864d0fb22b0c3b48aa10dea0db400f8083010a098c34086e718f2193450987d915860084162878f27390b16326836d13a6006c42f99b4804319343ec8ac30ed201140108049010a115cb6b999714fd098e3268a1301060db400f827513a61f6456191d1155e195c131917080370be432a801b0a3a1f640238049058a28f4bfd86310c5e28cc3928691332d0b1600d82c5148a0db44df832f05f201fc04183510a3a011c02487d531310be6162801b148a0be400d83d10c9a2924cc8956485f30db44df801b80361f5428e401b858a0db403f80430092020c17c801b06a2324a00dc49d00360b1452f82f906da270403f808509fa147404183290dee2664511946905f50be624e801b058a297c1b689c1065e01fc162836d01060d4424e82c500fe021427e91ae80370be41b682c5139a1b441e8864d13a61d04271801b2f72262a17dc9a90d01006e28e801b06da0b1417c89cd09c61b4432689d30d6e0f4400f808305f6243c46286f90caa265217dc6b710d5006e1b682c505f2273427186d10c9a274c35b83d10e8201fc042849d09fa006c0738043003e0084024808304ee11644e58551060e0bec25e8f25230a129c1a642fb86da0b1417c89cd09c61b4432689d30d6e0f443a0807f010a127427e801b01ce0bec7c1834d8f5e18dcaf343078c9a0db44e986b70e82010c0238f1d22c2129c3d7890f118a26a437c8615138d0be617c86bb0552123c28e83d1058a193418384e3156e1e84938890f313a2164554430780fe0b141b68083060e0d34042849d09fa006c07383d100860dc419486d9057e0d5474443718d760aa403f82c506da020c183834d0dba123c042849d09fa0f443268045008e3834802914d1c120dc4471988111d6243c37e87a9156d0be618382c50c9a269c17c89aa86ab0db40228043003e011c7508ee51de60dbc17f8354860f0c1c327807f010a0b1424e84fd0a3a006c1b680e700860084024885908b215442508e8f096e3a1a327c51d093a0db400f80210106021425d84b90612216413b845923050c1e162864f07a201fc042849d09fa006c1b680e70102011404186d9060e3d041b783b91f2d0c1e32782c50c9a2adc35b83d10f4201fc042849d09fa0c0c18387bd0fda241c43547bd858a0db403f808306a2382236cc2c50c9a2adc1e887410f421b7403f8085093a13f400d836d01ce010c02380491bc645747be8ee5094e50b448783070f79193e03f8085058a127427e801b06da039c02384e305f2193c6f18de51efa1ab41818307265a1fb4474464f858a193c1b6807f008a020c1a8832f2009193e1e882c506da01fc041836f0c9e0d44197918a8c9f193c162864d06da01fc0418351065e26a48d78aa10f1e18548d6464f858a0db403f804901060d4419791a085f31ab41e887a10e820be43d442fb808601247d184a71d11) (ReplayFast.packedGroup 6 0x249a003c73f126e1adc6868005a6021eba000c2c706ee00040028a79000e29440428a3083a30ddc01f803d0aae10f49c2916320564784171838f07b9021635b87be800f1f7c01f80410f522acc53840058076010401e86ab0f5a243c488888b105e074c1098973146212c468684ab091a294426f985126522a041f789c28003000c000806300ce00ec020803d0e7e1eac487890d1222222c469889f105e62c40428ae303a2074c38f85850b22084c45788a7109622ec43d8827034e349429786ab000e1b34002806504ca18fa003c00700ce10dc21f871b1a1a28da297c06700ca19ac298852e84cb0f7c132453187be0014032826587c20992297c00700ce18ec31e86d7087d12b63588d2128e90b1e1bb894b058e12b401f8041007a276434a86c70d7e1b0c3268993133e1d0ca5c8657118223242e687d124b2497446688a1135e26749a6856111e912b616387db095a266c36392dc895b1f6c2e897a925c24f7c363864d133e264c29888c9111a27444cb9851135e0fac4c742c791f2187c35486bb0a5e1f6c3a4803b007e290435a8a7915361744b77861d1192232c42b82c70d1a223435d80410076279c256461d807e0104935861d13d619543ca879d070e55c235ac03b007e0ccc160885110aa22f4446853113a229c49368a588d531f6c01d803f1462290c2e8833305824f7c4288a3b117a14c230fc8f90fb600ec01f80410c3e290c19982c110a222f42e68a0727be28ea30fc7db0e92576401d803f0c3e1aa4a5c87eb1196215c1608333129d1aa63ed85cd27be0af401d8a9b14420ccc1e789470b8260f4799461f8d761f6c01d803f05560b1c42888bd29720f7ca238a028a5f1694297861f11f229e230fc7db0d52511c538452f8b36161401f8041007a22243a186b50c3e232444688a10a5e021427f85010b7a28dc3919275151a274452a48898b4a2904c158585007e010401e8a3b14b61c8c2de8085128e227c4444a5b8fb6010454d8333234a00ec01f804122be5ffc78d4a418fb6511a512c6c10fbe49e467693a891870ccc01d803f05811aa629888c32bb514c6354853094230ccc1604a078e8656da4f3c4df0bed274601d8041091e1ab427184ac9393086c10e80929297252c50849a392064c1c981494b87d2260c1f58ac10faa430c3e48a2507e627423d4c6772dcd1c6e3b6956c8ac315642b0852e8a6300fc02086570c390dde01f8377155a252c2e687db14824f7ccb98a950d2a1b1c4d187eb330229d21bbc53113461ae438d87a9121e222c1bb8a5b1392343452049c99392252a38dc5311346252c35c803b007e1c6c3b882ab058e214c4878a068e371d044f3873f14ea14c44d1894b0d720ddc52d804100160d7c38d8a8b27d61da4558930312321fa4503c7ad1393171452047bf80863432298ca410f7e1dc46928a9504a2279c3a0837714b61adc3d4890f111614c468642518d8a0ac41e6987504a261aa3dfc7bf07c227223dfc03f007a281c3b88aa713ce1d041ac87bf1a1d2a9e6928a9504a21b141568aa7067e1b9417795a3063d2a9e1bb894b14b6010455386ab1482171402189b69a4b1ac49e28d21a7363482503ca0713ce0f349664a07807e1d04687890d10ba545c5034d0f8e821ea435b8a409a1b00ec02098828a6317144a540439116010a1bbc37724da29d21bbc49314821adc6868aa70dc600ec01f8041007a146439f8d0f0f5e243c48693a11116214c44f885d0c3e12ac2588531152a137c3468721058e0ddc4d189e709a65d24a404d21807e010439e861e9a1f170c4a54d0d92962904355803b008200f42e287ad121a244444f882f03a20674936927314ea13fc39f85309a0f4c042584d0184f609f4048803508b1006e00d935e99fb006cb5d46178036185a0d6c01b035933ce00d99f499db006c6874cd98036579266ac01b29b9324e00d91ee98f3006c999497d803625f2315c01b0c5531ae00d9496980b006cc9f44538036114a5f0c01b30e12e6e00d928c9587006cc0c4133803604ca55dc01b30a52ade00d9602956b006c997436380360d8a557c01b2bfd2aae00d93829553006c99d4aa580365efa551c01b2f792a8600d935c951f006cb834a8380364c8253fc01b2c0129ee00d928294ef006c94a4a6d803658fa534c01b2661298e00d951a94bf006c94049178036245a52bc01b2825294e00d93f4949b006c9c84a4980364dca478c01b11e1241600d8904948b006c98d4a3d80364c42519c01b24ad289e00d92b09447006c95a4a1f8036451a01bc01b006d024e00d8092942f128475c4a13a32a464c25c8f8a941709eca4c829b0f3928262cd87df0bed2816399872f0e52649a500c21b27dd27fe00d848526a527eea1481f703ca41920abc17702ad27de04896f7049a10d24f9c4bb03f213a49339734934b014c4d24949929255224f8c1932ad5096607b82588d671accc6a49578156255a1aac4e306a927be1f58be08a6b14d4b7449a982e626a236ec1090db912562318d0685f70d7c17d40af892a02ba023c47b008d27a62e595bc93c703bccbd49df8e9e522a4eec74f28ed0e4e3a78392814f013c05349d784025822312c74f0c49274e0c881930f3927363a795ba909b11a442649cb8eba575a3acc2b330890bd63ac82f4938f1f7cbe749c180b25ae229ac7290a6926fe20898089377)))) (q (q (ReplayFast.packedGroup 6 0xa7415183909ad31d3c1da879a9a8b35147b580ef1d9d359e6b38d6b1ad126464c88f709ad703ec07a8e7c9ad33b5c0778f709acf03dc07f80f11d1135860ef81e31f25357620290769ab706040ba8fc29aab015408180929a9f543ca858f8e9a930a7415183969a8b03dc0788e809a87120c20883170cda116269ed3c50e7a544a69dcfeb1f8e077c7a04cc982f6332269cc0f31ee134de02d8477012534d608f81ef2cf134ce116929f073134b60268f529a5303cc07c8e7c802b0054b9a4d258236056a690c18b2e51343e0f381df215534360f381df1f9933560ef8eba999305fc0b9905c98ff05d40c18fc890c7014c4314c3183e6026c0d04c13aebe05a2605c2fd06063cf235ac4a30d69300e3628beb8e9649f25b2c8fb29d255425afc5192e91125625c97792b361252314c53f2d39150e314854308692b8e16c961895c355bc4274ac3861e2b0614b827495674a1401b4ab195622e041fe8b649563100460949239d86248a556c1bb03723aaa0ecc9cf03b2075c0ee8f58933312f44cc49cf955a07644e74aad9ebe41140fc90b8954f3a1473d8e871d1e5a6c74546a9a71a148c00880170d512a6e23284b713312a5629384a703962c72546c7070d8e0d4a545ca8b151a3ccc24f8f1a951b1284251921a9517484479384a724752a265e384bb096e3eb2540c28b051e454a47fc8ff1df129c61af8a7115ee1cc41f383eb2b8a52ec58c4a718e6229c4a5d8a7987be0f845704a7187be29c253ac411258d29c61f28b0687eb0fd45834a67b37e00da52ed14103823fd2315c74b0c55296e3ef93ba94b317ec2fb8a55832a044c3e54a51855a182c36286a486ff1d3c1bf401b80aa006a521c29d05ae0d4a44ac49f08d603ec2748897112a21cc3fe92b32e2d28ee2329724946f089c1294a31823e11c43df4a2982fe060c0c28fe2944312e4bba959b08812876087847f031e547cbfe9689012600bc1269650942b060c9bc4a13822a1c34b654a0d844a4b4c2418627257e570c1654a0782526082501d5a52be927e62af811b2c5507660ec8a0c924314044fc42c38caa248211cc23905864ecca5c49f98b8224824f5c5cd2881279e2808767295508b6116827893b31a4c3dc49d3837a06e481d48c986b20d6c6204855811e051c42a45cf8b9e2324970475d8ec21d743af8c7e938711c42c949af820e024a4cfc99f1e5e3a9c0e08ec8933f267c87581cb1fb5267e0df81c32075083eb02820f04120414049499d8b9a17ea4cdc0590536024a4cbc76b0f31264e27a84f10125263e34a869100aa016c26e49739e2240840e2911e92df476c810852323e125663b69326929f15743df494ba18e438c37b90f2928f03847bf494383f6414249fc76d31ce1e5249dc93b181610045b9493b87fa0ffc5af4937a09a077c7b2493598ca0d5c62149298dc6588a493c9190fd21eaa47ac497093200da12ac36104a92336af58c0307d62faa465ccc93319232634a926e917b125c66a48a18e72152c20f800a86cf021c1dc41a986ce06a41e2488da0420dbc8ac4889a13e128475e485785420a9c1cb46bb8d764bda42ad9410a9d214615797a090070ab4ca447eb807603e499f47bf82f21c7e2c8939301bd1ad607d97508d535d1c25088028d1b047cbad465786660c9c618464d8c161d2c39c46478d8a550a31fc11f0aba238a31ec4bb01a5187e3b5866d0e961e5a14ac295317113de27b96648ac30a9414b93aa8a6f191c94f45318eee27c2163c6770e2109963b6859b3309074633b8f9a80870ed496240018002010c1634143821e13f2021c5a50b961424a48874d28c249b496a871b0086050c1bb8d250a620744132894e8a63172c2d28509292249b401f8a9b14b21f7c21e814522ca0e3c8f241d18b4a172c28494910e9a518493692d50e36010c0a181d104cb1f7cae4814483a34b543d3837700762974521843d0b8a074478f41458b96001a0a1ca8d0fbe3494544807f0cee57244e980850f39010e2d285cb0e9a518493692d50e361aac0a1894314aa28dc2e2804313a1050e2d285cb0e9a518493692d506ee099429895eb0b96169428494910e9a518493692d50e3660741bb80410016050c4ee85370c3e158421e81448c3f28acc3a94668ac3261cad186f5007e06d40a2951f0c021dd43bc856121ee449c89697ff0dee43fa2b0c561080a455a2b0d7ff071e284c20491bc8a6f49b496a8377007614dc1c78145087a3c220a2ca6712de0ffc4fc41438b96605c2d2850929221c6cc0e8143028a1d34a308561130e087c29b808b00ee10bc1248ac28ac3172cc0b85a50a12524438d981d02861d34a3085612d121874515869509323354a8f80c5018600dc300808b048a1dd431695c28c3b027c0db4561807614dc1c4838f2d863b54756855f1db114de01d803f1dc63b9c2af8eae8a63169413285cb0e9a5184284926d330265844f498170d2a1a6cc088531011601dc10e95c312fa335494982490eea18b2298c03b2a6e14c429b843d0ba63c8229bc3e5143914c651483df142914be23f84fc84cb1bd42e585a50a125244936874d32c214dc95781d3b29e17e2042c29f0771001e3a685a50a6e4a4a000c2c70002001c2e185c51461001e49f85bf126d00061638377000224fc003893b30a2124c4ac94c3121e234c1f783e512520fc449a82b532a2) (q (ReplayFast.packedGroup 6 0xfb43e74f3b87c665f24ecc72713b13c7e3d6873f32253b0e81590db037e3c7a17cc2f91d8534063248d009cfb39f40e58f3a8d1b026c3464f43873e0e748384f41a28a072479a4f3db152501c2db4f37b2c249b4a3d4f31a47a493c8dc4e89871e3782742ce89175617045e04e819d0a3a0278ed3df30553c668ea840323713a1674281cb1d193c4e82081cb1e693b5e91d903f1f7248bc8db90a9249603cc54d4e0d9dae48e479784a1242d268670689a09bd337a48c7840722253c4618b866f2709331e307860d0d3e1a646634f0fab460da277ecefd0946129c8e44ed79dae3c6424f8f249daf128c253920c9d831a4434b831a9d7f450c88386f722653a7e85890bb0dee42d26f1c17b027909361268de286d30da474f81bd03923b2274fd0b903863b7208bc1171dad0cee19e833b0125399674f8fe51cca407a74fcec1223a06e48694e95a33647ec37b91ea93a73a544e990b903823fc24e9c9d3038e3f6a74ad0eb207606e489e43699e5e43ac0dd913c85db5c6c1b4822f05d9383e30e8d7691eb23d493749a19d3e072481548fd934223f47078ebf03963f42707c1c303823a52172ce0f05ca3faa707ce0f038a071c791475d8d9e1d7497c86fc9e13095412d4ee5a9b6450479981bb21d939ceb38958e9cc712147724c4d9cc648825e3ce7322112a265448c4d178d3bfe1ec83d705c60e5a779d025038e448a123c2470c6537d607a81011f2937b66fa913f1bda3fca778d30f31b1343e6878f789cab1214ccf4dbf9b7e3952773c3d928213b3e07c80fb235d0c1e18391229d5f3b3c7344aada77e2ab47578fde9dcb042427e4ee3806610ba4a9c95307ad351675e81c51f9d28ee25b8a3a9a5334a46a24edf9ea261f276dd3e91db63db40f18a629db73b6c0f381e3038e3ce276dd879039661ea744c5c50b862e92731c4bd1f5d3926876903f037e3cca6fbcdf71fae398c85a4df79bee398c0dd8ea09bef37dc7f54d3b8faa3924a0e49919a7626440e28e8885bf0b7c8294ed7acc2024a17dc2512b820bea1c1c38305425532769caa507313a2675a81df1d113b3e74681c51d093b360e28ef89d970d9401b4dd5813e0ef40db4dc3811254da24ec49d2ec637546e14ec19cca07048594a5d9d82297481f81bd1fbd3b160dc90d893db27b49e44ec3a2123a4e20291909ab367b46ac48fd91fa26840de81c91d2534a607e8d289d8329740dc81c721d9297652e90bc9d6706fc78a4eaf838a3b326a7d0af20fa1bdc84f4d399a9e34e2401c8032a920bba754d075073a4212752c28522fd3a7606389229d2f06e48114e8b9d1642f40f690649d1b3be479b86f71e4d3a2e0ed81e120a13a1e0c697ee9d0b402c82186f720653a0691d91b70dee493273cd1b72016149c8d24e5985ba6162723d3410341384e37a860d0c1657dc30c4083820e020a4d0ce4713410d367098e59069939d61e383d89ce7402c0dc90c69ce340bc79181bf21bd39a689a91089ccb071c0de8fd49c9743f473290029a1f343c7258f5a9ccb07147774e3fa53e08b41cb4df59bea40f40e28f309c5338a48904e259c4a39947ee49ed9c7e27b40dd8e969ccb07147654e63837207147624df39be63d0a559c40321f9095612a92bc872358540d48ab284ab09541c84d238d42348a72cc30922d9395e55292bc9cab418c8a181ef2175394e95e83910e6a0b4a728c4a91c9f064ca9f4d2d809e34b26eac49d1baa5d8a726c48130c1392e0f18fba9c931a6c2db4da59b7e369416f4d91a022071477f42df9b22078c0eb90c4859b0b7c1664e4791fa3f640dd8ea49c7f27b47e94e299e2607148114e25837206ec7544d2ba7a234c4cfb8d2b037234ba70fd0030812403270ec2a5135d298e75c81c51f950b9676b81cb22610b4617282d1044a298a709c3030699383e75081c9205d373e6e791189c1b07140e38f1e9c174abc1d883d685e71a4c35082f29c13406c0dc90ce9c0f1a54a4e42f18d220bc2700d81708ad35de6bb8f0f038e072474d4d779da6472c7f24d5b9ab635da6ffcff31dbe06fc85d4dfb88f611726fcc2d1290537de0df8ed69beb071c0e48ea89be707140e38e8c9bdf5ca41064ded83963b7a6f4c403080a441a6f2c9ef16fe0f945c74de38eae5632173d07f074a45d2169c2e705a5378634a98be9bbf373c8804dd588de11a49004dcf880a46fa6cdcd9b1fc937360c697289b970a74c18834a9b9300f4020803b1d39368e7bd954d1b45370e9128463241d34b60298d2c9aef35dc7e081771fc536fe6df81d703ba42aa6dfd04f03c643ba6dec1ef20b5369637b8da49ac33584c394db9a122429c30a90689b6b0e7c1d291769b6703fc02781752efa5d826d2cda503ae077484e4db183ce3d22248c4d50922116a24ec0ff043220d441b87f3134a12726d2d0e103c641226d0c04f1b41353e07e8d4e9a7334e46a74d91a08e077483d4d5b82f6356a6b0cd911ac2079c83d4d39820234e212cc1e304b1368e30887388dcf1b9c40295269b43014c028906e9b1f013c6c74d9f80b20a5c0494d9ba2160dbc87a424f9a6e093c18b4d919ac23d326c7c04d1e95050601e81408c4328a43104d83812e5bfa6bbc17d02f605cc82a4d7388d610aa4d7c055135d35c60768d6700aa024a6b2d0c71df214748d24223844635926b6c4051d3120ae0f7882a9ad7) (ReplayFast.packedGroup 6 0x4de09b8ccf195e168c65c87ab121e243444588c510ba3194a6f8c4306db328c2e186d10d56138ccce92ff0df23314c468bf8866b1b442e2943109c6243c7cb888b066626dc20f999d305904de2d18c2b0d0e07541d786d10d561dac2e2943109c6243c7cb888b118a0cbc4db86f9083e195409b836d0d221bac5f58c39333a30ea09bc5c52862243c44589b70da21aac27188c50df211bc24784af016627447cb8337065e0cd44488635303e1404cce866711aa237440280cd0986014c2ac8075026e3c7a615c3df18e91b4e617875f0ed60f946568ccd0db6174c3e2891d1942231435684e306da1b4c3758c2a985f0f942d18c2f196732ac65b8927924e4c0a617c6cf0d561d7c1f58c570ba6245439f981e8b471dac2d199810a121a6c32988bc8b4716943a699610b9666040d58ff70b464ab485e485592321fa461745a3892e14242e588550b46570cb0894608e7b1cfc39e8cb2a1ff0ccc7cb50978aba156484b4f7d87523df287bc6e930cd43d63988798a1e70ccc13148f3984e23cc97f50ed8cee01fc129879ca1c703d4be9950ca1bf06c4b028ab6a1b747d4846855d23f90db6356836ca1af254cbd350858e5a4212861c60d128e660c8618cc0a1a71e8439f8501293e1eaa867d537060d430e2288b9b24e542f63b5874b2b9942ee4d0912895672acc7254e97a1ae3a5c8904ec58dca0cfcc114e1fa04a3b1489145119c3e06e428850b7a7fa4422813c6ab0f61374e78a902723f135366e98d89038a3532446c88d2389239e4738206a16b44ac81681c51e4142ce1eb83d906c209141cb508fa11e447a536c7330e5a29b2792cf252062071489950b18d8e65ca559c40715653bce77991f89d1b25f448486a3046139fe86c91231d8a06f4812853d23f1252e4a58e6903763a326f7cdef04150ae615c83650461302e60581c51cfd028ea9b80c3014628aa536c73514da12a2857c0352e593bde77b81cb236942ae34a869b0e2142a63988796a14f1ca43978796a13f3dfc47250938d2a1a6cc36508fa38a10248cd50598aba156482c504583ea07ec8224f5b98fe33247f64b63ab72530c5df450b9eb62d8c1ef8b60869f142c1a750858e4e1cd439988a0a0ff0c5c1268d3684a70a7c1294261b07e098483bc2a50f35410e821911aa0eb07c40f68f58a0e729441569642a0ab11fca35503f88fe6182248c491207e5f8a248c6e309b25f8c3388490a02341548085071a1d607b4852506fa14607b487347cf8f9e3792835c4d32fee1352834c4831335418e36e802f2ee141760ed81e51ec941560ed81e103d2413269ec1e71a79414e3c4975895c705fc09d458d95c60b64016858c95672acc885504f8ef21e140c5972ea093101c8ce45118a224302823c68d298e5bd2821c4052381055e1cf81569e8b07848564015812e0052747cd0d1e89335676e8cd51d1d40fe23e84d4a057046cb3b5021a0424762339d37d2a19112e339876b0896517a123c6c5048d409e0e49122a04366cc28f85212031407e21a843301225b8a809d2452152157c9175011a17207b483050058e5e152a7f1cfe32b893fd63af876115fd3fce7f98ff49ff71bc45284ff98f021dd439c4ff78a1252427fac59f29422f627f9c59f07ee3fca625c73f18953fce1ff8b9c98931cfc39e874118913fbe20095c48d631ae43584feb84e60c727f1c3ef07da2b525c8cb95173210945c84fe18e9a51827efc73f12293ebe1db8fae9fbb1ca439787949fb333b43ca40438086513a7ebc12332353f56a6a94549fa71a5434d87169fa35394c7c4fc9a7d25e4c4e94f75a0823cd40e2914494c7298c82f4df39be63dd2753cea71fe23b740df90b89cff0bf41818e7e9d4f3f247ed81bb1d4d3f260e281b91d91351e00584a7093e351a7e3d0a5318643aa389c6e5324a1c4a7dfc1e11f99137637184dc9f771a7c5369262835b06b41e54fb980aa016c26a4fb5868a0f721a0c3410686024a1a3c3d9068b0d141a380929f630fbc5b04faf876a024a614c3e518513eb62e1944928ea2332358c6b111993e96016992895cb0fcc5724fa3a9de3cca4e5c2ab13953e861cb83dc9a8b3514832408380aa020a7b8c30f06a13db67b68f71214a077c7db4f978d565edcadc4f898d9e1b345ea4f5d85fa0c0c7c44ecd83f607f47ae4a9788ca2a5a510c465144123fe47f900a9363026c4d84e93881e118c221422f845e00da1bfc37f2e3536c62038e92939f3b34805493790f6110a0ecc1d9139e24dc0f18db09f2354dc0618f8f8146498a7bdc66308513afe0f18f309d3f20c4419881b0ffa5c540ac48e3823e238a6dece9f1d7e1bdc6de47bd81e21ef24d8c0ff13610c5623283149a7b05ec7bd4b118b822c42310c17b0c4107660ce81d8951b1ac469e4935854a2a32464c8c9126913de37184f68c7b03d431e463f830618fa4a4c0591291238e0ba88e285030a04a984e73821639ca6eac12f1ba9348e34c8d229a4b05cc6924c7f82f631fa7c2c47f08591c6e2cd871a8f531f7c3d443718e5e0dc2325c76d0c9533f602a8cfc8b1f013c2c740b5895a02d27c1c17932bd04ce01881328103121404047438e864c4a25fc6d7097d0c5607d83149efb1d047da4f7b81ee62d2229c74f08a53de640d88fa9ee3078c0f38f569a9706f40dd8d4a9eb70f9c1f08b7e9e9b024c55288568f9f))) (q (ReplayFast.packedGroup 6 0x31a330c661202a44440e28f008cc33b440e381c91d31197677d98032215195e2e681b12881194e3718fd08c5700d422d461f8a0226ea2d1c1cf1a05161ea6f8c848ad323bca188bfa8ab704e435b83571ef912ae86f8006886f06c45348aae816702cc3f043af839e335a155c1cf19cd09c6375831e800f0ebc00380d7055627f42e6926d092649d4c5493df267212acb7498250d7e263c13884370b9a124c99c898f24da49d4255872915163bc427a8568886f0d2c64c8bf10cae39e2138c5cd04e10ebe3ed8006856703ecc2f42ab800e1f4406b8007056614641d785cd24ea1ca4155855b086e4f7c67096e9331234722adc5cd24ea1ca415587db32e6263c1388c2885670ebc2e6926d092649d4c0b87290e5e1ccc1558d0914fa25f41f78c3701c21bc466098a13316660c23c84f5056609cc49a9552875f0ebc27385cd2ac249d424985190fb665ccceb8535131e09c4255855a8ad313c42f8862e8ab71bd41a583e5231a39e2255c7332f320dc42fd4271b02e124c1384413acea433a1d7d4330fb60ebc1e985cd092662a4c0b9973304a263c2558271b142662c13884130bf512ae37a834b07ca463466b990118010ebe3ed81d18b9a49d4c06872912a5035e00387d101ae074400383af1972328c2e087db0b9a605ca2099d732e610cc0d78cc50d8e031421299a717f10ebe1d787db095632c464d85c10b9a605cceb8433287a32ea255c5d30b9a1f6ccb986c70d2a27643a494410b66492cc12872f1e2656b47a043af994a325c2e08c97194a1f6c2e6981733ae10cca1e8ca681af035c00341d1800e1f4400384ab03a10aae35f87dd0f71074627385cd2ac2605c3ed99d70e465104219982507ca07446038d1d1a12676467041d1b02e10ccc0f855b1dd60aac19983af0b820744c42455b99a62ffccec8cf489cf17343ed84e18e92435a255c8cb000d10de3ee835b839e34220e8d31525fd035ebd487db06b5001e003985101ae074421b9851000d112e8918f150376436221bc0d7086d0ace1598fea886f318c9c042b78e9e0ada209c6f1089604dc4e443a3ae9a13521aec3d7282109c6374876b0ca6178c547897d0ed619d41379704826f09c433a986681bb0914abd40d7800e614400380dd09e66284a8480d709e63ee43ef8a01144a33b41ec871930fe429c3ce92750bce265206ec0dd187e0374003813718ca32fc1ae8cb90b86530c487890d118a2174a6f8c430746328c37881cf09263304c50847909be13d45178faf07c2331430f8a510ee22fe436686ba87c35094a1b93f6874726f4616435da4da001a09bc0dd000e49b409b87aa856f3ebc3cc413787be1aac25a8a1918fa170c81381cf07c2243c60f888b01c21bc41d78cc131425d2426f84f5026e0adc15684131916509421293f70cc2198c2c384ab0dce3e9a15bc3d9018e655c5f741378a02170c46483d7188239048fe8139026e434a11ac18b2b4d037606e83e504690376003926d07ca08ec66098a101ba628426f84930de21b3c15b873f0e7a326452885c521fe2fca15bd8a109be330402d843709261bc407086cf0d56671448788d3118a1bf4192894731ea0c7ccc1825d056e25f4c838a330b5a430c3b8423b87de304209bc55b1e3d001e09b87d7026e001c0e880072702001c63141d198c63342003c4e703a2001c11d8cbf195e32e465186b70b861cfc3d7890d10ba243c0e785010f423194a6f8c430e9e31944698a2f06ba1dc4c4883a325d10d769e08271281e2a7c2d48a4d120a0d0406a909e84771a1c11d8c3b0ba61b6c35b875f1fbe316211dc3eb18a9074600384e70f4215a46168c65197e32bc5168cb919461d9c39f85c30a021adc3d7890f121a241c429885d06ba47dca6f8bf9188608ec0e88cc484771cfc35b87af121a227c487888b27421404247842527ee1acca5c852909621384146823b0b0e21043f645698b4617142b483ef1849168e1f78c208ad350c4483925d26060fbc61144e789ce0f943d5452fa7ee3442273c52f07ca001c3ef83af0d6e1714c0f873f0f5e243c61584e707be234c64786050dae240c3d286552c722fba273c6e50ce21dac32996390c560f7c5f784e71915001e3ef80068a5f0f841f283df183d139e1558742866b4fdc67a40078b9616942fb98171fee3f8400395c92ca104deaf58137066a27421b6c3eb19050cd6369813789ce168c09b84e7187e0cd465787710d56197465c873f0b861ebc487890d11162314344836d11910d6e2e585a5252614bc7f04335985615a430287630cba607c869835b11920cd4637465d887a0344cb085cb330214242d28fe124aa3fdcb0f856b07ae0f641c0838f0cba3e6c7fc92930a5f17dc10e852e8cbb1a8c34a98170e16570c177807d064a3a3412e92e9119e4bac3f488ed278a4cb466f456ba3c6477c2ae90868ad30f7c64744e789ce15a466683df192115a6273813707ca32b43b8843d0ba64d3448e889106aa3282273c13707ca1dc42738cab007210f465985cb330249546178c9e89cf04dc1f287710daa000461d85d3087a268ca43865f0cba4c0c48d88a300a2174c355875f122a1c7439f85690ad605e43fa84e7066e1d7261dc3eb18ad30be2e2922c826f04dc36989d1997e1eae1ef8c848da70f94343c3eb18b5130e20f84c2826f1b4c09b85a3a7023342261c6551805) (q (ReplayFast.packedGroup 6 0x37440e18da8999f58946444ccdb0921c5ccea4c9b804a01e40a44c8f85ce228c11d8c1e99034214a9f4c599bae36340dc81c51b7665e46a84c4d9a9636dc0e48d2e986f52a41cb47139efe1c4a1cfcea9073e326a605cd912219295e647913a94531a8c2dc926f145128be34e86971fad1c76794871d21c928a6397838a93430bc41758e0725da095a2c0c7b70b012676b458dc69313494417c49839be6316473e47018e020b3249ac9351edd25e662686f7145124fe85d89a11fd2072c76a475da1fa400c0dc90c08bbb1d4c9ef8c80895b25e42568982859f183424994e6811b0224046966883a312ac0e885dd032a0b3cb19864a859f12ac3b681d10bba065416789890b36087449f805702ca07fc101963314ae4e9c39583b10eb9262625582cf0bba042c2cd8ccd127f1db42bd8c570afa016c49f862e8c732564194863908fa0122451ca2f114517762ee859b0955239e18182fd18151dc6760932a8bbb12ac0e885dd05460ee44c445dd83a20b3c25585ff0ee2015408485dd0c960a9c24387cb07724fb4266890b09fa5b449dd45dd8ee212ac2ee82052785177616784ab03a230dc2ee892307ae0f7415893c302c658cc1e5872b274d1dc6167899d059e12ac61b85dd11ce06c43b848e78956074461b85dd1246239c1ee829f1bc2498a61cd6d71a8618e2603d4e3322917760e885dd13d70d9ca9b45dd859e12ac2ee85fe90c70a1c431477187ae0c1a3aec3d70ee21d723eecc7d07ce30e20e8c7dd059e074432b83d587aa6032121d46d2cf507463ee82cf2bf60744603821d04360b3c3ee86c7095627ac0ff85cd0f724ce4c0b872b19b6668c62b86a3173611ec649824308b127ae3ee82cf13d5301e3ee86c7059e4b843ee82cf0956173460385fd28825f347784c0780be59d4a78814f011e301a64dc3a522f52ace88a90cd03763c123eed0df059e12ac64d8ccf03fe1f7408883d700be015c559875c999f0b3c3ee8c9b00be0f5c70f99a9060d32ee664991d1981326e25582cf19351f7616784ab19761db42cd8c9b0f3207fc39583b107ae1f72666c05703fe2aca664d1f91e2a072c8124cc1a1b240940e091f8997f13cc2fb4cbb859e0be2659c67f180932be08580a28e8717843a188b8995b406c78581c5223109be7bf826e995735646e04ca7a01644240e391b6994b38946ff4ca19eba45cc1848f949937166c9fd4495a3523e548d28495218d326634b93b0992f41440dd8ebc9923119c2369206991f43a40dd8f2c98ff0a4c75249d1821a61b20b0c16113a10b9e173839f073a41b2450c64933d5152e28388a10a9664ec2bd4c619b6a3d0c8404c5ba01a3bec0e591c298b307240e38e7a9817302c7b44c378eda017c61b4c2589423672603c50f0af6301c2be42cf8fbe0b3a603c773120105862838160945f0bf45174ab3a4c63eec84945dd9f1e547a1d6cee92002071487c42e998fe309216cc10b1f210b3e25583ad059e0694c7f967505b20ba43ed83d685d306946bb81ff27850b6625582cf034a5f34c8e859b0bf10b3e25583ad0bda17343b68161059e0b6449190df07ad0b6625583ad0faa173438d97490eda058416793c302c617942f485ed0aae07540d8820507ae25cc4ec8bf11e0e11b42c888a7116a176c2ee84b505d208ea167cab3095617944c58fbb180e0b8472c82cf05b20434c35909324c530ae37b8038980f12acad183ad0faa17343b681610bca262c2f485ed0aae075455b820b07ae54dc5f883671bbe410c847891b114e22d42ed84b5185d2ace25583ad0faa17349e181630eda05842f2898b0bd217b428783dd086e654c4918c07040a6664174c2e928aa29d66178dce85d3627c18c8c2b15650b5616a82e90d490e461e28a750721315e39287290af9315625d950c947f40ec51f9240989b48cc8178523241528a681e92430a464862137c2ad14520bba121c24304de08c2621c04f1f0530fe143976e8773058c1dc4c3b85ba236483b99649853313425b84bb1f5130966648f5b02f23f02608cc25182248dc2379208984b11c46124a29a97a4b6418c46218c4228a4614427b84fa09ec016808901cd30de993816094fb29f488d4a5194a2415a617d81f039e0f941f598b718c130a6614910e9857102c5134c2982fa06047f64c2588d611cc90a4c23aede108c236920e9843552496c92ee982311b423a920e93b3276488d4c078696392c11d918c97ff073c63e4bf197e23f940bf911a97f711c423591d697e701440268f8097e3060c0bd901c955f382488c4a7db1f64342528cfc5038a3ac2517c3031f012806a2683191b864982467d2a7119d08ee1f2823a93b340740e28f0c8a2314446ef908f09763dba4e8c05f286a15f24a3d0c9201a06e488549359e7e06e47b04161829e0534a788160923711c42c848ed8bda0692467c2b10d8e0bc470386a4919714242a748c9a3e2157c84548a3a2d63e2a3aec75d21b11f768e3840323391eae0c7944a86cf02241b347a58312569a3b8c18f2e251d7675990248dcf1b9caf9474390165cd239ec6e53085161e42e85868e3b06fc81a470b9db2072c7f646fda06a44dc0e28f288dcf1cbc93946d78a023c7a163c6bd058d1b4eb3d8e488d9b15642b2908889bb015402d84dc8d775f3418344198832117a344d0171e06072c8e946879dee4022331c0c532c6) (ReplayFast.packedGroup 6 0x2c3058b37168a109459040d18096178c068804b0e5a1c9c0d685e50f2d090608c816a835b06b4025878d09121cb439385a9010639640058dd71cce39dc6ba8d5108d61284bea41ad81a2108402540d18096178c02587930f221a643498711035a066400e800b083e1cb4305860d0c1e1c9c2cd85a70f8e32f466380d11cee090430c80831512346c5954241967e174c59641ad8016107c39687330c161c9c14f83851b45030628f85271b0d012e060804b0e4e1cb43cc85e9294d030602581ad032258d464081910bd203020d6c7330016107c3cf804b0d3e16cc00e800b0e5a182c349860d0e4e17a43ca936f0182303ca2b818b277a599c68a88e1163e2cf42128b308183137c00e872d0c161a4c30687270f2a4dbc32a8c0f054e515c9de84fb15563454024894d072a251449e89390ec6231c21e848f097d012e396872701821e6464487df2c4a58d413596350e4e1cb406087990fbe32240258735257a598c0d682f319e25a820d6ccf51911030602580c12d0e0d1c09d801d0016010430686110bfe1e3cb1093af2c6a0904c3b8d67065a5a1428c81ad0fe90d1e1ed80c0865b349c005860b1cbe379c7358e6d1ade185425d8b2a835b371c0c18e34818303040d6431b91c225120d6c04b027600740058e351c6235043548d7e8183002c20f872d0e66182c349860d0c221c9c06081ad053e368ca5994f52c4250243ea947301a21a64ad19937047506b60d6804b0e6a0e644f541ad809606b2060c6990c161a4c306878f063615fc06089a70e2e15f4a2b40c18f1e012c399800b083e1e7c39a839901810c6e3c78dd700160cb473741ad8016371c71a8d7f1cc236b2025c5ff0fbe012c0d68c892c4a58d4135c1230292172c84241ad835a012c2ff87db068d06b602585ff0fbe06b46449649269d06b61c383672d6904ee005846b08da397a025c5ff0e6a06b4c1d804b072e1f7c3ed831a809706b415185ff0f1e002c20f87df0e5a1c9c61d983b0e661e7c3ea87db003a010418d836b076e38b49d7813b03aa29b403e80570096016c6b882e9093a597209dd83b1c5a4ebc39a87270e661cb4254800b083e5a4c61d80d1003a010434c86a12836270413582e919c2281c3f788110476348c0529445036e12d408c8c230276676c6bc8d851b12078c6d9431b8e6a1c9c399872d09521a6435083d71382281a0d6c5ff0faa1f7c3ed801d0d421a4c39381ad0636322466f964905de29b46c58fe286371c9c00e860d0c2258844ce984114d906b62ff87df0fb61a8439a831b19123bfcb2481ad0bfe0c6c64487d5003a1a6435087bb12810c6e2ff87d501a20074005841f0e5a1a64350860d0c221e3cb4983cb1ad209e46fe89f90c2e0c6c11d461783aa0f3430b95c529ca245a4fcc01d133b1a64350894186363f8a48bc00b008234e465596852d5a5d8a1e5c5ff0fb60f5c350873513d60f2a3e5c00b1cde11b400e800b1cde399c6c686a91aa108de1f58afc818300740058041083e182c737965f1bae37ac6c6846d02fe2bb44a08b33018208dc3fa41418016107c737965f1cce385c6c6817f020233440a0457da66a118400e800b083e39bcb2f8e5d1b1a27e46d343db8e5a1ccc39a872719b612a2081c1032a6d0d1e350869303225a1c1c383dd28aa0bba08bc10f2d121f2a00ec72d0e661cd4393801d022e16947284117803a1cb43938117068e421464d83db0bea1e5452c879887b70d1c842801d0afa17ec62687df199d0d1e08b801d0e5a182c30687270bd21e543cc936f054e0644a2b8aab0b96326a08bc69f0e6616cc48b85ff0fbe0074b1a85cb199d007634f87330b6617342be801d0bce353439686990f8e03442cd85e3198e1a4c695899d0bca12ac2608a07022e1c442828c590c31045e2f285a70b521e4c08b83471cb5045e2f185e70d321a8439a860b0d261834abe99d50d02510c42b811707b5281e34f86110c1e06d4551401d803a17ac48bc7270e5a17b43cc8795122e0e5438d933519e5245e393872d0f321e54255832b832a1a643498ccd2551007600e857d133a1ccc005841f0f3e1cb430586930c1a1c9c2f487950f324dbc60782a728ae4ef427d97b11a2a012447085cd0e5a1c9c3ca8799054e245c7d7832b14dd245e48b83dc803b15f4695872d0e4e00741ca93c30e363eec0948cfd1a4e6394a2c879a803b17fc3ef857d1a5612ac00e8a0702523224b128168803b17fc3ea84ab01a215f4695869f0c1a1844307801d00b6117c69380a51546135e1f88de4803b17fc3ed84ab0fbe15f4695899d0e66002c20f879f0e5a1a6434f86a10d26184430787272cba134c47084d71a1200745538055014a5114a218aa333aa0f641eb879b070a0bba684c21317612a9e005841f154e07146a9457d8d3e1ccc2d9857d0b3658d439686990f8e03442f18cc70bca54dccd498250112596c70984ab0a0a39da66dd6892c5d15f6a5387330e5a58d42bf857d0e4e34242f6810b19b61e62611d3af19c2308a684d6352f9a342439687330afe15f42ff87d50956568cb1399a903661cb4393879b0d321a8430686112c420c743e74d09ac6a5f342ff87df19eb6754a9b4c2384d6002c20f96930082617c72f94ff18453386028804f1b25337e39a860b0c22670c7d04cdb89564aa2667d877199e54fa668c28905063762626cc4d1a62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17fc3ea87750f1e1e0404f80db0a1e55b49e195b108fa05941b183bd06fe06bc10283d9216651fc55d942304de082e11d81cf0fb9036e3ea84ab05a62adc005878f21660f5c5388ff90a2a145c2d680370416036c11d42298016027c2ff87810f1e1dd43ea822909260dd42ab93c32b624994a3795a507960b140db80a51ace136437892f306ca0e5416943658c420fd432e42c589264c941b282c48797002c1de83d907ae5204aa2997486eb17fc3ea84ad001608a4249809f0bfe1dd43c7878106ea25cc49185ad026202ac7fc89dd264a0d940b78aa3083a5d4c1e581fb03d2415a1e5cf07195a0b9c5c08b73170a445c25081391ad90dd62ff87d50eea1e3c3c08375092642cc0558a33015e1f3a055c00b0262622c0db80ab014a0e8e93483a286eb17fc3ba878106e908a604f85ff0faa08a41e5849d095b66bc169449d801617fc3ba878127865694ad8956d0f1e197449185570c4212b4c4581b72fce029424e44ad8016197449185570c4265d41b280872ea65fd424ecd6707eb372478389d9075a2fcc14298ca879708a42ff87d507960b4c1fa83959e760e521fac00b0eea1e049928be10b5a04c42d78ff907820d9401b841d08fa4b0c22e864126963f8a1e5c00b0452027c2ff87d50eea1e3c3c08973124604c41e583af05560fd40db8f07195a029425084bb1d050fd61dd803909c6373a1e5c5ff0f1e19743ea83f10bfe1274202911686c729a41b183d6873317642eb8b28845317fc3ea87750f0219541ba83d907ae52041cc83af33ce08a41ef8bfe873317fc3c087750faa135c1bac31f18f10d1e1d784e305550c7e00585ad296d0bb65dc84e317550b861fa8b1885ab1b3c36d8b2c82cf1cac87a409fab46027c34886950d2e604417081670bfe1e3c16a8437068e609472981d105a60c7c11d42d580161a5434882d5304a1b241ee862306c60e5a0b3c00b013e0b8434898112b4617fc3c0878f0eea0bb41ba85ad2a6e04c4c128ff90112021c30e816706ca3dfc54c8edf097d0dd6ad1926905c21a542dd8be10a1e0e642ff84ad12de0dd4169839587ca2b221bacaaf126a12ec15583e517250bb6005878f0d2a1a441e582d50b761b241ee87370c460e5a170c2e130b108b65b783fd171908a666293f71971027e00595a3013e1a8c34d85af0b56424c4e8981106ea17fc7fc80890f1e29a41b183d72ac60bb4aa6812b0cda08b41918c8e813f002c2ff87810f1e1dd404f82290a1e4b7c931956d2b62654c0d79537026266a423e8089072a15fc32082ed2902674a1cac00b09b508a6005809f0bfe1f543ba878f0f0212ac16983950b5a04c4cd48ff90cb208a22bec3ef2b8908a6a9b8089011606c4c1281af0afa15fcbe4822914ce190422e457f85c642cc3198a670c821a022bec00b0362609426dc2d51ca60bb21cac09f068f568c10542d3839e2cea04fc00b0bfe1e0404f850f278616ec26d9974813f17fc3c08775068e0b4c34e95a3013e0e541d1803302de3b7a1cac00b0f021dd4169869d0faa568c12b813133520e5430e866d14021bca12bd5a30731027e2ff87810eea0d1c169869d0faa1e3cad1865504ae19b433c86332ffe027c37883a3052a00cc0b784be8a232ac41d744bf85ce228c5b0409f80161b2cad185bd0de6117425f85ad013e04c4c12841d176e00da25fc49d095a25bc25f8b63121e234c46281cf0a0a1ab43e183190df20974271863b176912fe5698511177112b65668511175d095e2ff87810eea0d1c169869d2b4616f41ca85bb04ae14541d1439580161dd43c085ad013e54dc09898251ff2022430e96c113ba553212bc78f0c421f543ba87812b4616ec5f087370a2e4af4256849d072a2abc4a3893514fa2fec07a82570cea1bac32192e702de323a12bc00b009a5514ce986f32e5e030c17b802d012a033440488ab0fe6164c2c8827f051625bc2ae825720cd12761d78ba7174a2e8c2e9896e85a7002c1ba80a1256e0b4cc0598a514650d1e1a385fe87330e640ec4421884a15421a3c3cb0f1e16ec39b8eff29920d1a1edc1cf17850e8e16783a28797002c2d68dd51ff10e660b698ad02dd0e565668acf15a62b44cce8aca868f002c16a837485a7002c1698374865b18e49fc432ba0fe5d220d6c4a3035900560778014826f1bac09b431b86be3362179c18312550b462ae858e816b171405a426b80b20b4210ac7290c5d06b607d89f28283072c44a413b8baa279a068c9370fc9030608d81df25a1012e08a84851541007610194a88017529c060800b072a016c02b801d0635002e025800b042a38e2025c04b0bd6529c06094a701a21c9c396813b0f310346a5380d1027717b402540d18e5a1c9c3ca804b0e4e29b4195400b8016529c060c5e70095002e025800b018217d4a0440c18096002c396872714aa17d43cc400b8016502456b804a8017529c025872d0e4e0304025800b02221cb439381950f1e3f6406888d9070e1f2a005c04b0e5a1c9c09d879b281217b484282170276502402585ed0282007484286930d321c540d6800b1c21050602585ed028104eea53804b0e4e1cb409d80c18bda1e62005cd47163a0304005414182164d2209dc13b00960074306861119e61e3c99a8c1b04d60dac1c383852c420502135c04b01a30654b19404b809603442f294a681a3390c06894a6835b) (ReplayFast.packedGroup 6 0x66f439089ba84bf25443078408845b61d412883cd0b5a06cc21a825f0c6102462e585ff0fbe027c11687290e5e51ac2d69889071a022c0488be1018e0d4c1ee8df7194a27b437b84be845b17fc0e785cb013e5d2438d84ab07b61f7c11682f507ba2f84c1289d912e64c7c528855d0b1d0bd600585bd06be58341cb823312a218645b1890f10a61882116c00b2e921c6c25587df0cf627743b5861b045a16ecc8283d117c21a541c782f4845b0f6cba485bd0b5e06d4a9f808f010e4944216906b01ca00d413c83190c1e08b230fcbad17b62f2c5e18b7d0d6e187a105c20b17b11a8645f976c87a300bc01a849714650ce61ad8d611a1e11d4148821307a2239c19c469f83f6294233dc14d029e00cc33d469987e2679a0e7c5cb0bfe07541f881ce8d27124cc4b467b811e10b233cd30126310e36005872f31120e343cd40c5b04a031233acb0115ce1e8c56c466d85a617fa062d5a3018a031c0ec802b010e05a204fc09f0fbe17fa32ec6b717862d745e88bbb1f5a02dc212848f1a0d190e5c383fd16d5027e2e5809e8c830fac57c463b82aa084c83046398016064433d90528c67084cadf437b9d1e61ea04fc09f06f617fc3ea82d286f7027c1bd462f87ca2c5a26dd69d029e0534b3a80870056145c93980e503b10d6e1ad8f7303ce078c7aa435ba90a44e204fc4db013e17fc3ea835a813f136c04f969d278612ac4a844db813e5a749e184db0bfe1f5425581ce8aff26cc5c744db813e5a749e184db0afe0fc4b4e93c3095618622bfc4ab0afe0fc430ec7c11bc915fe2bf83eb07e22e1a2bfc75f2d3a04d42de95b9120e244492e882f267a51cc63c819d2a7e61dc9289103039a15742038d5c89b75a749e187c10956053c0a69675010e00ac28b927301ca076426d44bf80160eec4ee80390b5a3a9a1b1c36312e512361ec8ede8893568ca9b831901122a621d6c49331a5027e2ff87d5013e0b4c1bdd9af06c32adc176c3eb07ca2bda16fc3eb160902d66df81d914d24eb405a425787ca52d458740b585be36946de409f8016027c2ff87d51822095c287871b0eda4f0c176835b091a02d43a78d6913ba3274b1682a906f60de41b08453035e0814769962108923ebc0768ffd0aae2fc45f9823b063266a471483ad187e276205ac129033a1db428781d10b3e5164c64864d07fe07444bf8bd7177e2ea45bc80b51799123604f85ff0faa0bb41ad82570eda143c2de85bb0d2a123445e8beb03a253cc0e8897f17ae2efc5d48b6316f22f3435b8139121e109405a888b1fce06ec25842ed8016095c9e1876d0e36143c2ab809f0bfe1f5460885bd05da0ebccf3857f0e9e22f46b48c9d2c5a16ec15483792862075448784bf118a138c9968407223115fe2ff87d505da07440e7c1cf07b50bb61f8800b04ae4f0c3b6871b0a1e027c2ff87d505da1d3c45e8d6913ba3274b1685bb05520de41b08453035e08146998a5f0b7a08ec18c832518c61b3c6178f9685db143c2ab8c1103a20bb425a9265033a12fc1eb83dd180618bc30e44bf897e2fc42ed88b7115616448f389d923e666a437b919685db07443b6850f0afe0674094945928366324043864d2a6e18bc5bd82ed171a0ea4605462f83a2185a30ecbc117562dec09c861c8aff143c2dd86950d3615fc0058923155e3a5c4e886f70eb9095e2ff87d504ae0d6c2ff82570c5e12aca79462f8faa12ac4a883da89b349cc50281f084af095c2ff83f10faa073e0e783e918f9095e12b809f0bfe1f5425583db09b2136c30c85ad095618bc6f2863180160d7cb0689de8c5f12ac2d685bd16c6243c4298de500160d7c1e6960d126208cc310c3eb17022d5405b8a108c330fac5c644d98c322f045d58b7b027213642d683e5173e187480d901920461bdc250900333523a6a30ec00b07ba0ef4601960d179e109480784051fcd186626c819d0c2e1d2c3188c0317d660941ee961b0d221a5c7148cad1b961bdc725461787d618465b98b8112ce2e1405a8b8889b3124c939851509b215fe63c83d689b3248c5578e972b461bdc26c84d50eba5b3c54e42578bfe1f5425585bd04ae4c7c2bf83f1075e679c15586ad09c6123ca18890f111612bc0588f2503f607a482d457f89560f6c3078bb917822f2417685d30afe48d2307c60d12321fa45b1460d868e182e981858f87d62e1a1a3c3eb1705095e255858f04ae37dc1f883468b1f12ac26d457fa062148c90644db98f2379225fc97333523a5224ec5d9280110265dc8bc116f62f2417681390ba640c2055d9af15a9027e005809f2d3a4f0c05585ff0f021dd4c5584ab001629c4cbb82088157027c2ff87d501560b4c00587810eea62ac20483948157002c04f85ff0f021dd4c5587d52d3a4f0c24e840901563794808821320891026005877508111276005809f0bfe1e043ba98ab0faa0fd424e84bf0b5a3fe41c08a74897f027c2ff849d0bfe1f54b4e8de503e307c4808449d80161e043ba98ab081327742d68c7887eb002c3be838c87970f5c225437faede10248974375853638fa1b2d2fb31290d8e0f481fd1edd0b167df8ff0845317642eb8c7084172eb42718bba83e307a4822416582ca07d40f481fd1ebd059682e90b903e23dda06dc32f166d027e114809f086e17fc3ea80db3142082a06dc2290bfe027c21b87d50f1e29d204fc00b0452)) (q (ReplayFast.packedGroup 6 0x4ec2e58091013e13cc27c84fb0bd2057c3ce95ed2c9a05a411383d708260594072873d0a15089e63c82450f3a59340ce82270c2d09163ce964d05d20e9c37a93ff11a201fc35e872f2e92618421689490b7600d46d097cd065a622c12987c7057a0ac438a8d29067207343b885d30c8507361f78b6682d3057c3ce964d2bda05a40e6822707ae196476f422798f20ba437a97cd0b5e0cb476f83dd0b02251415e96390dbe1c0c505845d1a52368419c41cd85f6187a0b4c79d2c9a0ba437a93ff11a201fc397841f2e92618421689490b76187c01a8da12f9a0cb41298edf057a0b5c694833882bf1c1437f8ced0ce2228c22e815f0efa36543c4816907ae245c49141698f121df40b489670b5e16ac53484a882d329ec1e085ad1279057e37f86770e0a63ccbd981690b5e31e41e5413b8b96027c04885e909e613e427d874f056e3ebc54f879d08ba1c3438286ff0cee33b4c7988a302760734351849709322adca0883d905de0e3c122819b02be00da0e6c72f0b76259c20e81b117360abc113989282770734048809f0bd213ec27c8faf0f3a172c32a84f30e9e2a7ccd78b4316762c1c5978ad502762d2a0e6c091013e13ec2f484f91f5e1e7467681710dfe228c2e586770e0a63cc386874f153e0004279845d056e1cbc25581690b5e13246948aad14ae2acc85b800f2d3a3244147837e82d316ec4b3841d263e255c4a6819a813f05a42e581cd012217a42de85330e3611e43b6850f0792137c13684fd013e0d9c0b3879d0f32193432a873b0f5e243c46298c516422cdc9fb8b44813f0f245928b4f16762cbc04f999d0da2243c5a488c50e961be432a93a684db4f0c38d850f08aa49cc22784cd0996130c5cd81632bbe264c136823b160e2b9458c45338eda143c3a784d994e219b20e6c1690b9602442f4871b278611e4b4e84d9329e050c26d81d10399136e1b0830689b34f0c048871b08f2143c2f484f508aa49cc31781d1098704a4a0d9459268d0d863b6874f0f320de444a42fb97a22eb42128bc2839b506c556416982d2073417d83610155095e367825685f707340b48ad5156e0bd6c668b18839b05a4c1c81d5335d05a6255816905f616f40e685cb0c1d0736255816905f602442f484df09e213d42e584930b7a254435586cf0c3a56e448788c50df219543ce8c791f5e0674209861707ba300c3238ffb083e08cc17a893a82d312ac04885e9039a653c0b442fb8956024426f85bd05f613645d68bd91776172c35b943111e62f0c4878b5d333a222c4628bd12f76130cc4a44d981220becca784ab0bd205a64b78e8b295205a217dc4ab012217a426f85bd09e213d40e68bad0b9650c4486885d178615fc5c794df16fa0adc7d7876b0f3a0bec2c741cd812217a425584f109ea172c0e684d92f9a4c7cc45842d09b602940db81230a660f5c34f89728a673ebc3ce819b1e99136e2468edf07ae0adc7d794810e621dac3ce86812a8a54fc42b41cd812217a425584f109ea172c24985bd18f25f3498f89fb11be231c35387ad122220bc0e684db06eb3dd40fd8d44839b0ad40ce82b71f5e51cc3b5879d0a66613c1ba8135042607320b4c1692ee62ab24b7c32d299627ea196c10928850ca619493f9054e0cb23b8d1451eea3cd48ea81bb30ee43c2005c00b0ee1259e0059584929b002c5174947801628a2380c00b0e01251600598d08f57002c3d547a580161e9211ac00b04692506005944a927b002c82949398016413a49bc00b2c1924d600594b69257002cb9742cd80160b3248bc00b31c5240e00595a691cf002c6fc48e18016304a46cc00b1405234e0058a0c8a63002c29842a980160aa2327c00b0c9d231e005947c8597002c165437180160dc22a0c00b0a81229600589f09147002cce7430d80160c32263c00b098d225600595b08fbb002ccba47cb801631aa3e3c00b265504ce00581328f87002cbe247bb80162ad23d8c00b31351e8e005980e8a73002c29c475d8016506239cc00b13b9028600580a08e6b002cb894131801604c21c5c00b07151cce005975e8e5b002cb69472780165dda390c00b2e211c5600596068de7002cb1646eb8016569236dc00b2b591b2e00595ae8d53002caa046a580164faa34ec00b259d1a5e00592b68cf7002c352466d80161ce2295c52b25e251cccd54659a8860392318c6ab318918be3b682b68c430fac5f2458f96ba2f647c490fe89a752a461c44bf87d62bea204d92f169d04ee09d88a5120508b62078442813f64bc2598c4a812308b404f85cb2e921c6c2de80910b96102433685ff0fbe134c3178511097e241c92e865905aa095e12b8ff50f8914461f28b0c89a70e5433644bf87921ec2204c5cb012217fc1698ab7335d0f2635586b716410e362388593271e55421a9c6970d3a1c42048c091045b1f542ff416587b23a72072c16503e205bc0b6802b010e03920e7cd49305d02460e7809f0b960244116425fb10e10ca116d7490e3612ac6f240918776172c2ff87df039e027c04882b1045a19ec12f873728d616b4b7498890792022c3238a4305c627b47538df71856329212fc22d0cf65d2438d84ab07b61f7c2de835324e6097a1a9c22d0cf60ac4ba4871b09561f7c20f85bd0b5e0f6c4a8825f09a6135434886f12b465f5c28882ef0d5a08cc49d983305eb2d8c486885d16d2) (q (ReplayFast.packedGroup 6 0x246048860087973eac84c81eb21b90f262a893e30a465e421e3d3610f390f06290858a874f15542da4395a53e089496d9768871f013407b803b2ec50dfe04f85fa86eb4fcc49543698236149c09e4361897634f21aec6eb09a65164c6443598dd605ba19cc59b06c10ca63b68894863b1ab4c4a42fb86660bec5fe87d506660cbc5ef82fb0f922ff218cc50f117a498a17dc3330c410b9e1738ba707d231a2173c4ab163d0b8604f85f885bf0c640b2c9bd02c90b5e1f58b54855f0da495793e884772164ba1845a82cb08ec0b2427d81ea12e4447426582f2046c47d85212da9095e64c831c84a712248558ab884a3588c26a86e9197908be2b28bb0841f42ac2dd41cf9d7e39a205ac22f156e083c04f859b04a657ac11785a90b4a178c2f2949b039e02d413e8bc3167618cc68140b5839e526caf585850b7a0abc05a83e9179502d635585850b7a140405a80ab175a095cadc94250e9e0d7c4878f1f17a2214c09a825116ba23cc1999903016e0b045dd8b7104661bc47e893cd072e2ab43bf831e816b140439f85850b7a055405a8b25081227ec48695a3113e222429440b5816a0feccfe40b5816a09944fd40b5914a54fc3bd80b4855f1aac5c78b07190a140478f89fb026a568c1ba41cfa936073c1f5827d95fa09f45c241cf87d616f439f992f120e49741578ccb039e3ec2157d49b15fe2e1c13ec9fb1d16568cb8e8374839f0ad42de873f325e241c92e890d113e57ac2c28501199614a429680ab0c1a2e0421281350272124c3d886f117122dcc63c926925da0d7c2d695a3039e09d63548eae84cb568c6a24257975a2df439f99172959094e117820f013e2adc2cd85e5293652bc2cf83bb0072254468b8bd90c762d3a117c20f013e16a42d2859b0bca16f412b9469045e12ac129422f841e027c2f2825728d216a42d3859b0f4e526c13282750f9e04dc26b822f0afe0cecc17848c84eb1794a348ff284af083c04f85a90b4a166c2f285bd04ae12aca57825384da37bc17a851104761cfc0708253325d09b658183eb169d095e04f85e5295e095c132c39505c202aa12bc20f013e166ca4d85a90b4e178c3d38ff30f9e135c117857f067607c424685af3116041ca228cbd20d508be3e7859b2936178c2f287a709ae15fc0f8971d1f4a095c224826f045e02943c3877b026206da12bc3d9091a53941834253920e497412b422f92965c74757420f841e4f0443086710ed61f7c04f85e30b36169c2d495f90e321b042b083412f3609d493490ae844f51ac326420f841e027c2d485a70b36178c3ef87a7045e0d04113891f2a12094c22d97d707a1089e04f859b1bf616a42d3822f068a0d0494d820f0fae16942f180010fbe16f455b8c7929364e2c0ce971d0b5e16b411382650efe526c1a0929b1bf64e2c1a298590dea09f43098fe31b420abcc1a826d1ee90abe6ad8d671a1e3d3c4c884732a0109f6a4d8fe31eea27ec136865d175909b632185d3039909963d3873907ba515417387971dbe2b1c3a58610844f169433b87870ef6089a129c1b1086e3ed43a78265215616ec397808304a509963bd8e1d04a7240c103422f841e027c2d485e30fbe1e9c38c8c990f0e1e4c3bd822f144a0f1c122c31f282108be2d287df0bc61c643bd859b0f0e5cf47e98dfb044f31e4ae985ad036a0c7c20e96151545083e04f87d70b52169c2d2859b0bc61f7c3d3820f0f5228941ec8493123e116c0238033006a0f44c4599192a4a09f425584f719da024c38c8d6b05460bd417386410cea2bf2107c09f0b361f5c2d485a70bc61f7c1078341044e42ac117872f048908be129878b046a08ba129d0a7048b16ec6e6822fb2ba1f3a113c7d70f0e1dec70e8903041a1f3a107c7df013e178c2d385a90f4e16942cd8dfb0e325cf433f87870f261decae989030e42089c10799b7026216b453390b32821089e38c87930fae089c76287ce844f1e9c77341af8d821a5a0d5ca45335a00da0b2cc1f07be30b20b1cec50f4613249ad416186b2272a0afc4f30bfd027e2e6809e82774a5c4e694e0822f1aec70f409f812217a4a57809e81cb15ac36688c8813f039404f813a81cb03940e884ab0122057c2e5845303a21d3c2f4876d274e242c1c58799022e136a0afc0e503a212ac04885e909e213d4317413b85be2d42072c09f01ca18641f880e5b052027e048809f01ca04ec0af84f909f617a4317871b278630146598163274e1e7414c945527820b6c48092df040a160c3898a7882bf04ec0728091013e13e427d85e90c5e074209dc0e50122027c27984df0b7a057c2e5813b072a058209dc0910bd2027c07293c318f216bca2d879d02761c34a084161965e2c9459d8265169219e4359415f82be0394048809f09f213ec2f4876d065218bc0b083d70a1e05920afc091013e03942e584f909f617a49e1862f18f2516c3ce87050dfe057a0b4d88b07a1059620985bb2982248a09dc3bf0e2a0be2072c16501ca04ec2e5809f012217a427984f909f605a40d78ab707ae0bd40d582090092062c151816b05b604b42dd41abac9a5f340d58227314663ac11b4227a7fe23442a4842d006a43b4a5f98ec835f19fc38286ff0cee19c402498f308ba08242d785ad035606bc4b3841d045e24f20b4c79d0e1a2adc1ae416581ca66bcc6e415f8b5e251420940e58956) (ReplayFast.packedGroup 6 0x2e205dd00b0236005c88480ff028616f42548e191c2a05048d991b9034e5d7448981b910625cfc47496e125a220142b1856723520d5c3a3847b0fee22742948db304fe0eac8c881991aaa02ea0d3d5a3002e46e4863910901fe05d42548f950976069c10c8831100a22d4190863d07fa177a0d3c017028646e40d385652352016c2ab910909be12a40a8919d04ca083405a982505c60f349868b7b027216945e04265800e622c128972c834f005c8dc9109095223ec41288692b463e5425d85da8283005c26f85850bfd02ee62a8f94802f02ec2f391b30282431c08f91b90aba005c8d7847103de1efa05dc1a72016063c8db8141218e047c00b91af237207bc05d8ef902160b4413285572b46431c7ca8df5208e0cae255821e85a346bc25d845284cb07bc08f85db116e22e440f880b02b201a4b7a8452834f05048638017235e46e40f781a7235212dc2b282d0834f069c09a8b5f1cf1069e8db80170bee05cc0a090c7023e070409e88191166203c4138017235e065c8dc81ef2a9e171c05d868d0aae159424f8ef91f2a46a4a7291a5021634dc788832a8283005c8d781a7084e3e5426591b7028209948054141899605048d280172a8e17da132c17302360e0413244cb884e3e540d38141234a005c8d785e715de46e48d9900b03f21574238902a884f005c4eb947b0d263cdc0a097492349069e0a091a5002e1464c03900b034e46dc29091b30902109c224c9d728f61bc4bc444278a32601c80591b9002e46bc7ca8df5153646a40a091a50a32601c80581a7236e14848d980170822109c2ab978b2e59109e28c9807201646e47ca81f9002e46bc25d82d1a9f623ea0d3d807201605048d28017235e179c8dc91b308e2069c7ca8df513325d248d441a7820a08044eb947b0de2616cbc44141883e0b440a0996f0bce39e20a0c2d1201605cc00b91af034e132c21395a31df23b3c0a091b70bce46e422491b2884f005c8d784cb034e11ac7ca8df509d2225c4498873100a109c00980cf03f246e2265c4b528f63e5425d91b88703072ca6b978685a346e4c038519002e46bc0d3846b09b23e546fa81f909765c820d3c4a104c9005e08985f10bd646e48d991b702f215740d391a50a3e11b42658d352016431c2679677002e21d42538265b23a3be20d3d1b90be246cc2ae85eb236e142c20881a720161484aa784cb218e11d4c8e91bb1df2557cbe081cb0f8609940ea81f90dba3e520d3c50b082217c48d991b90bd6044c0a8818f1a6e069c26c8d812ee2431c27b87731a6a4c9c23a96170cde46ea0d3c1132372133c0c7850b082217c48d9855d02f217ac0a88f9505a2431c08f809b01be651440e8825043e07444148869233a1d3c0d385db07023e141dd84b50a96001a168c50b0226063c69b827f0822016c23f85eb0be246cc8dc9807024665a428c991d1df200ec07782d108ea46ecaaf850320d25f043e18037154a14e411886450d46496422d450ba37217c48d9855d02f217ac8db81132352119c265900b099e142cc0384d90a323e54b3b858b097a005ccf288a68a17044c8dc85f1236617ac8db91a908ce132c80584cf0aba431c3da8519207e16da26ccf37300d133e0ea97ac89971574290811b09b258ac0fc81cb0995050e88484a90bf617f42698142890b1044bb84143a18e047c88484c3236e46e40a18ef904b202647234143a212130c86384852372050c27984cf11d20e9c8d444cfa21203c42294143828612d426788e9208e46a42668f94899f047c0ba80f11f2a133c8d485651056004c68240bb9d9e070c04c84a30ff602ea27bc519236e46cc28f91a52d3a5d242bd44db8386026496444d98a4240aa26bd0c709a736c4a1f84d320161694c3b44d3842250fc2fe91b909ae134c83e81292a79135e0bd943f090a36c426b84c309521364690907d1abe26a42b28811235220cc02d821901da3eba26cc74f0aae357c83e856d0ae61362179d1b3098612a41028f9501e20bca26bc36b1b62134c83e8129287e166cc9144d39b624ab480584c30952046c26988fb2d2e155c1d28367081645cc5138199236621ac9c691a9234a497cb0e938489a7402c0bd84c3236e12a440d88311c4246bc8dc87bd04b23e5477c80a52a3d132e7ca95a31df1130e1088ca7236e06f4863919d2e0236c2254c1e923711236a5495a3139d11560ba817b20fa52a48054453ab463e52227c10b2552097c0e883872339097e0ca810b20166474863811d038246dc8dc85eb0bce087c8d791b303aa07440bf847106d6097c09f8d35101e41f440282031f2a37d462a425f8a3265bc061802f04be031a224c55d1b390a9e1538a1e882725847ac44098dca2aac1a08716860313ecb2d415f8b361db43ef815f274e1ca4180879d032a1d3c62b857908165cec0ff93c112010c062cd876d0fbe057c9d3872906020dfa1e3c59b0eda1f7c0af93a70e520c041e3840905b6027c92c4409878e166c3b687df02be4e9c39483010f3a192c15193c303162aac04843c782be1f7c1e382db0e3217ac92c43c782be1f7c9d3874f0b360f1a0afc59b0ce219f45ad815f0e364f0c480841302521022210cce317561004619441d977610845e844138fbe166c65f867d0cfe19c450485fb15524e7a204cb8b013d057e5ad867d0cfe19c42cd87df1392057c2ff890b1555)))) (q (q (ReplayFast.packedGroup 6 0x11f625d8f9e88ab06f4b9f40bf824202fc0b544538e4a4012227cae10279109e1a8800c874f0e24b0d4321ab3a5432179d57911c50b46b8485e084cb4e640ae425f874205d4a88416188fa2284324862a817315745184017844a5d4a00ad8a9074d003e1b581d0801b005c83e800d02e202e48d9817f201604840b5800f002a069205cc00d002e41f405c9109030205ec8c8900b0242058400680b92212005c83e817b201604840b8816a81730054863800d00e2003c8db801720fa015c2f891af237202e40ea821d04063e5425d90e3093e128c8d28ef9018600bc016802b11ea3e7205cc00f002a06940068171002e05b483e4015801a05c400b907d002a02e48844015802a155c00b907d02520034038800f030205ec22a82f32322402c0b0c595017f15cc2b6872c802b005c83e800f10ca134c884400d801e003488484d702c202fc00691090952003c26191b9002a069c7ca819d033d069e07886730f7900560078015236602fc8dc819d001a442426184a9002e41f40b0819f1f2a026c3de84bd106246a44139593023206820cfc1091e790586007819d034a005c83e800f002a46cc0c6814380ae05ac018897c817f003c2fe800d801e005c83e800d017e031e0ff81a4817f00548d9801720fa02fc9c390c6817f0034007991e801b00548d991b90be246bc00b907d001e46dc43290c7018e402c0e0811d017e07541018f951bea026c25d800d019d031e00b961f20f9005600b907d002a402cb0f80c7001e005c83e8015201626ac0d24141890e266a00ac585001e17ec00a800f236e161400b907d00ae29648dd84750282155cb6f90c7025207fca2c4141801e46dc00b907d10ca431c0e09503023a203c41395ed03aa080c0d0809b1f29005600791b7002a540c86380c7002e02ec83e40c7801e650a00ac585001e17ec8c880c71df2003c8db8521103222c4bed91bb102a20fc00b907d0312042c0a08015090e2aa44cd827f054245cc8a9805106de5b6cb6494f70c26469415e9800828346440638ef9002e41f400791b7103222c4407882700da0f042ab8865218e070408e91b92b4630c47ca40c7801e46dc290881911625f6c40888331166205441f801720fa0054063806d01ee03bc1e091091f2a155c1019063237215648d440c7a376121c00791b70396005c83e80c7221206240898aa913360a848b991530b8e17241b796db094e2a32063c4a9043100562c285f7001f005c83e800f2366179c2f196b1221246e48d7900b095205040638bc702863e5425d80150ae246a4232827d1172176a0a1c2050919031e0a0800f2366179c884801720fa5ac4805817b0bc646bc07f84a923720864418887b018e16542cc8571235212dcbc197810db246920a0c557018f003c8d985e70bc646bc00b907d2d62402c00a8f952e4e2f1c88480ff0952431c08e92d10a3205ec10c88330ffa178c8d785e72212005c83e805707a2568c7ce8d64802b44248dc801720fa063400a9729218d00560bd81b91361003e00b907d00ae161404f85eb237200542ab85592352587c00b907d10ca431c8d78471237206242c2900b007a05fc08e81431df2042cad1800f1f2a37d425d81f32a1a202440987f3018e09fc0a08d3732de04f20a1c03d002e41f443290c7237246bc0c48ecf037e02fc0ea821d0406003c7ca84bb2a1a5ce440491a50fe609fc69b40bf802e53b483e4015802e41f402b8585013e062400a80b983fe506a00ac0bf002e41f402b8585013e17ac0a18ef9002a52a405c82031f2900568638ef9235e11c48dc801720fa06242c2900b02fe0474b1585190a4a65bc28d80151f2a0414101821e802b047404c84bb03e654b400a97350e86126c2528809100e5d244368813105246a4c59819f02c211120a1d0c7002e41f402b8585013e17ac8d791b92b463e546fa84bb013607cc06788091156050c805817f1235050e00b907d00ae161404f85eb235e568c7ca90c7237207ccba5802b017e06242a3805f2d3a151424a8a710de605aa05fc01720fa015c2c2809f0bd646bc23891b9017e042cad1800f1f2a37d425d991d218e026c0f980cf10125d2c06388ab00560504ac78519089e162c0c291908283402c12f803d02fe46448ce82e315021fca05fc01720fa015c2c2809f031202fc10194a9283623fa05fc01720fa015c2c2809f1df23e5405c88ff017704a40ff8b8a8173005c83e80570b0a027c8dc85eb235e12ec23894a92d3a26ac0ea8545218e469425090e2802f054400b9109028612a405c91af0bc646e48d9855d013e01544c5820d12ed02e605f91b308e202ec7ca80b9002e44242548143013e016c64d91a90a32157cacf9676817f02ec7ca80b9002e44240a1971d0a7a46e486384bb2a2a15948d49525114a11ec019970c8177568c02a80b9002e050c77c80bf017642da05fc0550172005c88480ff09be05d42548143043220cc3fe80bf2e8e46942a29749235246e42ff88e92e3a431a05fc0170286026486380bbae3a027a05cc017221203fc0a185bd02ea12a470c8e152016046c05d8ef9139e08649688831106620dc402881b0ffa204443888992cd65a5c4d485010ece0d5c47b87470fee1fe4475889d01723e5402a809f0b0a14a423584a11b665d1c05f883909de004c3578f7b315d02e6bc289e32e6a025c24d84a52712) (q (ReplayFast.packedGroup 6 0xaca29ac6212cf6027a15bc54f0a6a1532047c2b7011e1722319c0b721e505bec0e949b02de05b4502854f0a9a00cc04794928c5f215466545118b2a141e283926d32c2172c2528511030e506a246c6f506661232315d5eb02c90d8e0da83628c431694a78461f8b360b8230ecc672bd60fac66b415d82ea4ddc0ae4619831a15e230bc5e70169184e0c688e0815757ac05546118bd217b42f282e08c1f605cae389090a1219b4056802282970cbc006412f8d3a052a011c023025d132e01184ca86ff008c1bf409180460242170c02305c1102601184088633008c18c41ab804606aa0b4c02302d1027e011809e816b008c05a43d180460f42025c02300950ade01182b68c1b008c52a439180460e4221bc023086d178601189c88bbf008cc9640438046010a2e4c0231fb1171e0118fae8683008c1a0434580460d122d7c0231f690cee011833a8b43008c72b4597804629622c7c0231325160e0118dae8b03008c5124215804608522bfc02312ad15e601189fe8adb008cbaa456b804626d2040c0230101159e0118d948ac7008c676431b80460c6a2a5c0231179152601193168a83008c63c451b804625f226ec0230f9513060118be0889b008c5cd442780461eea1fdc02315550f4e0118aa486c7008c551432b80462a820f3c023299906de0118a8e8277008c54140d7804629fa061c02314ed024e0118a6880fb008c9a1407b8046294a03cc023149901de0118a4880b7008c47840598046241202bc023147901560118a32806f008c9624029804600da013c02301250096c349136804700a402a805b00461354012805712e21f6c01340578046016c02a80571511009e21381d100520f4c02a805b004613545ad802701ae0f3cb77813a80af1f6c014c05500b6008c26a8b5b004a109c03c807700f601f401495eb095625dc4b889852e3e015c98184f712321fa42e5992f0e7e25d2014c059084e00944c08b5b0955008e011802500b201dc02d805500fa00a44b185a1251e13f2014c023004a00a403c807b00ee01f4b8f83fd12d1015e012856680531f5402c807700fa4e7427e402380460164213807700fa06c4003898b0a1e178c93a84fc8047109c03c807700b6015c01185f10af60caa011c025084e016c011805500ae00a4a8f85e90bc6081c2bd897714ae1524897855d192d00a602c807700fa62a427e4025836e0fec7dc81e7089a00942f5926d00b6015c2bd8a39084e00a403e8c9b085a29bc2e08a3e804b008c03b83fb0186079c03c802506c649b40a4444d83ce0fec7dc81b700ee008c061926d1936152c1b141e787f6016c02a86ed00b60fec4c780552fa2015c0db857b03ce2a4c3d884011389079e02d83fb1f7206dc21380570bae293c9368a870b82079c2f590972452159485041e7836e016c02a805706b641642ac855d03ce3d4a1fdc1b700b201e403b8025004601f406184fd07f611342fc83630b9605221fdc07d00b201dc27e805b00ae06dc2bd81d500f60fec3b787d50ed217fc9548a0e87f707541fd444d80f201dcbb241b783aa01e403b821f036e008c03b80c300f200945ad82e72bd6293c2eb83630b4a05220dbc023084e01dc06181d500aa015c28d81b71f7217bc94985e319363b6a0dbc1d50a36008c03b80c300b201f427e842703aa015c02a81d916b6009401181b7077601642d28c9b13220d8c26080392bd6138c53543fb898229ac2ea8a92867f07dc826405980ee01642138079078e0caa065c5412579016621380cb067e01642e285c3146a1f7c949433f80b601549e5405980b61c6c02c9689067e109c255897112ee109c02d88610fbe25ec949843d193642d202cc059084e2d6c25584c0867f016419f805500ae3db42d784dd0b5e01dc02d802300aa015ccc080c319360d8c226857b0bca27ea1b1c42700aa015c66a837b038a582a02cc42700b2057e0af84aa80b31f5c02a8427067e01e403d807700fa5c7c0128023036e032c52785c50186015c50d8f6d0b96326c1b183bf00b20fec4ed433f8fae01e403b807b00fa0cfc2b585632e3d15ae19f805500ae07641f589688acf109c2e2896c867f015402b820681970cfc06588f9004a008c02a80570ace06dc0ec89848acf032c213815f000d0cfe47c805b00aa0cfa065c8f900b60154065833fa796299403b842700f2087c02d805500ae12ac2bd85f10be62a22065c8f900aa159c4c2950914ca032c47c85d90baa2b143708a90819723e4213821300ee008c02a8f770196030c52589d51dba0cfc05b89ac8acf06c447c805500ae158c10389848ac7015402b81d88ac3429c2d9454b8bea152602d80570a8f491cce892308a73428c0f58fb2867f0ab419f86e5280914ce8c083a1238d095e372825680b3016402a852d8dca0c8a292cf8709724612213c42712be0fac499451b80f201dc10f4427884e1f5c4aa44278ed21f5421394bb1259109e37a807700f60bdc197842686bb165c3a686a506ba2562288d571291e15342bc8757062d04be0978ecb036d142e1f58b7289ef30a462844d79f2612e48d544d3a0f246d42ae91b0899f074458144cb8e9e2a9433644c3a30e0bf48da44a9b0ba116a186c4932a121b8c18693bc8567128415944a58af6315c283993d1919126e2a28e72892b0fc41f18ca2815f0fc463240a1814202ba246c34b0019) (ReplayFast.packedGroup 6 0x358c5108303009a026c715863d13ca201c08c81210fc600f46be401b826638cc00d806f8be2371200dc1331c66006c9c394a91b5638ec6be81dd048202aa00dc1331c66006c3148d7c803707541b08e2b0092380c07e81331c66063402e8241043220c443d884506de146471d801b02d600cc7c2401b831a181c302855700de110c2238e3d00e612f41348d631be20a6c00d436f80ba075410c8833102220c443d818d0c0e18149689581023236ac0b582050aae38ec6b184bd088d0d860248e0301fa04cc719818d13ca15c44df97c3023204840b685191c6e35f40ea95d08613077405540d18c0e181423380d085fb371402484071c0508ae20897c12abe5d4c324822b281619ea134c6090c0a09a2099c0491c0604cc2038dc484d30bf4133413388fe0124701805d0c12181c0c48aa90176044c13f8dab04d253b45c594a90aae00ac08c812b1afa00f40998e1b0b06289c71e8df108ea01441848d6301e6026c9ab43098c121b744268e2a826735f4015827f0c0a180c0998e3d054205046ee8df106de557417b82ff01c6358a099cd7d0056155c6d5847f0c0e181423a86d911aa235c43d8811107a110ca8186e11c5638dc6ee8543026509a605d8dab04fe06240248e030c1218141018d6301e60c0c56e8809109221fc1338df1053241a470d86d91c7901263048605009211fc08a83091c360e3c6e281891552030c6cf827f1c7a37c41b08e330db22354422839d04d10d860c4836102d61ccc720438f80920c2404ec09d1c350d860c68619018609fc14e8e3d06c23772184c2a30e090b2602e8590813b084404e41878aae045402e81870bbe030c0138e1b1c7a09fc14e8ddd06c238cc152c4750d421b62120c1c5037234fcbe68daa813b10146e2407d91a637c2024c09d05c202746e280491c3638bc0c68481048238f41528e1d00fa358c0868d3f05921b2c0b542c98c0e155c2b88e3b1c56360cacd97808483063407f805d0c12181c14984730592377414e8027135e04346b18d3f009a00ecac4809702ee09043f042c9852600fc0bb8dcd2c3e36ac6be86e1102e0b2204ec0491c361814301809d1c6612042b5807702fa38f463f829d1be237741b0949b2c3e080c6be8d6306de0c24aae4361807e1814301806f02ee35ec441409d822206240248e1b1c5e0174304860508e20d846cf80271be209fc152829d00a238f46ee86d9007e235446e88bb00ea21143f680f504ce34fc6b182f7013a080c07143618c0e120c23b8e3d1c561b6446a887b2fe238ea024ce2f0c0e18140c582a306c2012469b84811c560e3c6e280bb1b560aa451082031ac50e3e10882e083b7076c05543619c5e0174304860701da0444083810d1b8a358c69f804d012e00ec1b08e3308e21c5c38d87e51afa1f840e281191aae0e3a1b0c18b06c235f429f80be8e3701cc0868d3f020e358c04b81111b8a03b471787171afa0d861b08e3a8e2f181c30294a92c3e07542ab87130e9e0df43798e2b0886566cb7d471383aa4a440e8851914291c1623f811500911bfe23686d08dc31824301836f047d1b663028603052611d433346d18c0e180c291842a864317cc720417d852e01da0bbc5711c56014c02e806f08d25daa038c0ff01fa38bc70182970af101be30386050aae15c47158469088501a614182871c0615ac71e40638c0e180c6b9805f8be238ba02ec05d1b8a05d46cc817b1afa04840c08e1b030638cc03881710c0e1814301961f017e27942ab85190a7e38acb758e2680bb01c403786070c06017405d8d9902e605dc6be8e1b300e1b4428c884310f21b6202ec06900e2181c6d5805d1c3606140be81771c6635f46cc94a92c3e38ec0ea82030aae15c46b18e2b097a0c8202ecdab00c60174304860700be35f40bf811d1c661b8446a86ed8fc2026c04c8d630dd7568c69f46e18f2638f4038806f0d9b1814301866680bf01c430386050d9a21f43708d992c3e017c2ab874f06fa110c3798e2a8dc305e471987911c811b36038806f0c0e180c41e88710d9a017cb268d990a321b660bc842b1c6614fc71346cd8c12180c1b583890d991b46304860332d2236c1b586cd847e3772361cfdb03da3f32356c30f2fad1a5e0b9803d009e119c3b245bf836a008a1b2c3ff15f90d7633c84872bd60d7434b868d0da21ab45a88b3b0e7e6674a0f83650b7e5ee45a4890f0caa2b7c445993118051aee2ec85d516850d762e595eb0cf20d744f482f486bb57ac33c85a50d1a1acc35d876d06b91aee055874d168650842ea8ff70c1e52a43b58b07131a2d2a359c5a51fc11abe1be86a48d3b3fdc34e944e86cb1ab41b2941e890f17343a884870f6e1ecc34b91ed0d53178c31d44878d2a1bd43ed86a90d5e17c408984fd090e3f742d946af8d521bd43e886c30d8e1acc2cd85a50b4e398c72a98a30d5e1a3433c833316922cec21291a31f1a12f4c0b8457233d1ace3ed85fa8d5f19e456f46a98d8e1b0c3ed85fd29de17dc3ed85a530562a2a353d98100ae658234fc1b101251a5e271868d8cf257ac597467987d60f941f880ab21be2bda33ac0ff096e5b32339c52103965542337c11f129d197603c809f00f5196658783df15fd192e28b80288c87027c08a86008c834c8c18d463b8bd6027a2e4c0192d510d661ac949b295255c22a7c5fd27d25f344e942b388d6))) (q (ReplayFast.packedGroup 6 0x78c71d40218f1a3902008c0410036366443b886f10f2212c4028819008a3714008846100e611b4235846f08c638cc7178e3d1c56008470180711afa0334084810f1ac634fc0ef89e32e6a0bdc17f84b51a0237c2038c81b0036366402786090c0e046c03887e103aa077c04a86dd1ac5033600d8d990c1218140c985671336386cbbd8df080e3006c6cc82412d2e26a41d487931c350086008846f1c7a11ac717846d1c6601146e288791032006c6cc805d0186064c6be824106d2178c71b4011808a3714437881b10ee210400d8d99002238cc02480211afa064c06680ed01fa03fc03881771c0638bc6f88dab0096097c70d40cd808221e40088e3300363664027805d00ea04840668e028243006c6cc804f00ba21e4020807504fe004471980211afa064c43885791c5e04846b189af091238f4702828d1be2377418795488243004471980211afa064c0228dc510e61ffc437887b0082055c7158121021a34fc28e80971b565d1cb8e81c91c6d055e3038605037100860208879008a371402480111c6621bc40d887b00363664027805d0c12181c302811b0fc2061c03a8157019a358c70180971a7e04340108e1b00960cac717847b1c5606e625c84408043006c0108d98830f01146e28879103221dc420801b1b3201ac07e80f701fe380c69f8e2f0482012c4d48e1b06d61b842c68ddc82af006c6cc8049009e017403a80cd1c06041c00d8d992d2e046c0ab83a51c3637c41878a232a9238f41468ddc819b0a3c1488e1b00d31e4c71e4049803607846cc4011808a371443c8819003636642c280111afa046c29181871bc50046302801b1b3221bc43d81a91c56010443c80451b8a01246d5881b100a21dc45d8841009e017403480870322386c36c8e3d02ee01d41458285051e37746f88e03044a228417b830f1ac607840ab8011019906a62af8e9282ef1824301806b01fa03dc7018d3f2f26269c15e823d1bb901a643780451b8a012443888a900d2146400d8d9900ba05962c5809d8aba38ea034d53f1b55012640d801b1b3218fc71d404590ee212c020809d008a14640348e330a4635f40c7953f009236aa034c8771096027443987ff10f221bc020801b1b32013c02e86090c0e17c4717816501da0444082810b00ea380c6b18d3f00d20a3c14496f1012e37c470d8ddd057a1f841d3811b1af905962f88e2f032e21dc425809d10de21ec020801b1b320484715978d1c75048643c887700363664027805d0c0a180c23d8c9304fe01d407a81011ac6380c70e8d7b1c79027600d8d990c0a11b4235846f08c638cc7178e3d1c56065c08981410c1a140c031cdf11c360a046ee4045808a0c84719404990de006c6cc804f0c12181c08f86ec808b38ec43888a90036366402e855d0b15006e02e86070c06006c71380491afa0484b0f8557013a38ac4f28e3308da29cc0248d7d0242018c022409d808a01246be961f0aae048400d8e270c0a180c749887d10e2213c031c5192b1d012602280bb1b56006c71380410c12181c08e80490406358c026809b0fc221bc37f8e3300c6149c2f38e368093011400d8e2700ba1814a768557009221f44548e931c5615c4719846d0a46162a024c045017636ac08e801b1c4e0104304860710e21bfc71985711c56014c3f1809b0132358c4928d3e808b05dc6d58e3b008a35f4b0f809d0aae01247154045808a05dc6d58e3b040a358c00d8e2702ca38cc2368dc500ba1b4443888330f7a061e12082e082ef006c71381651c6611b46e281771afa148c368956f2b0105de00d8e2702ca38cc236805d0c0a587c2ab809d1c560a6c116409dac3e371404e80fd01fe380c7178479030d0276b0f85570036389c0b28e3308da01146e287130e9e1bcc1be809c82cb38ec0c681772e5236ac6e2961f1afa06e40b58119006601140ea801b1c4e01741648e2b09ca11ec25a81a71ac603840d4823b02c90b2602e86070c0a180c231844f0a4e38dc2f18e2f1c4212dcb57883082ef01140ea801b1c4e18142ab85711c7638ac231822d10da22dc2ed8e2b096e04ce71785ef1c81012600d8e2708c61814116886d116e01140ea8dc5040a358c25e82d0808b3714a548d7d008a38cc9c38dab1c7606e41844045a95235f400d8e2700ba11b429186d110e221e445488190b1656042ab931f1b55006e09994a9003638bc0248e030c0a180c17e94ed171604ac02288bf107e05dc71e829108e61bdc3324177805600c40198d7d06c2386c2d0828f0dc25f7c6ee404582660bf45c5812b005600c401994ed059236aca548d7d102a05dc71e83611c361684bef8ddd008a0e3eba58d3e86c3144c49e4177915a04cc17e94ed0aae52a46be803d0092380c00d8e2f02020174148847302ee164471942c9826652a46be803d0092380c00d8e2f0202017405d945b270e4c7c6e28e1b1c66155c1478471059222bc45688411176269499f86e10db238ac0288ddd1c7a005c6f841339c76006c71781331c6611c40ea80491c06040402e83611c5611dc20882fd0406358c18184bb0c7a202440688ab11360c5cba484ed0eae146437b858b1c7a155c22d86450f490dbe455859086c3006c71781331c6611c402e86072fe2156414dc87b114e1642099c13305f909a6ba48e2a8267075400d8e2f0092380c30486070c0a02ec1018dab1c76) (q (ReplayFast.packedGroup 6 0x159c07680d104d101960d480111c4e017428c85451c6e019469f80671b8a012407b81c9043220d4455858880cf14640088e2700ca34fc0338dab0352000c23f801b1b32017430486050c06044c0c79969004e0dac13f80891bba08fc41d8843108a22c42c584751c7a18348348e1b050237c2044c27f035200fc00d8d99009e0174150829d1c7a380c07c842280cf06a401f801b1b32013c3048607023e02643f1881d0266037a032c0111c4e151471b8519035200fc001847f0036366402786090c0e180cbe68dab023e01946e2818f143a079ca8f94ef1bba09fc04a82bd311d019622a806d1b2d011623389e100bd00fe00180111c4e006c6cc803d007e00ec032806700c235f46ee8d3f143a371402480191c66011428c809d188501160088e27000600f46be803f1bba00ec69f8019021e18141bb847f13ee10d401b90bc8033043c23f81930a7e27dc01340038022389c30280031c66006401e83771afa14fc3b588a4803338bc0448dc501fe0044713801b1b32017430381031a7e011471d80191afa046c0e292d104321464418887b147609a200cc0bd0031011600d8d99011201146e241038032040c00c80891b8a006c6cc8d6303be02f46be81091c6e071c0904109800638cc71780111c4e006c6cc853b2e9238ac08485651c75048600d8d99023602246e28d6303be38bc07f80111c4e017471095d11062146443d881b2cd6155c0a981211c55054e232815682435e2ca1040bd800638cc00895471c4d00660448dc51c5e006c6cc8dab023e075c00c8d630136066200ccdab0032025404c95a11a7d00660448dc5003636640eb811f009e18243038019105a1bac0dd81a08113004471380031c661204717801b1b32013c02e86090c0e065c05e8dab023e048469f803b01f602643f187e1101e054c6b18105004e09fc04487ef1afa1194a9d8b5f1c55054e00d8d99023e07ac0cc40898c0e182400d8d99017a36ac08f81211a7e00ec02780990fc6211c71780fb0022389c0018e3309020174044827f0fde03342398e3c8243000c71980111c4e12042b681211afa14fc30d41218022389c0018e330bce38dc240856d0216006c6cc80bd1b56047c027805d0c12181c01e81c1024214642e4809502a6155c71d85651c560c5c9508f110499054e00d8d992a9e38ea090c0111c4e000c71985e7090202f4726946b0b7102f605e991d1a7d02f60018e330022389c05e853b1c6e146400d8d99016635f408d8197090238bc027805d0c12181407d81cb070204f46b1880f020a275c422802705ee09fc13396ab1be211cc8348e3c817b0044713801b1b3202f471d856504d102f600d8d990022389c0018e33016635f471780bd04d204263038605152d02f60088e27000638cc240801b1b3238ec0fc84491ac502ce29f9806800738bc0088e27003636640848dc500060484059811b023e054c6be8dab15de02f471b40b38006006c6cc80b31ac607e471d40b39c5e04246e28003035205946d5805d02b235f4ad18d3f28f612d44eb81210022389c00d8d99009e02cc28c97490d2502ce07d84710c12181c2c5962b1b3a02cc453416582b235f423881652dbe38da0b2c5ed1c8105660088e27003636640b28e3715de05620b2c1210036366405e81599b5604ce0f78e3a817b063c238805d300e65a428c836b017a162a090c01b1b3200ec69f95a31ac607ac0c340038212371471780111c4e006c6cc804f00ba182430381211afa000c57785450936563c6d58d3f023200ec04c87e3103a06a40ac40038212371471781211afa063c238801b1b32017471b81330006047c6d5980732d214641b58165017b11c40088e2700363664027805d114e22a4456887b0ffa226402f8e2b08ee06e40f38d371a7e03b4088810509464cfc7018d6309de0cc405e41b9915e2104458801b1b32013c02e86090c0609fc03a823f0202377414e8e02826738bc0848dc5024235f40c784710022389c00d8d990266358c08281a901be59dc41085191102017c715861b1a6d04ce71781091b8a04846be818f08e20044713801b1b3204cc0cc803f0076377469f810b0352037cb3b88210a3209f412584771c5506a600d809d1b31066607a80111c4e006c6cc804f00ba182430387e302ee207425a84b902b238ac2ab9420830f64746d54121824238ea0bbc6090c0e50e2099c095012e0e3a090c01b1b32046c238894e821308442c282e080bf181c302855f0885004630386030022017c719846d0dfe10a42158d7d0a32147c71b81091c5e128469f8e73013d042602f8e330c06181c008846d0856147c038c63b1c6d01a634295790351017e099805f1afa0044020801b1b32013c02e86070c0a180c6b985271c6e01a470d85e71b8a03fc720878d1c7a0a4cb2b40698c0e180c008805f1afa35cc2938e3700d2179c6e2406980d203fc0cc86070c0600442358429094234fc020801b1b32013c02e86050caa595c13f828705220a346f88e031bba0434649839480bf004430386030326008471e846f0856146402f8e1b0e4e052202fc0211c7a0a4c02f8dc50c06181c008846f0856146421481930082006c6cc804f0c12393c0a483711b5604640388e2f09421f4c69f87e32b46026c6b140718bc616d202fc6030c0e00440108e3d08de10ac28c84291ce634fc250805e808b) (ReplayFast.packedGroup 6 0x47fa04ac01d2246022404e91f5017e146404b8094817f01d400e912323fa07540ee96ed21b1025604e91f500c601d400e9123043220c4413961f1b9a0252031c075003a3734031409d803a448c0c185850a3201d403891fd2c3e63ac04e91e508ce1564bee88a7115a21ec44c8445087e10347c291ed01fe13b433a865f085a120c8ff409da8424e1492f952f2c3a43da03ed5a3060d01d62ab8071003a448c03e91ed0bfe03fc2b8859523ca014c232809d204a00f40bd80c700ea221405f40c7803a448c04e902502f601f42ff857123ca16642ca818d23da155c8fe827f004e033406781e9018d033e00e807d0bfe4e1c03140cd803a448c04e902502f601f42ff857123ca16548f6855703aa031c183810d2091031e038801d22463884418887b017f5e0cba091dd017b10347ce409d80fa00742ff85950ae6229203ec01d06fe007489180890b2a178c8fc807d270e069203ec01d031a02742ab809700f902768918049022d025e0c6801d224606040bd91c7017e409203ec1d500e2007489191fd043220c445a85da80e3007489191fd00fa40940bd809d00e2045c044806f0ae202f48f281d5097a08647cf8831040a025a05ec071013a12d48fe85710bc6479425e8f9f065a067a04ec4b5003a47f404e837f309a02f401991ed2e5a12dc8f240bd80fa007408b809d224647f4b76830921b1027600e84b523fa02741028f9f097612f48f691e508f2115c1bf85e3302d02760ea801d224601f4812817b1c3e01c404482191062025e4138095a04a436408e801d1c3e068404a80992a3e3c52038c01d096a47f48f685ff096e01c203ed4a92d3a01bc29e807d1f3e0814ae3408981ee03c402e8f1480df0dfc00ed1fd013a47b40378089097600747cf408980de52a403789ab21b202748f691fd012e155c0ea82031f3e03d4a86880d10d2176a037c097204a022403781ff21b20b64759406f811240940c4821f02163acc03740898112025c2ab91f5013a47b423891fd204a02ec86c811d2c5663ac28c9749017a07d405540bda3fa02748f691e5096e025c04482030722135457d83df1615027603785eb323e025ea768865011247f4101961f23ea075486c8f9f013602742f58096813b4364812811d23f23304bc79502812f4364812811d23ea05fc7cf81d523da03d425d950d1012204c04b81d1027a1a3428c978b31d5025e1b594a3000e2b8a044d1fd0be247b4044886521b2025c0ea820309563e7c04d80f5097654e4067880710520f940d14097a93602262f380c71716179c09481a480fb47f425a84bd00e313948f2406f81764362033c2bd0919019614591c680c739fcb4e8e1e80bf40942f591f919925b7202ed5a31f3d01260de953f21b1011625a84b928f63e7a01fc46708da479420891dc804311cc23891ff0ad647d200dc129040a516200cc2052951004614e80768007004471981a90036366400c8d7d023600fc001804f0c12181c02280df103a1f8c01080952a3e34fa022c05f002238cc0d480191afa000c00d8d9900ba01246e285eb1c7638dc0fc81ef0a42358c6d58045014a1b747154021802238cc00d8d99003235f400188110041017e0088e330352006c6cc80191afa046c01f8003009e182430381d501be207440887e3012a547c69f80218ce601c2008c0191afa000c1908dc50482008469f80f700be0044715801b1b32017410c8e3b106215947bc405f8006012403740118022389c0108d3f000638ecaac801b1b3200646be811b007e000c02784b5099a358c077809703f205da010c05f0022389c010853b1c6e146400180191afa006c6cc85f11b8a38ec2b2972b1c5603c4aac84cd1ac5017e0108519003235f4001801b1b3217c46e2804904822d92010c0111c4e000c7c2802f2a3e000a00cc0111c4e000c23f86090c06017c0c9853f00ca008469f810f00323e1421a80271bba00ccb7b9855057a3e6c11e95330199008603180111c4e017c29f80211c7a11a4715970311490086010805e80c7019402f803f00363664027805d00ce21140318e0301f21fc445d807d004238f203ec0650d99018e02f81930022389c001847f00363664302804b022a15e46cf829d00c5019e032805f007e006c6cc804f00ba181430188d50fca03dc07c8dc51c0615ac3338e3c80cb0044713805f0a7e064c001827f0af2380c14782910512386c71e8ddd0c4e1f6202fc0030022389c00d8d9900ba38cc0d480651a7e019c71b96c71c56119c14d805e80cb01940d480030022389c00d8d992e9239ccbe68e2b1b8a36ac23382f300bd019e03280671bba022403280671bba01f40088e270036366430486051c36027471e95570c4e00d420a841107061894715866d08ce017c29b88831be2212cbbd409d83520174152407d8022389c0448e1b05260a3c1428e3d00fa380a044c3892c99019e0088e27000611fc03382890516380c70d81150bbd019e0d4805d00ce38f423a82a51c365db401f80111c4e000c23f801b1b32013c02e933f0fd603b42ef8e0280cf019401f80030022389c00d8d99009e1824303860500ce386c0448dc50226063cc0390691b5637c408f80990fce0a02044c1a9007e000c0088e2700363664027805d009203dc0e480d102ba38ac1d0822b1be1019e03281a9007e0044713800308fe006c6cc804f00ba))))) (q (q (q (ReplayFast.packedGroup 6 0x206c40888fb2d2e26a4280874706ae0eacaf791c710b61e4c1b9828d23fd005e010801723c90086004802f23fa045c8f683072246022400e908d204a2a6c02e4017805e002470f8307002611ec00b89a7021a0cac032915a802f004c006828305220a248c091ff002e456a009c00f0012448c044801d211a00bc8128173007a013c0098f9f004e045c1838e1f23da00848fe87f3097620249b280d3065e66a48ce402780263e7c00780092246022400e908d005e409408d8173007a013c06082192ec614644188021103647b447d85e323fa47e42b297ab23ca5d248ee4013801e00248918089003a42340179025023605cc009802123da178c08b91fd23f20864bd5883123ba206c47d85570aca12148f24021801e00248918089003a4234017902502e61194239846b23ca47fc8ee841100420864418881b11f65a5c2ab804680430024017970f1de5004e00780092246022400e908d005e40940b9803d009e0184bb1400f8092002600e908d23fa07ec8fe85f123da0074846802f204a0024407881b11f615948f2847b001e02ac8fe801d211a00bc812880f10365a5c41385e104fe004c86c83df0345004e4078805102a0074846802f204a05cc01e804f04023e7c07a97e5267e0c0c010919c801f0074846802f204a0024407881b11f6155c255806280130074846802f204a046c0b98013001e179c0178cbb0026179c8fc91fd0be247b400482011f3e6734c8e8f148013065c10e802f204a179c8fc852723ba1204013827f23fa17c48f6801d211a046c0b990d9001200548f2401380c602aa004c465105612dc2b280131a0a0022031c5e7032e00bc9518cc880c300bc03e400f827a003c09f4049a246007484681e323f900be030804900e247b401790d9300e65a4031801d0be218ecb7790db23f2019c25586590f9a4b34ae283ef1685019e0558bc90b8a0b9a030c049005e436400e84d931ad00be00e908d005e07bc8fe402f803a423408f804900e247b401785f1003a423404e91f4805f00bc8fa804900e217c48f6402f809201c48f6802f008317ac8fc402f903a00bc7cf88290082568c78a4041803a423408f809903860682017c01d211a047c024807123da044c0c7809b008201ac036806101de03cc78a919d0186019c8ee847f2a3e009ca77808d005e3e6c217406780e247b4024818f018647fc41188bb1082212c40e8113003a423404b918100d2479423c802700b60a748e3915b04461854bf582f700ce19aa034c63700d1025e024807123da044c0c7801d211a013c6cf829708f2479420780690fc618d411082770622193a020c09b003a42340bc88211016207408f804900e247b4089818f009e5b1417b8097233a030c8ff94d922b60a74013847f08f247748f28041081e01a443187e30c6a46041108276812f007484681791016012403891ed0226063c02796f9230205048ff847505225364b648ae922b6477450e8f1480e3012404b85e700e2025c051c3710b69027686d80de812f47d4238801d211a01c486c8095a3fa07bc337407180e2137c2fb8049012a3c548fe807123f2601c00e908d0a7e477423581ad09b23e7a04accaf300d01c600e908d0092048caca91f502f2601c2a291dd0a3213648fe90db1f3e647404b8f1480c7012400e908d0aae018c8ee807123ea05e404a9969300e1d3c28c8c8d323a3c542f591ed01f61364612847d23f9025e07784bb1849025603191dd00e247d4236801d211a05e42ab90d9023e47f40f7871e80eb17ac8f640718b2a2294024980721b2018c8ee8557003a42342b791fd23ca17c40f7840f23da28ec25b886d116e176a031c5570092007484680630a7e02cc86c85f123da47f40f780710ade479425b85db116e21b405e978080e3018c29f88a480df07bc05c4063803a15ec23b84110092018c78a810b093617dc7c2951f29de548421784a5005a00ac36284dd098d018e00e857b16be00742bd91fd23ea155c84680632d8e47e403790d903de136a037c049031e00742bd8063022634dc13f91f50aae4234cb4980709b24c9c7cf98d701de310c12784752b6618348ff4063a3fa47d4024801d211a47b42fb847115de34d486c404986fe064c00e908d224647f40f180890092155c2ca81491c9e2294019811921b215bcb35845523ca20848fc88810bc65c3c8f691dd096e5e0a024d1fd06fe448c044804900de14f42fe853f23ba007484681e3302e5dc4b968f9f096a018c8fc8f151ba65f2a037c37f0a7a14fc8ee9123011247f400e908d23ca159403191f9003a423489181e302ea3c546e98259094e3a7a031c5fd021e028a024c193003a423489181e30292393c45280330056046486c806323ca23a42b28049089659ac8fc951f10425c3c8f688812f1a4772031c76b1979011e00e908d0f264b0c299401d80de011c03a801d2246063403180bf2c3e05ac812811925a203fc07e91ed233a012c4ca4047813a47d400e9123011201c405f818d00ea0074891961f1b9a05ac2728047204a4364019802b025604b4365876b21ee244c32695a909960e6c9ea4071803a448c044809d23ea02fc031818d0a3201d403891fd23ca014c04a91ed08ca587c6e6816b012e409486c8033043220e401e81a7106220dcbb18f9f10f622647ce827f09da477420784a108823c5432f8d550912) (ReplayFast.packedGroup 6 0x30c0608e4f0a9e16a42c080bf01d60f1cb7685a7068a1b0452d845d0fae02cc39185a50fbe17c4c8e98170e323264c8a8f9d0f260a54706861d0842170c63084c309ee3052060c5a90b4e030c1a280b30b4a1f7c06280c10fbe169405985a90b4e030c1a28a5d018b22941b8877b05b616e2061c0b30e46169c2d480c301726124c2c85af0e9e031447e89471ce9031606180b90fbe16a405998490b4a393c2a740c3816616a42d287df0ef61c8406198490a9d030e2d4856309f61f7c2d286772ba6030c3eb80b30e463f4c2fe85b7323a383430e99c70841030e05985a70b521f7c1a080b90ac619fc20487df09f617f40828f7e817302cc2d485a50fbe1c6416d97970171030632d899e817f1f7c37296390602158a05cc4fb0be23f22059c5cd017e02cc2f380b50bc616f42d385a90b4a16143ef83c7017102fe05985e7016a1f5c5a840b38bce02d43eb85e30b4e16a43ef83c7095602fc1a280b30182500c5ed8d190baa33ea060c3411252124c70e81072fae0cac85385ba817f16941e384ab0bce02d43eb85e30b4e16143ef973d0e3219543c387930ef619c405e9249016a1f7c1e39403123e116c1e8824502d102f66718d0b1a32248468f40b38fbe16942d485e30bce02d42de85a70b0a0f1c05987d716a202e659c8b411646140405c83410af902e6b9e871905862d1a059c7df0b4a16a42f180a10bce02d42d38585078e12ac0599859018a5cf438c8bc9179e2eac5e08655124102ce4b98ea70b5a02cc38c8341306502ce3c3877b126a0f62050c8a52a7e0dc43bd820e813b027c30040918b4a024204dc6a90b65026605a85fc812f57bc58340958fbe32fa010c0210cf22bd2047c3d7000500863ea87d715e24e74010408d88f219f438c4089a78607fc30f407d96460d745a640758c3a01ae858806700d6084403a806b04223bc4035821100fa3b92040c75300ce2504034847f08a501f60339611287e01aa03ad8250cc62972038c0670c421802035c06b00e202dc03a807d31fa297203ec0670cc63b8203ac067048602dc2e094ef27be019c0e8806d30ba10d4bbf8a8b1d563c6c2f88aa91e5a3c4c75e846d0aba07ec815407180d6170403381d1288201d40388b570fa20fc46004075a882019c03a92ad255e59d43a987b90d7e262203ad441304a4c3c035c06b0162450403a80670b9e1b4a03ad14100d602dc03381d132d201c403a8b5731de2d4a03ad14100d601d439180b1016e60341de807127be019c0e8985d086a5dfc12d88cd0e9201f4340876b0cda2a2c08985f1042901f69d3916710ca07ec6dc407580ce0f52038c06732d207449ef806db0ba16941a7406b9f464502034c067028e053c019850d0bb9019e035874f0f721afc3aa83cf00da01a40338b9d042655845fb8c9f016e4f7c661981700fa10cc65b84250b824494a778f1680db01ac3a787b90d2a1d541e7807107ca01a43a787b90d7e4d641f18bd880d3019c034806b0e9e1ee435f95610eaa01f403a83330c6601b4006982524a26124a9f930e80fb605c3a793df0b4a1424040946080eb605c03a806700d201acab093df00fa16942848fe101031774b288c7280fb2334219998907d62f9a03ac0670e9e1ee43aa83cf2ac201d49ac8b5d07c62fe203ac06700d201ac3a787b90d7e1d541e79561066601b4319800d304a622c9289849261e54fc2d2850928c2180423f85dc80cf1d541e7806b00ce001a034c06b0e9e1ee434a8755079e01a4038d259000d01a60348755079e01c41f8807387d62e02038c495175901b600692511cb26124772406b80d619e40348b2480d701a4036806b0e9e121c3dc86bf0d2255841b593df0cf26534199981724ea00342198fd10e5e4944545808104c101b6035926d090d01ae3aa83cf0e9e1ee435f8b1526b22d3c1fb8b0280d31d3c9ac87b880cf0ce43aa406580b21c62031cb8d17022e149fb8b8880c31cac8544041832a010202fc74f011d01761e6831a80af015c1b1404f8f860282024c20526a9011ea618568808b0b2c8394041832e661a01fc1670e561cc42b58796805f2e342e18b84804f4c2464a402186ba2baa00ec5d70a8d005e187938a8027041479e400f820a080ccef400986ce087a001c0090006022489140038012003c7cf80f523da01b400191f5003a42340179025023605cc86d98d701be209445883c10081003ead180091e2a01b407d91ed000647d4017801d211a409408d90db00bd0026001801d21b60024007800323ea0074846802f204a046c3df801d211a07ec8fe400f800647d400e908d005e409408d817300e611c4236847508ce00fc8f691dd23fe479408b860d238e003c0ad882310ce55549ea83b2801f007484683a104564602004c00323ea0074846802f204a05cc004801323ca119c1b7802f204a00748468173106a225c007912303c20862007c00323ea00bc8128009001e14848fc80750042005c86c4021800647d400991e508ce007404a908c802f137c00191f500264794233804509d213b41ae84d50d26275a009c003005e00240078b5f31d5003e00191f5003a42340179025023605ccb15813d08e211b423a8467101e47b48ee91ff23ca206c692822b074a4602004c003003a436a001c01d211a00bc812811b02e639140018009224602240078013002e4b4410c88311066)) (q (ReplayFast.packedGroup 6 0x7601980370fae0654000821f02be17ac3ef856321563f742dd81b105e90006019803702220874082806500020f1c3ef80330bd61f5c38c8fd32e7a19c4ab982573302574c00e8a89039900765e1841d1759000600e803302221f7c08280370bd6019438c8789043a0f1c3be83750ce20004ab986552e7a3f4c07687d7003e016402f85d50bb21734cc0804b1a31017e696979108264f8c0bc805f00f6135c34b82830a4901ee8d3922323060a0c238976e80bf10f40fb8faa80b300cc08887df006e17ac38c86552e7a3f4c3eb805f0b9a660402c8cfa80bf00cc01b85eb0fbe044438c86552e7a3f4c1e3805f0bae1734cc082e719d233bc9fb8ce480bf00cc08887df020a00dc2f5806504ae1c643c4821d078e1df41ba86712ae6017c2008c3480bf1f7c2a3401d806604443ef8105006e17ac03282570e321e2410e83c70efa0dd433895730fae017c03d8cf7003a33aa03dc07b187a5e94689407b88023062032c033006e17ac3ef81110e3219c4082909f1415017e5448bb480b3339c19a8cd280970b9c2978d02808710f42ea83ca806f1f7c01b84fb0bed00fe02d94d12fda0c8a01bc033032a1f7c2b18fdd01ea16ca019c7df06fd007e3ef8191003e027427d84f907f60a7c04f807f0b8e010cb26401f83221f7c1e380371ce659341fa92cb0292085c1da95c907122a7c01983fb003e10cc38c90ab00b65344c24848b3316117a00fc7df017e593c00f83fb01d500de01f874d006e29842848638806f1f7c3be871909f613e43548036807f06443ef82a302220fec2b190ab330100463ef85bd002216942fb804b007e00442d285bd0fbe13ec27c870d0bbe3f74a48404b807e00442d2874d0b7a1f7c02c804b0cee1df415b86af0f55012e01f80110b4a16f43ef804b0e31016601f80110b4a16f43ef8601009713ec27c803780861d3435e93ff2db200dcab840438b8e1d3415b81910e6a010c7718452807f00443ef943b331e19dc2d285bd08a6605cae74011802216f43ef861d00964f0443086712e9200fc3ce85a90b4e01946cf84fb00b100fe2de804b27821f7c1e3808d017257e4360979b2a12017c0888343007e180202fc7df01724f0414c876b00f201ec02f9360817321849e083c709f213cc22b830b082e1c52046c04b0b7a1f7c3388861078e1c6404684f31c01012e02580110b7a1c8c3eb8d0b07d631ea050c4f90fbe284c1a085a90f3901660868a8a809716f4008861d00b21f5c06283c7166a2cec5988cff164e012c24786550142137cae540a18022187424787d7018a2cec1e38b310ba61b543b186050d6e1e843ef8353290e1f1412e891d11221a3c26280c9060a14b4ae240598fbe0f1c27986e3123e0254c0b825308b5012e00880c5078e2cc43eb8b3b166a268c59340118b7a1f7c077804b0022028433f80590bf9028602580ef0b4e16a42de87df01421c6416d94e309f60164032851b0b66289c14f9934814316f402587df01de0044c9c85a70b520f1c1a080a10e121c0c3ae8dee814303bc2de804b0fbe00442fe403fa5362b0485788608023169c2d485bd0fbe17c410e85630e320d4c28d801102fa016c01f823080cb1f7c16d8560809703bc03280cf0b4e16a41a298490b7a1c8c28c80f101a20f1c02580b90f0e1dec33f8e1d12560e2c12a8f09014102e62de87230a3203c42d498490096169c1a087df078e01848539275271602e402c829d0b6a0e4cb76953f014102e63ef98490b7a17f2050caf31ea2366a025c5bd0fbe012c2fe406581de1f7c05080b9017a5044b27879300c902f607780a10fbe030c38c879305f102e605085bd0e460f1c66e85190fae03c407780b907e203ca05cc7d70b7a1c8c3ef80c10b861704a088ce30f26175c05c40a18a3216f439187d701e20f1c66e80d101de60ac2d385a90b0a1f7c2f8977f043e028438c8fd3193215b408286550f261dec2d984910e6e033c065991115e6575407d85c3017a500c44640fb8b7a03cc2eb8e0d2c1e2b6a067c5190b7a1c8c3eb80f1078e337406780c10bae03ca07bc52132a903be2de87df078e03bc37285f70bf6025427d84f9042a605c2d985b508ae51ec43080f50f3a19fc509945081eb17dc27c85fb0b2e016c16d40f3b18e2d42078ce85015503be2de87df0bf603c427c85bd0e461f7c3eb80f30f3a19fc2f080ee81e703c427d84f90fbe08542de859700b60b6c2d940f18fbe16f42fb40ef9fc6170cc1940eb8e321c4436094d081a701fc14f88d10fbe5cc4163811509f240fc38a85c7059628da068c51911a216f43ef98171f3a10b423f85f6819f030c06080b30b521f7c2fe865b30921f7c05987d70b4a1c64b9e95d31c1a02ac066c3f11649030e05985a70b5216943ef84fb07f6158c06185a90ac61f7c16d80b30e46169c2db85b32a6e429c2e3829f180e0f72061c723068a012c853829d0b6a393c49840c18166169c2d480c1019a61241a298590186028c47e40cd816616a43ef80cd019e13ec2b182db0b6d033e05987df1fa616da066c0c1018616a410f81050166605c3ef85f10e3219c41e3974d0caa16947ce88d12dda393c3eb87230b0a247c063ced71d0a031424e80bc818b17142e1861c818702ccc0b83c72dda169472787230fbe17f4279832d2f9a5cb476d893f13063a1425e822f14c5030605985a50fbe) (q (ReplayFast.packedGroup 6 0x17d493b9817018e02b41e38124815b02242f785f50bd263fc28780d30faa037c0e8876d0a95022605d80ad0c2202240d240ad81761674056876d01120f1c30f8319266e007c2a0812b969e2c0c1fb8b14817702b4287876d27860f1c30f859f017606245c5812b07a24cdc01584cb003e02ac1ff8b4e825702ec476411f823e3d148a2411f83f607a483240cd9eda568c08181fb14c5031e28795350af65ebc17040ada7861bd428780ad024a1844090927332fe033408f81890a1e16ec24c876d018e007a08fc0ad0dea0494354861e819b02ac1ae80cc815b047c92c92770d365224093811f034a4964056981703a21d3c1e98328823f1aa4044850f24e665fc08f812786ba2be41f58b24823f047c0e84125a4ee069405d938703a6506a090c0bb270e0dfa08fc76d0631046e83a833f1ec9036e06d95c482334c7c0cd4117899e167a087c10f03fa07a47b5410f9f260794883410d86be30da084c1ef03e63d5a040c621021217dc2fd818f010259ea084c5d10a69040e9f496751e1d03fe14b8f7081fb1d3c1bc866c81f709cc01440cb8eee1e4406540f7a28a53bc79a40f5893200a2027c6f1009d03ae07595eb191503ae1f88b8907ca437c62e40d3813e4962067c679160e0fa4055821d019e037c06983b500f2000429580ea81df0f6400140eb969e0d7459240cf819e037e17682f481a757142be83e7160d033e0ca90df0011028635e86e50cee1ea43ef80d32e62028438840c9832a03aa063c73902d2132a061c137197903063ef80010f39021e2ae81f904c901be04381890bda3af40cb80870bda3cb404385ed1e6a021c2f585ed00de3c9a043c21b018e063c0cb80c9019e021c79181891d7201bc7974087819e031c0ce818f010e02ac0e080c11e7a39ea060c18f03823a84238818901820674063899f0976030c69a40cf818e06740c780cf133e02aa067c0c7031e065c06480cf0bea3cca067c0c7019e047c2ae80df103a20440c795030bea3aaa067c0c70312063c06080aa81933ca475181c10155031e0f680c70312063c0cb81711d223adc75c95030a4220644588ebd0bea270c75a40c78312031c2f68ebc818f07bccc940c38b82438a060ceb903823a4205fc1eb1f7902f60fd81fd03ea3d22034c1fd03f63d5a01fc4b508b213da01bcf6303f2412a00fd5eb03a2087c082985d2efe612401b801f32d2051c0a78125024e4b2c01f8e0b0fb61744034403f80620f1416f82790ed619b200fc1d130ba5dfc0f380eb3092007c01f85ed000500fe62d8403019e466200fc1d130ba5dfc0f380eb3092007c01f85ed0d0e100c344403f81d60744c248f19003f03ac01b80c10bda059c2e683d7003e4fec05d83b0803f074406085ed028a173407580370b7a087c089810530ba5dfc0f3984902da007c05e803f171e2eb45e1855b16f900fe0e880bd007e0fa4620403f817e00fca5680c3121a161c68140c38baa31d467383a902aa04e47e140bf875a60da05ec0bd1a3202fc5ed401f83a205143ce8113020a007c05e940309aa0eb40b080c3018d007e3ce8113020a074400f84d5075a0584650839f018e175c60b401f87ae0f7415881d1028a1e74082801f05de09bc61083f1018f32841cf8b60803f0f5c1ee82b107761954089810503a2617436086c5007210d4ce98271003e0584650839f182e18bc5b0401f87e2007a060c03703a2087c089810530ba5dfc0f380eb309217dc3ed87df07ae0f741dd8541302e0ef405d826f1fee4f0c01c80570182200c9348457018e13dc155834707fe08a2063c0c501a2679a060c26f03a2214421880c11d0a0314cf380c901790306630834d183e305c5b0862f183900de0e8821f02260414c2e977f03ce03acc2485a5029e17cc2f38cc9006e07442cd949b0b4a17cc2f3985d07ae0f7406080ef0a820eec2c29817085a094402b803908ae3a0432a8787048e031a077c5f31e3100de2d285f30bce3c7427095fb006d03b6113843481d7074400440cf9dde072c80140b9832a0212046c4c1323a01fe17595e3119e023405c8003098206cc21b82330c221e0c3c687770be61694b5e8d7701560b4c1ff807e81730ac4af182eb0172033a068d40301e203141cc40cf85d65854a39947913420a84c6440c981860ffc7068c6c818702fc1b68d18817f175c64a94fd075205547e140bd989e314c2eb8b7a81735c2c1e1408d8ed2023204ed87b1a1a3ce40f1837a811b0bc4af4407f96022c1457e999515f101ee66e8b3080cb40dc9098a951e55017eb0a8fa480b35c343cc404bac2a605c014403f85ce1754669403780d61874033967b0066065c01f4033806e00ca01fd4ef1516019c9ef81d12efe612410f825b001a041401f8139208240cc8148eab1ffe3d1c15f84bb05f613aa01fcbe3064e0bec6068c450d7e239201bc0f731e100ce922903903960704796979521d1007e01b801f05ce00cc5d14037977a2ebc019c5d30a8d007e00f8a891765007e21293f70aa22ee200ec45f321900060198001003a0414a84401d8dc613cc0ca87df0ac6087c855932901d50006019803700021f7c0ca85631fba00742f5871900b6012c10f815f078e007c85585bb036219642e9947b10ca0a8c0ea835308160dac3a78a9f00b2117c01a8279007e02fc2be405988264f8c1f594ea8097065410f815f097d) (ReplayFast.packedGroup 6 0x1d687880bf215901c682881f91ecd016e2d28ff680871e64306879480670d7c32040258e7216b42a0401d803a00cc1da83b70f221f543ef8089013e009425585f90b1e049c136403f8c96132a012c033004a00fc3c8801d05c21f540369875079a5f3403f40258f221e143bc8033003a027c02d8089046a1f7c3ea83b5076e1e3c021858f071601c4bfe8d7711fa0cb476d802507b501c63ea807480871e4400e82e0807f1e44019801d0fbe0ed401f983f05c100fe3c88033003a1f7c1da803f06a20454170403f8f22007404f803f0a3600fc0198791003a027cc0b804300ae61d202dc6a506fa232a01fc033067a1e143bc8089046a00743ef802d0062605402e80ff007d010e3ea806c807f1f54106806c803b00cc1da87790f221e3c0438493092e12642a583d30a1e14242a480f50fbe17d401f805b02222fd41a880dd003900fe3ea80870ef200cc2a585b1012200fc260806c807f1de401980870a9614242a498570b62143c24b84990122124cc8580810d360edc3c287dd070e4a8c01f985d0aa900fe2fa87df0faa1e443c7848b2ed2010c4cf803f0a0a0344761871d1ce23bd44bc9646808702ac03880430259021e07285ed0f0a1de401983b7076a564444a86a5006a02443ee87910f1e4aa47118c5f30ba1b6c3ea87df020a042c2168087019e1f541f88157075e03140348e0c810f1f541ed808707d62e1c5c2859f12f2134a01fc7d50556055c062803e81cb17b404887d5302e16dc02b806c812317b428d877900660edc1da95910f0a22543ea84ab019d00ce01980e5027602420aec7a12949024601980e50d3e24da010c0210121034601080d082b70084a0140f3804203ca013c021004d01f6010807c80c700840314159804212720abc02133cd054e01094fc829f0084641414980422f220a3c021171904ce0108b04826300845a0412f8042342a095c02117b5045e0108c94821f00845e9410380423462078c02119f5036e0108ce2819b0084604409d80422eaa03dc02118d901960108c468097008436440338042039402580330ef21e143c8854107ba5c0418f89350b62232cc0b850f12720d9c954809d11be568ca2198bb1ff610cc06680db026601ec03240cd819a12b206dc02101b60b1403d80c50d3101ee010807b0bae0b4a06dc52101b60d9459d40db8206071c0e581fb1d590276010803301ca0d9c9548541077a0efc3bc8785084e021420589350a1e24e418f98172e021e4446585b102620f74025878f06b6343c3ea809d05c2036c2aa94172aa609acabd40db8f464a3cca7409d80420d9c9548f6d013a02140b883dd01b6526411882e31db63f8a06dc63501b61b7c0d740db88ea148401e836725523f54087829101b6164c0e388af115a363c45d933f066e19a2072c02107ae00ca025c0210066012c1eb4085810a5cec118404b804200cc3bc87850f22012cb80831f0156232c06487d50fbe0f6c2fc84df010e0fac08b8b8d16e62e143678f9702720c948034087804203c2017c021005d009601082e901565f3407893e9130637b40128a6307d611d4043404b8c224c72019c7d50ef21e143c886110d3a18443bc87850f2204bcc0b803301920392019c7790f0a00cc09886110096605c097812b03a2383a095c6110f220396169840b085a408411b40338fbe184402587850ef204bc07287910f1e04ac73298a90b6e0b8481f80328257008430898a9034a032432c82d30b6a16dc3af82d50d2a03d4096807d0c5a602c2e986b118922452072c7d50c221de43c2812b0262012c3c898172e36225405c823505c201b40e8820d0cb25dc40724033a04200ca095c61100961f7c3bc87910f1e06942da85b72b8e62a428b80f50d2a1a6cabf82250ca249543ea814717d640fc17080c9024e04aa0a3c7df00961e4480f9021028e24e40e88032828f03942d18cb107ee31da025c6110f0a4d443bc8131264a012a0a0c3990d762cba07ac41b0a2e03d209fd26d065a16942fc413da1e2184487540258dfa65e401241338e16071c0e48ea2824304cc5c385d3024104ce9368228824349b45c140df81be02245f440df82422fbc2ab80df09562b62090c7d50f921f5c5f6812117b904b658d835d165903be01080ee811f0084047412580422f6c0aa8c94815f439c81b81bf1e5502b68a284070019025eab389ae810316ac2a540758156049c1f48b0280e319e45a1406d93de37941f180ae80d700841ee40438baa010c1e48b3480672cdc1ae861c80431f4447c8021015a00ca033cefd239e4732019c9fd0fb6173403380330cf202043ed85cd00d601b41f88ba880db17343ed806b00ce0becc1e8ef0806727f4520806d0fb61734c2e80672cf610d4019867880830654020403380ce01d400f8197006501064cb804080db1f6c2e680670b4a5ea43a985cf24da232c03692af329e01c2010c0ad004217343ed806b175a0fa46374021964a23e45a78a411692180c3ed85cd00ce00843a2835d24da49dc249942b16762d0c99c84ff0d8e2b7c1998683047223043458096815b1f6c32b87db015a139a090c34b029501b6cb4806c81bf0fc416b40c7ae9210b482a808b20d502ee059809e80ab00c4015813100a902b62e6806681134f0c05d80890d5202b40d281ff0b360dfa05dc0890d5206940568121278502b604485e90bde)))) (q (q (ReplayFast.packedGroup 6 0x25a059c0b3012d01f637a807c82271bd4c254111861a025a087c6f5329d042e0b180968017002c04b41078dea5512081c91f012d03fea84809681fb271c04b40f18ce2025a074c7df012d039e383809681c31b0404b40df8dea4942025c6f50095036e0b095c481ab022406a95eb33f9035606a83eb16c103562eb83ff182d034606886432ae901060cb80408137145c04d40d38faa168a056c7d507b5023634f808c808717c40214033879a00ca054c5a50b963fdc0a298171fc217dcb2885fb022649b423f95c909f9025e04b81d507d2167a04bc05f012e167c37783e716d9025e4a88bd880bf0224029c4ab02c9014606c84f524d101260988155026500ae2cd80d280371754081401982c2045200bc02b0092029c0288049003200ac00b80a7003637a2028c299055100ae02480a7040600ac187805f014e014c6f480ad10be062c3a78779080e469c028919a80bf0124015830f014e080c029912b1bd202b442f818b223e1d3c3bc805186f20142015c019014e080c102804904f6216406d99c1057600aa028c6f31205012600c80a70092014410180e880a301240288019014e43ec202840722f246248be916f0316041c151809701ce61fc0548700809301440538049040643ec02f8405080e45e4b5f916e80bf01440538049040643ec02f840522f21de48c4405f80be01440538049040643ec06a805323060064202840722f245f48b7818b054e03f418986510831017e02880a70092080c87d8053230615dc2ba8405080e45e48be916f054603f41dc40498032029c00d805f00a243ec00c95231dda012485f81bb03b5017e02890fb056a01440538405021645e200dc01b321500ae5618de8803700ac5c540198926037c92c86a9014e037c93282052b46124c00c974300a6006c816906b0d263c84082805f038a44aa00dc0a701be4994052812909a206acacc801a80bf02ac7f7895c8037006c05380df24ca081402f86ad1bd1017e07080df24ca02940538129040a143c249805100a6460c26884cd0aee06ac39c805f0572239c035401b81be499400d80a681c3037c93280498092029a06fc0a70172081407090df0dce036e4dc80db13ea0fe450c40db93720ff41f98a2c81734c7c502927280335a7400c8a2a812707b4856408181be0202046c5bf012501fe7de81f7215900e606d85c1025d007e15082b8801317cc2f38197001200e4046801f2efe079c03f8cc90229007e01c808d003e17cc2f38197043a023c51398150a3502362cc800730b900e6004801f00720232004c0b90b4e002410e85e10bce065c513829f0572146a004c01f01720f340cb800881731e2caf585f30bce254c08a83b500da17842cc84aa803f17cc00f80b9070a000a076c15901e1007e044801f007304441518078803f17cc2f8801f021e1c6200fc0ff00fe17cc2f385f1032e12ac00f985d2efe0d2407781e707760d7c3bf87930b4a3a0407680391e2645a207fd5eb019d037e4b284a7093e3ad2050c0ff01bd01ceaf5812a80df01bc360813b01561f7c1e387d7061a05bc03982e70c3a249c5d6407380de1b043ef830d02de1f5c09d80ab078e2c4c483925d00e62f2c5e1814917a20284c1a41498fbe50941f08585000101ce1e3860a80df04ec008815f11de243c48389111116497441787d700de2e141f58bc280df1f5c0378073175901be3eb815f0d7202ac00883c7016e0524037816f091e2c44258841f11a22f149818bd080df057c05b87df0022542432980990422041410f806f24b504ee2e5851100221f7c2d280010182059c3528fe10caa19dc09d841f125e2f120a4c4df09e64a1c0b7410f8f260002072c08902b502760b78175013a04ac0a4874d0b4a138c9818abf123a043c462876b01ca0c72002c6ab000a26da0bac175175a02ac37a820b02de172c2e286ab2b72243c44597bb083e1aca0bac17502de02ac28c8073260624643f4891d118a224444585d30d56138c55f8355265a0c742e2843908760a44bdd947508565fe43334175979605bc37a996102ea653c05582e70b8a172c28484e30d561eb4487888b2f76107c2d2875a82eb05bc17384e30d5602ac2e2817511d6221c3f497bb250e12cca3a841f16b22ddca408bc482eb0b9c0b799810932172c28484e30c624cb432a832502ea32d45b54175815605bc17384e30d5605d45bb874f0b8a123c3d691e9121e222cbdd84af250e107c0588b591d12154a0bac16f09c602ac2e2869b0d461a5424786ab06d65594487888b2f7612bc943841f01622d64a068de107364d2a0b9d4df015505be5c183e716ce1bbc1f58bba82732e1409c8b7282db0494af5816115bd057e092815f02cb437c08a4161811212aa0abc3ff01bd04ee39285cb24da169400887df157a518496a816f20250496092812c808717d4021412d81be57ac1f58b5c824b0fa406f410983a20452003c007022900de7e38109006d045633c81152bd6633208ac70f16321f5c092811516290496c288679163104561ae80dc81e703cc59d410ba8b6659ca2c40ff816e01ea07ac06b0005039632a80be81bb2c2406e8089000e01b206ec7d50f9218aa068c1112ae902fe3cd801d0f29028e1ab98c08123024485090972149024604892410aca48a2048d0972919021e09281028103426c50b909080ff1694c0385e70145) (q (ReplayFast.packedGroup 6 0x40284025801e015c2bf926d0112005c1af9807004a17d42f6801d28e649d41cb95b504920e8c02587b113ad0096007805724da022400b980730ba5dfc1af849300a201041db8c5f00121354b868024804f0d7c3a7977f001e00d428a98170cda17b430b876b04f2002ca39800307e2009a020c35f0e9e275cacb8349118e01041cb86230f39002e249811101fe0304073800b13ad01463a783970f321e7402c82490ed62a14081404d82a24f0c01e804f0092437c0014009803a00242fb403db0a205840a893c300e500ee25580398362045200bc5f1032e565c128401181c20442002c0050216001400b8011024a1ae4af580030f5a244441780390426003c0ce925b07e231ba01cd5eb00060fc45834017800604cc10995eb022e001401c810b0142042c07b4005800a005a01cc5d70112053a00bc0032bd6005a002c005006f0fc40014027826205b2002c0892bd6001458380272b722444417800304261bc4249926d001e02e463e819d28c631bc08f8c4124b61d3c09282ad1ff619ec0208051043d009e9368026800b57ac0018005002f0fc408b400580060fc4af58b0718ea005c48788c5006e31f4013873f18de0c740028c27333a195420f8125180603aa01bc089190a2c1c3a685a50b960d64a3094211d8e024200bcb1318dd00567cc854d00ce1872009c03900dd003e001801303ea018c043800f0026018c00180a72bd601ecad18015002e00dc06781ed210641ec14780f9007a1b0c08e804d0c2200ec83885212de501360098093000500f66ed8062806f000c009807b2b46005400780633092063c361803720e2540c40a88010d6a07b401dd0ad0bea427201bc0030026018c2f68092802f000c009807b2b46005403181bf1bb61b0a00ac1ed1d75003e031977f30ba000c00785f1001217cc03c859b00ee041400a877b0f0e236403a40159e6203f2007c01300c6005c0078037295202ba007c0630026005c795803b246a491c30892410946617400a80630026005c795800324560c547d9800f20dd00ee03185f5248d00de00980630006005c85180af03d6376c7d94017aefe617400181e72b46062429c401380c6004c01d8017006e17cc2fa80e9027a439c870847100e2431408086f721de1e043ba878f2196061414787f50a32148436d8fda807700f401d8fdb130e3b2200bc04d002e3d92038c01300c600dc2fa90e10be6439c09e80e90c22044cc2481710312063c8268fdb0a420e344cf82dd21a900de8788013806e004c001808f00e1006e07681590035023e0318087811253b201bc01300c6003c4a180028027018c30880130006023c308803701121f543088003012e6584043408f8c22023a04bd8a90281021e0628d3b315203940174063810e018c001809f03b2023e2da81a51409021e031800303b20224a4d40638112018c043949b05c1021e354819e80f702f408d407380060fc4043406f92b6582a034d2ab08a203ea031c1f10412000a02dc0691f6e07dc852404f82120272023cca90992026a01cc1fb03d207f47a5402f81e6031401c40218006022407680210282171466940218112000c2eb82e701da17140a0400380e601bc00180732bd600bc5be87412aca243442e8b8f014604d4010861100b602b2010c073000657ac0178b7d2aca243442e8b8f004205cc5e1402180e6011caf5802f00062df45c783e716e20ad4ab2890d10ba1d0405181352a2e08cc48788c52742018c0108bd100f6013c5ea407b805e011caf5800316fa01ccab2890d121e23145c783e716e21d0442e95170466028c09a82b500c600845e886030e9a241c3d0876b026e4fc432a8a8d083e5b5c5e595ef09fe1e7a027c0730e820574adb84ff083e1e7a010c0730d56191c92986c50caa3e245d6831d0df61be40b7832509be013c177974b0041018e00180f4805f1b3c02380730d56000c017807b0112023cce295f1121e241c09688c524ba0ac4c3283eb0c162d840b787b10d8a018a047c0730e821cfc5ba407b87d601ec2d2800300e62dcc3a08a470a0e048203dc75f0ec204ba017c073005e0fac0478741148e1d7c097402f8caa02241f580472bd601cc355800300f615040d9814d0156025c2c28139170a2e1c01786d6812f025c308809f01921e7204bc139170e00bc98f90350aba3f2a047c0030a15011e00180d116fe0fac0478ba080670bdc04b814a80070344001803317421f540688003006652bc5d040338f8201b4001c0dd00661cbc93a816f2bd60224055807300de01ec06295b9121e241c445925d0c1602b45d6800325fe0f34096403381120374055835f0e9e01cc39c84ff0a12145c0628033025a011c487890d10a6231444f806f0666230c06f80ad003a321c367865521fe02fc2c285f30c2614c46ad839704660b0405880b727d219844b582e70c3a174c14982b30e7e14a206fc3330262098c00680df19f1037604480730c22172c00180b501ba0f34096813100dd03760688073172e05a40778b9501ba621c2198b991722509490e855d29da4252098c33302260032097c089170d023e3ea808e81a30eec04ed5eb00d901ce0a383eb00e501ee936809c80cb01ec1d48064812f1bd4068406f80de025a05dc0bb012d04aec9c809682531bd4c3740418dea0102008c011012d025604a80968003000404b40c18182) (ReplayFast.packedGroup 5 0x49cc1e886a90c221ca439782513142020c0a580da800f002400080e9016604aa002d26d09260004015803b000600247279851000e17942f7981704a20294ad1800501b200449f48fe2800f003400580090b4e001c35484f524ea171c85340078926000401580090b525ca401d80030016001c0e78d4e800f0004249802b001216a4b94800d24da393cc28800703620d7c00b8d49075a036432e4007800e01b2006c009002a02cc3088001016a00342d484930056013c0d894cb0006002c2d380191a9e00f40244019809e06c4a2a8061002e0ad419d806b0785005e00197d700250056249800100560034004981704a2013c0d881b5000a0364ad185a930a23f8c00182af00230fb406a400d809e06c40d981b5001600242d486a90bde605c93a80d7214e008c04280288017124c000802b00121e1c3bd85a90016013c0d8892b00061e3408f400b892600243c3877b00aa1e349368e4f000200ac00585fd0b5a1ce400c8ca931160942005c0090d5206dc93a873710ad0026000926d013e17ec17098a924ea007439b95b50012002ca9f88570b1d002e000809f05c262a424998170056002c22680570006011c98f80128017000404f98a9092600ac00580071f49002e01680090002027c93a85fb003a56d4397985109260b8404d98a9302e0254015926d01ae06c402e8003001642f4124974d021a0fc4017809101a5002e02582cf020d0026000809f24ea17ec00e95b524da0b84c548493302e6724015804f2cea015c0d8811909ea163c4cd801e800b41ac03c80c301c50006000811502c2003c00880050d5213c427a85f5042a49d2002c001009e04540b0800f31163e942498005020a0294835803f30ba5c32002c001011204540b0800f3116588c26a86e90951000686f8089001e00242f680112efe61740008103018203c4955800a800300242f6800f2efe617443286a9036a06cc000800d0252388c3498069073e0012000c00f0002614400485ed10ca49b4c03800306660fc4039801528e6054c7e7401582ae0332004c00f00220004936991d300e124cc0b927524ee5e8c04a87290e5e031c0128043009a00240408065002900462cd85e70021000600780010b36185c008d817002d0006000800f036a06cc24980110bea17b400e981724ea49dc06b977f30ba015c046872f2b6a0e8c08289d720d61bc4034974d057242f4022875880235dfc000976702ce0044bd992750d52009c0948f1900660352013c08930ba5dfc000800f036a06cc24986f1118e1a4c03480f528f20b347604011800203a400880f4800349b4007980701120d7cbbf985d004e005c02b802501d2))) (q (ReplayFast.packedGroup 3 0x8c0659610800f00140008009001e0cb417080a5288a548c0038fa5022a622c654804f007e048c00587771de1002e308877b1d5d001e0008127000a003c1de800100120cb417094452a46001c30885ad2e3a09d2003c00f0002002419682e12886022ca918003000e605c22b800b127e4fa417284b703f607a4010905e8017003c09f8e4e800b001c0028208801300240018007002500260038005040d001e0038001001212ac05a807d0175002600482e1031a050c0034009800e1aa428d8e870bf6001c28d8031000205ac08780e8800f4c7c007400582c200e2000c493000200ac00485a90b4e001c002800f3152) (q (ReplayFast.packedGroup 2 0x1a9c3a680a91fc2183cc0b869532d210bc3ba82492a850006af5802f00be003c002800101122194a3d800300b61844766807e800b0224af58053000a0024000800f065a0b8405980e90bf900160008127001200140078001065a0b8400380a52a46000c00586112e3a026400d89728017003cc0b8d770bfa) (ReplayFast.packedGroup 1 0xbe57ac036800500be617400180370001000e02f800f000a172c48485a51fee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37271 : (runProg 6 (evenMask 217) (s37271,get4 s37271 0) p37271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h64 h78 h91 h96 h102 h109 h111 h112 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u95 := (R u31 Z1553 31)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s37271 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3376,(R Z7097 u30 30),(R u1 Z4 1)⟩,⟨Z733,(R Z4334 u91 91),Z7797,Z733⟩,⟨(R u31 Z1573 31),Z5156,(R u31 Z1573 31),(R u31 Z1573 31)⟩,⟨(R u112 Z2506 112),Z6450,(R u112 Z2506 112),(R u112 Z2506 112)⟩⟩,⟨⟨(R u68 Z165 68),Z3647,Z7244,(R u68 Z165 68)⟩,⟨(R u4 Z973 4),Z4585,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),(R Z5477 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2715,Z6719,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z353 4),Z3861,Z7428,(R u4 Z353 4)⟩,⟨Z1136,(R (R Z4807 u78 78) u91 91),Z1136,Z1136⟩,⟨(R u57 Z2086 57),Z5757,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2894,Z6835,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z563 4),Z4108,(R (R Z7596 u30 30) u64 64),(R u4 Z563 4)⟩,⟨Z1320,(R (R Z4954 u91 91) u102 102),Z1320,Z1320⟩,⟨(R Z2240 u111 111),Z6138,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 Z3089 124),(R Z6961 u30 30),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3427,(R (R Z7134 u30 30) u111 111),(R u65 Z23 65)⟩,⟨Z811,Z4397,Z7819,Z811⟩,⟨Z1718,(R Z5223 u102 102),Z1718,Z1718⟩,⟨Z2598,Z6506,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z207 65),Z3713,Z7283,(R u65 Z207 65)⟩,⟨(R u68 Z1012 68),Z4686,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1937,(R Z5530 u102 102),Z1937,Z1937⟩,⟨(R u117 Z2748 117),Z6742,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3931,(R Z7451 u30 30),(R u65 Z415 65)⟩,⟨(R Z1180 u95 95),(R (R Z4845 u78 78) u102 102),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2149,Z5865,Z2149,Z2149⟩,⟨(R u57 Z2928 57),(R Z6866 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z621 u45 45),Z4167,Z7661,(R Z621 u45 45)⟩,⟨Z1349,Z4978,Z1349,Z1349⟩,⟨(R u124 Z2278 124),Z6214,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7009,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3495,(R (R Z7171 u64 64) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨Z890,(R Z4493 u102 102),(R Z7843 u111 111),Z890⟩,⟨Z1788,(R Z5326 u91 91),Z1788,Z1788⟩,⟨Z2645,(R (R Z6565 u30 30) u64 64),Z2645,Z2645⟩⟩,⟨⟨(R Z275 u78 78),Z3775,(R Z7333 u30 30),(R Z275 u78 78)⟩,⟨(R Z1097 u30 30),Z4729,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1999,Z5572,Z1999,Z1999⟩,⟨(R u117 Z2783 117),Z6767,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z466,(R Z4011 u78 78),(R Z7485 u64 64),Z466⟩,⟨Z1215,(R Z4874 u78 78),Z1215,Z1215⟩,⟨Z2178,(R Z5990 u30 30),Z2178,Z2178⟩,⟨(R u57 Z2953 57),Z6895,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z659,Z4210,(R Z7692 u30 30),Z659⟩,⟨Z1490,Z5019,Z1490,Z1490⟩,⟨Z2366,Z6302,Z2366,Z2366⟩,⟨Z3211,Z7038,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3570,(R Z7199 u111 111),(R u4 Z148 4)⟩,⟨Z926,Z4539,Z926,Z926⟩,⟨Z1818,(R Z5427 u91 91),Z1818,Z1818⟩,⟨Z2678,Z6658,Z2678,Z2678⟩⟩,⟨⟨Z327,Z3801,(R Z7385 u111 111),Z327⟩,⟨Z1118,(R (R Z4769 u78 78) u91 91),Z1118,Z1118⟩,⟨Z2031,(R Z5704 u102 102),Z2031,Z2031⟩,⟨(R u117 Z2834 117),(R Z6792 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z523,Z4054,Z7546,Z523⟩,⟨(R u121 Z1270 121),(R Z4922 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2200,Z6058,Z2200,Z2200⟩,⟨(R u57 Z3012 57),(R Z6922 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u31 Z711 31),Z4275,(R Z7750 u30 30),(R u31 Z711 31)⟩,⟨(R u32 (R u31 Z1555 31) 32),Z5072,(R u32 (R u31 Z1555 31) 32),(R u32 (R u31 Z1555 31) 32)⟩,⟨(R Z2426 u48 48),Z6370,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3317,Z7070,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3385,(R Z7115 u111 111),(R u1 Z8 1)⟩,⟨(R (R Z754 u95 95) u111 111),(R Z4350 u91 91),Z7803,(R (R Z754 u95 95) u111 111)⟩,⟨(R u32 Z1623 32),Z5192,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6469,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z169 68),Z3674,(R Z7252 u30 30),(R u68 Z169 68)⟩,⟨(R u4 Z982 4),Z4597,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),(R Z5495 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2729 53),Z6725,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3874,(R Z7433 u64 64),(R u68 Z367 68)⟩,⟨(R u31 Z1146 31),(R (R Z4814 u78 78) u102 102),(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5785,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2901,(R Z6841 u30 30),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z577 68),Z4120,(R (R Z7631 u64 64) u111 111),(R u68 Z577 68)⟩,⟨Z1328,(R Z4960 u91 91),Z1328,Z1328⟩,⟨(R (R Z2263 u48 48) u60 60),(R Z6158 u111 111),(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨(R u124 Z3093 124),(R Z6970 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3443,(R Z7151 u64 64),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z4417,Z7823,(R u65 Z845 65)⟩,⟨Z1735,Z5231,Z1735,Z1735⟩,⟨Z2606,(R Z6538 u30 30),Z2606,Z2606⟩⟩,⟨⟨(R u65 Z214 65),Z3726,(R Z7289 u64 64),(R u65 Z214 65)⟩,⟨(R u53 Z1027 53),Z4694,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1945,Z5537,Z1945,Z1945⟩,⟨(R u53 Z2754 53),Z6746,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3981 u78 78),Z7470,(R u65 Z424 65)⟩,⟨Z1186,(R Z4850 u78 78),Z1186,Z1186⟩,⟨Z2157,Z5954,Z2157,Z2157⟩,⟨(R u121 Z2933 121),Z6874,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z637,Z4175,(R Z7672 u64 64),Z637⟩,⟨(R u32 Z1395 32),(R Z4998 u102 102),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6234,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7018,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3501,Z7182,(R u68 (R u65 Z65 65) 68)⟩,⟨Z899,(R Z4506 u102 102),(R Z7849 u111 111),Z899⟩,⟨Z1793,Z5376,Z1793,Z1793⟩,⟨Z2649,Z6606,Z2649,Z2649⟩⟩,⟨⟨Z281,Z3782,(R Z7343 u30 30),Z281⟩,⟨(R Z1102 u30 30),(R Z4737 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2007,Z5579,Z2007,Z2007⟩,⟨(R Z2805 u102 102),(R Z6776 u111 111),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4026 u78 78),Z7490,(R Z488 u78 78)⟩,⟨(R Z1229 u96 96),(R Z4893 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2182,Z6010,Z2182,Z2182⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6901,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z667,Z4233,Z7706,Z667⟩,⟨(R Z1498 u125 125),Z5027,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2371 u45 45) u48 48),Z6318,(R (R Z2371 u45 45) u48 48),(R (R Z2371 u45 45) u48 48)⟩,⟨(R (R Z3259 u95 95) u125 125),Z7048,(R (R Z3259 u95 95) u125 125),(R (R Z3259 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3613,Z7211,(R u4 Z152 4)⟩,⟨Z941,Z4550,Z941,Z941⟩,⟨(R u4 Z1828 4),(R (R Z5445 u91 91) u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2691 u60 60),Z6674,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z332,Z3826,(R Z7391 u64 64),Z332⟩,⟨Z1122,(R Z4785 u78 78),Z1122,Z1122⟩,⟨(R Z2052 u48 48),Z5719,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2844 117),(R Z6808 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z541,(R Z4064 u91 91),(R Z7563 u64 64),Z541⟩,⟨(R Z1282 u91 91),Z4927,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2210,Z6074,Z2210,Z2210⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6933,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u31 Z715 31),Z4294,(R Z7755 u30 30),(R u31 Z715 31)⟩,⟨(R u32 (R u31 Z1559 31) 32),(R Z5093 u91 91),(R u32 (R u31 Z1559 31) 32),(R u32 (R u31 Z1559 31) 32)⟩,⟨(R u112 Z2494 112),Z6394,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3331,Z7075,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3413,Z7122,(R u1 Z12 1)⟩,⟨Z758,(R Z4361 u91 91),(R Z7807 u64 64),Z758⟩,⟨(R u65 Z1689 65),(R Z5208 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6478,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3684,Z7268,(R u68 Z173 68)⟩,⟨(R u4 Z989 4),Z4616,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),(R Z5504 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2737 117),Z6731,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3878,Z7440,(R u68 Z377 68)⟩,⟨Z1162,(R Z4820 u78 78),Z1162,Z1162⟩,⟨(R u121 Z2123 121),Z5806,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2906,(R (R Z6845 u30 30) u111 111),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z586 68),(R Z4130 u91 91),(R Z7642 u64 64),(R u68 Z586 68)⟩,⟨Z1335,(R Z4967 u102 102),Z1335,Z1335⟩,⟨(R (R Z2267 u48 48) u60 60),Z6174,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u124 Z3097 124),Z6978,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3469,(R Z7160 u111 111),(R u65 Z31 65)⟩,⟨Z859,(R Z4473 u102 102),(R (R Z7831 u64 64) u111 111),Z859⟩,⟨Z1762,(R Z5254 u102 102),Z1762,Z1762⟩,⟨Z2610,(R Z6546 u30 30),Z2610,Z2610⟩⟩,⟨⟨Z228,Z3732,Z7295,Z228⟩,⟨(R u117 Z1058 117),Z4705,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1949,Z5542,Z1949,Z1949⟩,⟨(R u53 Z2758 53),(R Z6754 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3990 u78 78) u91 91),Z7475,(R u65 Z431 65)⟩,⟨Z1195,(R Z4859 u78 78),Z1195,Z1195⟩,⟨Z2161,Z5970,Z2161,Z2161⟩,⟨(R u121 Z2938 121),Z6879,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u109 Z641 109),Z4186,Z7678,(R u109 Z641 109)⟩,⟨(R u32 Z1406 32),Z5003,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u109 Z2339 109),Z6266,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7026 u64 64),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3530,(R Z7187 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z908,Z4513,Z908,Z908⟩,⟨Z1803,Z5414,Z1803,Z1803⟩,⟨Z2661,Z6622,Z2661,Z2661⟩⟩,⟨⟨Z304,Z3787,(R Z7357 u30 30),Z304⟩,⟨Z1107,(R Z4747 u78 78),Z1107,Z1107⟩,⟨Z2022,Z5586,Z2022,Z2022⟩,⟨(R u53 Z2809 53),Z6782,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z493,(R Z4034 u78 78),Z7508,Z493⟩,⟨(R Z1233 u96 96),(R Z4903 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2186,(R Z6026 u64 64),Z2186,Z2186⟩,⟨(R u121 Z2977 121),(R Z6907 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z677 u30 30),Z4245,Z7723,(R Z677 u30 30)⟩,⟨Z1535,Z5046,Z1535,Z1535⟩,⟨(R u112 Z2386 112),Z6334,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 Z3293 112),Z7053,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3633,Z7223,(R u4 Z156 4)⟩,⟨Z950,Z4565,Z950,Z950⟩,⟨(R u4 Z1836 4),(R Z5455 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2697 124),Z6694,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u4 Z339 4),Z3830,(R (R Z7396 u64 64) u111 111),(R u4 Z339 4)⟩,⟨Z1126,(R Z4795 u78 78),Z1126,Z1126⟩,⟨(R u112 Z2061 112),Z5724,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u117 Z2848 117),Z6821,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z546,Z4080,Z7576,Z546⟩,⟨Z1308,Z4936,Z1308,Z1308⟩,⟨Z2224,(R Z6090 u111 111),Z2224,Z2224⟩,⟨(R u121 Z3037 121),Z6940,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u31 Z719 31),Z4310,(R (R Z7760 u30 30) u111 111),(R u31 Z719 31)⟩,⟨(R u32 (R u31 Z1563 31) 32),(R Z5103 u102 102),(R u32 (R u31 Z1563 31) 32),(R u32 (R u31 Z1563 31) 32)⟩,⟨(R u112 Z2498 112),(R Z6409 u30 30),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3352,(R Z7079 u111 111),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,(R Z7129 u30 30),(R u1 Z18 1)⟩,⟨(R Z780 u48 48),(R Z4367 u91 91),Z7813,(R Z780 u48 48)⟩,⟨(R u65 Z1700 65),(R Z5217 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,(R Z6491 u64 64),Z2581,Z2581⟩⟩,⟨⟨(R u1 Z180 1),Z3692,(R Z7275 u111 111),(R u1 Z180 1)⟩,⟨(R u68 Z1004 68),Z4676,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5522 u102 102),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2742 117),Z6737,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z387,Z3882,(R Z7447 u30 30),Z387⟩,⟨(R Z1176 u95 95),(R Z4825 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2136,Z5816,Z2136,Z2136⟩,⟨Z2910,(R Z6860 u111 111),Z2910,Z2910⟩⟩,⟨⟨(R u68 Z592 68),Z4146,(R Z7648 u30 30),(R u68 Z592 68)⟩,⟨Z1339,Z4973,Z1339,Z1339⟩,⟨(R u112 Z2273 112),(R Z6193 u30 30),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u124 Z3101 124),(R Z6989 u111 111),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨Z35,Z3475,(R Z7166 u64 64),Z35⟩,⟨Z882,(R Z4480 u102 102),(R Z7837 u111 111),Z882⟩,⟨Z1770,Z5276,Z1770,Z1770⟩,⟨Z2634,(R Z6554 u30 30),Z2634,Z2634⟩⟩,⟨⟨Z249,Z3754,(R Z7304 u111 111),Z249⟩,⟨(R u117 Z1067 117),Z4716,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,Z5550,Z1984,Z1984⟩,⟨(R u53 Z2762 53),Z6760,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z459,(R (R Z4004 u78 78) u102 102),(R Z7480 u111 111),Z459⟩,⟨Z1205,(R Z4866 u78 78),Z1205,Z1205⟩,⟨Z2171,Z5982,Z2171,Z2171⟩,⟨(R (R u121 Z2945 121) u125 125),Z6884,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z653,(R Z4195 u91 91),(R (R Z7686 u64 64) u111 111),Z653⟩,⟨(R (R Z1441 u91 91) u96 96),Z5010,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6286,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R Z3205 u125 125),(R Z7033 u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3550,Z7195,(R u68 (R u65 Z117 65) 68)⟩,⟨Z915,Z4529,Z915,Z915⟩,⟨Z1814,(R Z5421 u91 91),Z1814,Z1814⟩,⟨Z2669,(R Z6642 u111 111),Z2669,Z2669⟩⟩,⟨⟨Z317,Z3795,(R (R Z7361 u30 30) u64 64),Z317⟩,⟨Z1114,(R (R Z4753 u78 78) u91 91),Z1114,Z1114⟩,⟨(R Z2027 u111 111),(R Z5675 u102 102),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2819 53),Z6788,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z515,(R Z4045 u78 78),(R (R Z7528 u30 30) u111 111),Z515⟩,⟨(R u57 Z1242 57),Z4912,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z6042,Z2194,Z2194⟩,⟨(R u121 Z2981 121),(R Z6914 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z707,Z4251,(R Z7744 u30 30),Z707⟩,⟨(R (R Z1550 u78 78) u96 96),Z5053,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2421,Z6350,Z2421,Z2421⟩,⟨(R u124 Z3301 124),Z7064,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3641,Z7234,(R u68 Z161 68)⟩,⟨(R Z967 u91 91),Z4573,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1851 68),(R Z5469 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2706 124),(R Z6710 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3837,(R Z7413 u30 30),(R u4 Z346 4)⟩,⟨Z1130,(R (R (R Z4801 u78 78) u91 91) u102 102),Z1130,Z1130⟩,⟨(R u112 Z2073 112),Z5749,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2880 u64 64),(R Z6828 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4097,(R Z7585 u111 111),(R u4 Z555 4)⟩,⟨Z1315,Z4948,Z1315,Z1315⟩,⟨(R Z2236 u111 111),Z6110,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 Z3085 124),Z6944,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z723,(R Z4325 u91 91),(R (R Z7765 u30 30) u64 64),Z723⟩,⟨(R u31 Z1568 31),Z5114,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6425,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3359,Z7084,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R Z7108 u30 30),(R u1 Z5 1)⟩,⟨Z736,(R Z4345 u91 91),(R Z7800 u111 111),Z736⟩,⟨(R u32 (R u31 Z1611 31) 32),Z5182,(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6453 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z166 68),Z3649,(R Z7245 u111 111),(R u68 Z166 68)⟩,⟨(R u4 Z976 4),Z4586,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),(R Z5479 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2724 53),(R Z6721 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3866,Z7429,(R u68 Z361 68)⟩,⟨(R u31 Z1137 31),(R (R Z4809 u78 78) u91 91),(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨(R u57 Z2091 57),Z5760,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2895,(R Z6836 u111 111),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z564 4),Z4113,(R Z7615 u111 111),(R u4 Z564 4)⟩,⟨Z1322,(R Z4955 u91 91),Z1322,Z1322⟩,⟨(R Z2241 u111 111),Z6142,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3090 124),Z6965,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3428,(R Z7135 u30 30),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z4407,(R Z7820 u111 111),(R u1 Z814 1)⟩,⟨Z1723,Z5224,Z1723,Z1723⟩,⟨Z2599,Z6526,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z208 65),Z3719,(R Z7284 u111 111),(R u65 Z208 65)⟩,⟨(R u68 Z1013 68),Z4690,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1939,(R Z5531 u102 102),Z1939,Z1939⟩,⟨(R u117 Z2751 117),Z6743,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3959,(R (R Z7452 u30 30) u64 64),(R u65 Z418 65)⟩,⟨(R Z1181 u95 95),(R (R Z4847 u78 78) u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2151,Z5868,Z2151,Z2151⟩,⟨(R u57 Z2929 57),Z6870,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z622 u45 45),Z4169,(R Z7664 u111 111),(R Z622 u45 45)⟩,⟨(R u31 Z1352 31),(R Z4991 u102 102),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u112 Z2279 112),Z6218,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7010,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3496,(R Z7172 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z891,(R Z4497 u102 102),Z7844,Z891⟩,⟨Z1789,Z5339,Z1789,Z1789⟩,⟨Z2646,(R (R Z6566 u30 30) u64 64),Z2646,Z2646⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3776,Z7339,(R (R Z276 u78 78) u102 102)⟩,⟨(R Z1098 u30 30),Z4730,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2000,Z5573,Z2000,Z2000⟩,⟨(R u117 Z2784 117),(R Z6769 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z476,(R Z4013 u78 78),(R Z7486 u111 111),Z476⟩,⟨Z1218,(R Z4875 u78 78),Z1218,Z1218⟩,⟨Z2179,Z5998,Z2179,Z2179⟩,⟨(R u57 Z2954 57),Z6897,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z661,Z4213,(R Z7693 u30 30),Z661⟩,⟨(R (R Z1495 u95 95) u125 125),Z5020,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2367,Z6306,Z2367,Z2367⟩,⟨(R u31 Z3230 31),Z7042,(R u31 Z3230 31),(R u31 Z3230 31)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3581,Z7200,(R u4 Z149 4)⟩,⟨Z935,Z4546,Z935,Z935⟩,⟨(R u4 Z1822 4),(R Z5429 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2679,(R Z6662 u111 111),Z2679,Z2679⟩⟩,⟨⟨Z328,Z3803,(R Z7387 u64 64),Z328⟩,⟨Z1119,(R Z4780 u78 78),Z1119,Z1119⟩,⟨Z2033,(R Z5707 u102 102),Z2033,Z2033⟩,⟨(R u117 Z2835 117),Z6799,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z526,Z4056,Z7548,Z526⟩,⟨(R u121 Z1271 121),Z4923,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2202,(R Z6061 u30 30),Z2202,Z2202⟩,⟨(R u57 Z3013 57),Z6928,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z712,Z4290,(R (R Z7751 u30 30) u111 111),Z712⟩,⟨(R u32 (R u31 Z1556 31) 32),(R Z5076 u102 102),(R u32 (R u31 Z1556 31) 32),(R u32 (R u31 Z1556 31) 32)⟩,⟨(R u112 Z2491 112),Z6377,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3319,Z7071,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3386,(R Z7117 u64 64),(R u1 Z9 1)⟩,⟨(R (R Z755 u95 95) u111 111),(R Z4354 u91 91),Z7804,(R (R Z755 u95 95) u111 111)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5193 u91 91),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6470,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z170 68),Z3675,(R (R Z7254 u30 30) u111 111),(R u68 Z170 68)⟩,⟨(R u4 Z984 4),Z4601,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1865,(R Z5498 u91 91),Z1865,Z1865⟩,⟨(R u53 Z2734 53),Z6726,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3875,(R Z7434 u30 30),(R u68 Z371 68)⟩,⟨Z1156,(R Z4815 u78 78),Z1156,Z1156⟩,⟨(R u121 Z2117 121),Z5788,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2903,(R Z6842 u30 30),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z580 68),Z4122,Z7637,(R u68 Z580 68)⟩,⟨Z1329,(R Z4962 u91 91),Z1329,Z1329⟩,⟨(R Z2264 u48 48),Z6162,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u124 Z3094 124),(R Z6972 u30 30),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3445,Z7154,(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z4418,(R Z7824 u111 111),(R u65 Z849 65)⟩,⟨Z1736,Z5233,Z1736,Z1736⟩,⟨Z2607,(R Z6541 u30 30),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z218 65),Z3727,(R Z7290 u111 111),(R u65 Z218 65)⟩,⟨(R u53 Z1032 53),Z4695,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1946,Z5538,Z1946,Z1946⟩,⟨(R u53 Z2755 53),(R Z6747 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3982 u78 78),(R Z7471 u111 111),(R u65 Z427 65)⟩,⟨(R u32 Z1187 32),(R Z4853 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2158,Z5958,Z2158,Z2158⟩,⟨(R u121 Z2934 121),(R Z6875 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u109 Z638 109),Z4182,(R Z7675 u111 111),(R u109 Z638 109)⟩,⟨Z1396,(R Z5000 u102 102),Z1396,Z1396⟩,⟨(R u109 Z2326 109),(R Z6253 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7019 u111 111),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3505,Z7184,Z88⟩,⟨Z901,(R Z4508 u102 102),(R (R Z7850 u64 64) u111 111),Z901⟩,⟨Z1797,Z5381,Z1797,Z1797⟩,⟨Z2658,Z6610,Z2658,Z2658⟩⟩,⟨⟨Z301,Z3783,(R Z7350 u111 111),Z301⟩,⟨Z1103,(R Z4740 u78 78),Z1103,Z1103⟩,⟨Z2009,Z5580,Z2009,Z2009⟩,⟨Z2806,Z6777,Z2806,Z2806⟩⟩,⟨⟨Z490,(R Z4029 u78 78),Z7504,Z490⟩,⟨(R Z1230 u96 96),(R Z4897 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2183,Z6014,Z2183,Z2183⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6902,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z670,Z4234,Z7707,Z670⟩,⟨(R (R Z1499 u95 95) u125 125),Z5028,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u112 (R u109 Z2375 109) 112),Z6322,(R u112 (R u109 Z2375 109) 112),(R u112 (R u109 Z2375 109) 112)⟩,⟨(R (R (R Z3260 u95 95) u111 111) u125 125),Z7049,(R (R (R Z3260 u95 95) u111 111) u125 125),(R (R (R Z3260 u95 95) u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3617,(R Z7212 u111 111),(R u4 Z153 4)⟩,⟨Z942,Z4552,Z942,Z942⟩,⟨(R u4 Z1831 4),(R (R Z5450 u91 91) u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2692 u60 60),(R Z6678 u111 111),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z333,Z3827,(R Z7392 u111 111),Z333⟩,⟨Z1123,(R (R Z4787 u78 78) u102 102),Z1123,Z1123⟩,⟨Z2053,Z5720,Z2053,Z2053⟩,⟨(R u117 Z2845 117),Z6812,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4075 u102 102),(R Z7568 u30 30),(R Z543 u91 91)⟩,⟨Z1288,Z4928,Z1288,Z1288⟩,⟨Z2215,Z6077,Z2215,Z2215⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6934,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z716,Z4297,(R (R Z7756 u30 30) u111 111),Z716⟩,⟨(R u32 (R u31 Z1560 31) 32),(R Z5096 u91 91),(R u32 (R u31 Z1560 31) 32),(R u32 (R u31 Z1560 31) 32)⟩,⟨(R u112 Z2495 112),(R Z6398 u64 64),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3333,Z7076,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3415,Z7123,(R u1 Z14 1)⟩,⟨(R u32 Z761 32),(R Z4362 u91 91),(R Z7809 u111 111),(R u32 Z761 32)⟩,⟨(R u65 Z1692 65),(R (R Z5210 u91 91) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6486,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z174 68),Z3689,(R Z7269 u111 111),(R u68 Z174 68)⟩,⟨(R u4 Z990 4),Z4620,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5505 u91 91),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2738 117),Z6732,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3879,(R Z7441 u111 111),(R u68 Z378 68)⟩,⟨Z1165,(R Z4821 u78 78),Z1165,Z1165⟩,⟨(R u121 Z2125 121),Z5810,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2907,(R Z6846 u30 30),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z587 68),(R Z4141 u102 102),(R Z7645 u30 30),(R u68 Z587 68)⟩,⟨Z1336,Z4968,Z1336,Z1336⟩,⟨(R (R Z2268 u48 48) u60 60),Z6182,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u124 Z3098 124),(R Z6979 u111 111),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3470,(R Z7162 u64 64),(R u65 Z32 65)⟩,⟨Z864,(R Z4474 u102 102),Z7833,Z864⟩,⟨(R Z1763 u102 102),(R Z5256 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2611,(R Z6549 u30 30),Z2611,Z2611⟩⟩,⟨⟨Z237,Z3749,(R Z7297 u30 30),Z237⟩,⟨(R u117 Z1062 117),Z4708,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1950,Z5545,Z1950,Z1950⟩,⟨(R u53 Z2759 53),Z6756,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z436,(R (R Z3992 u78 78) u91 91),(R Z7476 u111 111),Z436⟩,⟨(R u32 Z1197 32),(R Z4862 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2162,Z5974,Z2162,Z2162⟩,⟨(R u121 Z2942 121),(R Z6880 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u109 Z644 109),Z4188,(R Z7681 u64 64),(R u109 Z644 109)⟩,⟨(R Z1418 u60 60),Z5006,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6270,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3198,(R Z7028 u111 111),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3531,Z7190,(R u4 (R u1 Z92 1) 4)⟩,⟨Z911,Z4514,Z911,Z911⟩,⟨Z1805,Z5417,Z1805,Z1805⟩,⟨Z2665,(R Z6626 u64 64),Z2665,Z2665⟩⟩,⟨⟨Z306,Z3789,(R Z7358 u30 30),Z306⟩,⟨Z1108,(R Z4749 u78 78),Z1108,Z1108⟩,⟨(R Z2024 u111 111),(R Z5662 u102 102),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2810 53),(R Z6783 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z506,(R Z4035 u78 78),(R Z7511 u64 64),Z506⟩,⟨(R Z1234 u96 96),Z4905,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2187,Z6030,Z2187,Z2187⟩,⟨(R u121 Z2978 121),Z6910,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z678 u30 30),Z4246,(R Z7727 u111 111),(R Z678 u30 30)⟩,⟨Z1544,Z5049,Z1544,Z1544⟩,⟨Z2418,(R Z6338 u111 111),Z2418,Z2418⟩,⟨(R u124 Z3295 124),Z7056,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3635,(R Z7224 u111 111),(R u4 Z157 4)⟩,⟨Z956,Z4567,Z956,Z956⟩,⟨(R u4 Z1837 4),(R Z5460 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2700 124),(R Z6698 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3831,(R Z7397 u64 64),(R u4 Z340 4)⟩,⟨Z1127,(R Z4797 u78 78),Z1127,Z1127⟩,⟨(R u112 Z2064 112),Z5738,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2857,Z6823,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z548 4),Z4081,(R Z7577 u64 64),(R u4 Z548 4)⟩,⟨(R Z1310 u30 30),(R Z4937 u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2225,Z6094,Z2225,Z2225⟩,⟨(R u121 Z3039 121),Z6941,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z720,(R Z4314 u91 91),(R Z7761 u30 30),Z720⟩,⟨(R u31 Z1564 31),Z5105,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u112 Z2499 112),(R Z6410 u30 30),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3353,Z7080,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R Z7131 u30 30),(R u65 Z20 65)⟩,⟨(R u112 Z791 112),(R Z4368 u91 91),(R Z7814 u64 64),(R u112 Z791 112)⟩,⟨(R u65 Z1703 65),(R Z5218 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,(R Z6493 u30 30),Z2582,Z2582⟩⟩,⟨⟨(R u1 Z186 1),Z3696,Z7279,(R u1 Z186 1)⟩,⟨(R u68 Z1006 68),Z4677,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1928,(R Z5523 u102 102),Z1928,Z1928⟩,⟨(R u117 Z2744 117),(R Z6738 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3883,(R Z7448 u30 30),(R u1 Z389 1)⟩,⟨(R Z1177 u95 95),(R (R Z4838 u78 78) u102 102),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2140,Z5856,Z2140,Z2140⟩,⟨Z2911,(R Z6862 u64 64),Z2911,Z2911⟩⟩,⟨⟨Z595,Z4149,(R (R Z7649 u30 30) u111 111),Z595⟩,⟨Z1340,Z4974,Z1340,Z1340⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6202,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R u124 Z3102 124),(R Z6991 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3488,(R Z7167 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z885,(R Z4489 u102 102),(R Z7839 u64 64),Z885⟩,⟨Z1776,Z5302,Z1776,Z1776⟩,⟨Z2635,(R (R Z6557 u30 30) u111 111),Z2635,Z2635⟩⟩,⟨⟨Z250,Z3756,Z7305,Z250⟩,⟨(R u117 Z1069 117),Z4718,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1986,Z5553,Z1986,Z1986⟩,⟨(R u53 Z2763 53),(R Z6761 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z461,(R Z4005 u78 78),(R Z7482 u64 64),Z461⟩,⟨Z1209,(R Z4867 u78 78),Z1209,Z1209⟩,⟨Z2173,Z5983,Z2173,Z2173⟩,⟨Z2946,Z6886,Z2946,Z2946⟩⟩,⟨⟨Z654,Z4198,(R Z7687 u64 64),Z654⟩,⟨Z1447,Z5011,Z1447,Z1447⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R Z6290 u64 64),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨(R Z3206 u125 125),(R Z7034 u111 111),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3563,Z7196,(R u68 (R u65 Z118 65) 68)⟩,⟨Z916,Z4533,Z916,Z916⟩,⟨Z1815,(R Z5422 u91 91),Z1815,Z1815⟩,⟨Z2670,Z6646,Z2670,Z2670⟩⟩,⟨⟨Z321,Z3797,Z7379,Z321⟩,⟨Z1115,(R (R Z4756 u78 78) u102 102),Z1115,Z1115⟩,⟨(R Z2028 u111 111),(R Z5676 u102 102),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2820 53),Z6789,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z517,(R Z4046 u78 78),(R (R Z7530 u30 30) u64 64),Z517⟩,⟨(R u57 Z1248 57),Z4917,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2195,Z6046,Z2195,Z2195⟩,⟨(R u121 Z2982 121),Z6915,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u31 Z708 31),Z4252,(R (R Z7745 u30 30) u111 111),(R u31 Z708 31)⟩,⟨(R Z1551 u78 78),Z5056,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R Z2423 u45 45) u48 48),Z6358,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨(R u124 (R u112 Z3302 112) 124),(R Z7065 u111 111),(R u124 (R u112 Z3302 112) 124),(R u124 (R u112 Z3302 112) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3642,(R Z7235 u111 111),(R u68 Z162 68)⟩,⟨(R Z968 u91 91),Z4574,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1853 68),(R Z5471 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2707 124),Z6713,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3839,(R Z7420 u111 111),(R u4 Z347 4)⟩,⟨Z1132,(R (R Z4802 u78 78) u91 91),Z1132,Z1132⟩,⟨(R u112 Z2076 112),Z5752,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2881 u64 64),(R Z6829 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4104,(R Z7587 u64 64),(R u4 Z557 4)⟩,⟨Z1316,Z4950,Z1316,Z1316⟩,⟨(R Z2237 u111 111),Z6118,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3086 124),(R Z6945 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u31 Z724 31),(R Z4326 u91 91),(R (R Z7766 u30 30) u111 111),(R u31 Z724 31)⟩,⟨(R u31 Z1570 31),(R Z5128 u102 102),(R u31 Z1570 31),(R u31 Z1570 31)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6430,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3372,(R Z7085 u30 30),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,Z7112,(R u1 Z6 1)⟩,⟨Z742,(R Z4346 u91 91),Z7801,Z742⟩,⟨(R u32 (R u31 Z1612 31) 32),Z5186,(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6454 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z167 68),Z3651,(R Z7247 u64 64),(R u68 Z167 68)⟩,⟨(R u4 Z978 4),Z4587,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),(R Z5480 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2725 53),Z6723,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3868,Z7430,(R u68 Z365 68)⟩,⟨Z1141,(R (R Z4811 u78 78) u91 91),Z1141,Z1141⟩,⟨(R u57 Z2093 57),Z5778,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2897,(R Z6838 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z566 4),Z4116,(R Z7620 u111 111),(R u4 Z566 4)⟩,⟨Z1325,(R Z4956 u91 91),Z1325,Z1325⟩,⟨Z2242,Z6146,Z2242,Z2242⟩,⟨(R u124 Z3091 124),Z6967,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3430,(R (R Z7136 u30 30) u64 64),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z4413,Z7821,(R u65 Z840 65)⟩,⟨Z1729,Z5226,Z1729,Z1729⟩,⟨Z2601,(R Z6530 u64 64),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z212 65),Z3721,(R Z7287 u111 111),(R u65 Z212 65)⟩,⟨(R u68 Z1015 68),Z4692,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1940,Z5532,Z1940,Z1940⟩,⟨(R (R u117 Z2752 117) u125 125),Z6744,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z3971,Z7464,(R u65 Z421 65)⟩,⟨Z1182,(R (R Z4848 u78 78) u102 102),Z1182,Z1182⟩,⟨Z2152,Z5871,Z2152,Z2152⟩,⟨(R u121 Z2930 121),(R Z6871 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z623 u45 45),Z4173,(R Z7666 u64 64),(R Z623 u45 45)⟩,⟨(R u31 Z1358 31),(R Z4992 u102 102),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u124 (R u112 Z2280 112) 124),(R Z6222 u111 111),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7013 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3498,Z7173,(R u68 (R u65 Z63 65) 68)⟩,⟨Z895,(R Z4498 u102 102),(R Z7845 u64 64),Z895⟩,⟨Z1790,(R Z5359 u102 102),Z1790,Z1790⟩,⟨Z2647,(R (R Z6567 u30 30) u64 64),Z2647,Z2647⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3778,(R Z7340 u111 111),(R (R Z279 u78 78) u102 102)⟩,⟨(R Z1100 u30 30),Z4732,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2003,Z5576,Z2003,Z2003⟩,⟨(R u117 Z2786 117),Z6773,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z482,(R Z4016 u78 78),(R (R Z7487 u64 64) u111 111),Z482⟩,⟨Z1221,(R Z4890 u78 78),Z1221,Z1221⟩,⟨Z2180,Z6002,Z2180,Z2180⟩,⟨(R u57 Z2955 57),(R Z6898 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z663,Z4220,(R (R Z7694 u30 30) u111 111),Z663⟩,⟨(R (R Z1496 u95 95) u125 125),Z5023,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2368,(R Z6309 u30 30),Z2368,Z2368⟩,⟨(R Z3232 u64 64),(R Z7043 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3585,(R Z7201 u64 64),(R u4 Z150 4)⟩,⟨Z938,Z4548,Z938,Z938⟩,⟨(R u4 Z1825 4),(R Z5430 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2689,Z6666,Z2689,Z2689⟩⟩,⟨⟨Z329,Z3806,Z7388,Z329⟩,⟨Z1120,(R Z4783 u78 78),Z1120,Z1120⟩,⟨Z2034,Z5708,Z2034,Z2034⟩,⟨(R u117 Z2836 117),Z6800,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z532,(R Z4062 u91 91),(R Z7551 u64 64),Z532⟩,⟨(R u121 Z1279 121),(R Z4925 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,(R Z6062 u30 30),Z2207,Z2207⟩,⟨(R u57 Z3014 57),(R Z6929 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u31 Z713 31),Z4291,(R (R Z7753 u30 30) u64 64),(R u31 Z713 31)⟩,⟨(R u32 (R u31 Z1557 31) 32),(R (R Z5090 u91 91) u102 102),(R u32 (R u31 Z1557 31) 32),(R u32 (R u31 Z1557 31) 32)⟩,⟨(R u112 Z2492 112),Z6379,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3323,(R Z7072 u30 30),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3390,(R Z7118 u30 30),(R u1 Z10 1)⟩,⟨(R (R Z756 u95 95) u111 111),(R Z4355 u91 91),(R Z7805 u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨Z1659,(R Z5196 u102 102),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6471,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z171 68),Z3677,(R (R Z7256 u30 30) u64 64),(R u68 Z171 68)⟩,⟨(R u4 Z986 4),Z4605,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,(R Z5499 u91 91),Z1871,Z1871⟩,⟨(R u53 Z2735 53),Z6727,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3876,Z7438,(R u68 Z372 68)⟩,⟨Z1158,(R Z4816 u78 78),Z1158,Z1158⟩,⟨(R u121 Z2119 121),Z5802,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2904,(R Z6843 u30 30),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z581 68),Z4126,Z7638,(R u68 Z581 68)⟩,⟨Z1330,(R Z4964 u91 91),Z1330,Z1330⟩,⟨(R (R Z2265 u48 48) u60 60),(R Z6166 u64 64),(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨(R u124 Z3095 124),Z6974,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3446,(R Z7155 u111 111),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z4419,(R Z7827 u111 111),(R u65 Z851 65)⟩,⟨(R Z1760 u102 102),Z5234,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2608,(R Z6542 u30 30),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z219 65),Z3729,(R (R Z7291 u64 64) u111 111),(R u65 Z219 65)⟩,⟨(R u117 Z1053 117),Z4701,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1947,Z5540,Z1947,Z1947⟩,⟨(R u53 Z2756 53),Z6749,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3984 u78 78),Z7472,(R u65 Z428 65)⟩,⟨(R u32 Z1190 32),(R Z4855 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2159,Z5962,Z2159,Z2159⟩,⟨(R u121 Z2936 121),(R Z6877 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z639,Z4184,Z7676,Z639⟩,⟨Z1397,(R Z5001 u102 102),Z1397,Z1397⟩,⟨(R u109 Z2328 109),(R Z6254 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7021 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3506,(R Z7185 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨Z903,(R Z4510 u102 102),(R Z7851 u64 64),Z903⟩,⟨Z1799,Z5386,Z1799,Z1799⟩,⟨Z2659,Z6614,Z2659,Z2659⟩⟩,⟨⟨Z302,Z3784,(R Z7352 u64 64),Z302⟩,⟨Z1104,(R Z4741 u78 78),Z1104,Z1104⟩,⟨Z2010,Z5582,Z2010,Z2010⟩,⟨(R u53 Z2807 53),(R Z6778 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4032 u78 78),Z7506,(R Z491 u78 78)⟩,⟨Z1231,(R Z4899 u78 78),Z1231,Z1231⟩,⟨Z2184,(R Z6018 u111 111),Z2184,Z2184⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6905,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R Z675 u30 30),Z4238,Z7708,(R Z675 u30 30)⟩,⟨Z1531,Z5043,Z1531,Z1531⟩,⟨(R u112 (R u109 Z2377 109) 112),Z6326,(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨(R (R (R Z3261 u95 95) u111 111) u125 125),(R Z7050 u111 111),(R (R (R Z3261 u95 95) u111 111) u125 125),(R (R (R Z3261 u95 95) u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3620,(R Z7217 u30 30),(R u4 Z154 4)⟩,⟨Z944,Z4554,Z944,Z944⟩,⟨(R u4 Z1833 4),(R (R Z5452 u91 91) u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2694 124),Z6682,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z334,Z3828,(R Z7394 u64 64),Z334⟩,⟨Z1124,(R Z4789 u78 78),Z1124,Z1124⟩,⟨(R Z2055 u48 48),Z5721,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2846 117),(R Z6815 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4076 u102 102),Z7574,(R Z544 u91 91)⟩,⟨Z1296,Z4933,Z1296,Z1296⟩,⟨Z2219,Z6078,Z2219,Z2219⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6935,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u31 Z717 31),Z4298,(R (R Z7758 u30 30) u64 64),(R u31 Z717 31)⟩,⟨(R u32 (R u31 Z1561 31) 32),(R Z5098 u91 91),(R u32 (R u31 Z1561 31) 32),(R u32 (R u31 Z1561 31) 32)⟩,⟨(R u112 Z2496 112),Z6402,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3341,Z7077,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,Z7124,(R u1 Z15 1)⟩,⟨(R u32 Z770 32),(R Z4365 u91 91),Z7810,(R u32 Z770 32)⟩,⟨(R u65 Z1694 65),(R Z5211 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,(R Z6489 u64 64),Z2576,Z2576⟩⟩,⟨⟨Z175,Z3690,(R Z7271 u64 64),Z175⟩,⟨(R u68 Z999 68),Z4673,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),(R Z5508 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2740 117),Z6733,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3880,(R Z7443 u64 64),(R u68 Z379 68)⟩,⟨Z1167,(R Z4822 u78 78),Z1167,Z1167⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5812,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2908,(R (R Z6847 u30 30) u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z589 68),(R Z4143 u102 102),(R Z7646 u30 30),(R u68 Z589 68)⟩,⟨Z1337,Z4969,Z1337,Z1337⟩,⟨(R u112 Z2269 112),Z6186,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u124 Z3099 124),(R Z6981 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3471,Z7163,(R u65 Z33 65)⟩,⟨Z873,(R Z4476 u102 102),(R Z7834 u111 111),Z873⟩,⟨(R Z1764 u102 102),Z5259,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2613,(R Z6550 u30 30),Z2613,Z2613⟩⟩,⟨⟨Z243,Z3750,Z7301,Z243⟩,⟨(R u117 Z1064 117),Z4713,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1977,Z5546,Z1977,Z1977⟩,⟨(R u53 Z2760 53),Z6758,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z440,(R Z3993 u78 78),(R Z7478 u64 64),Z440⟩,⟨(R u32 Z1200 32),(R Z4863 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2164,Z5978,Z2164,Z2164⟩,⟨(R u121 Z2943 121),(R (R Z6882 u64 64) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u109 Z645 109),Z4190,(R Z7682 u111 111),(R u109 Z645 109)⟩,⟨(R u124 Z1435 124),Z5007,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z6274,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3200,(R Z7030 u64 64),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3533,Z7191,(R u68 (R u65 Z115 65) 68)⟩,⟨Z913,Z4517,Z913,Z913⟩,⟨Z1808,(R (R Z5419 u91 91) u102 102),Z1808,Z1808⟩,⟨Z2666,Z6630,Z2666,Z2666⟩⟩,⟨⟨Z315,Z3793,(R (R Z7359 u30 30) u111 111),Z315⟩,⟨Z1110,(R Z4750 u78 78),Z1110,Z1110⟩,⟨(R Z2025 u111 111),(R Z5663 u102 102),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2817 53),Z6786,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z512,(R Z4036 u78 78),Z7514,Z512⟩,⟨Z1235,(R Z4906 u91 91),Z1235,Z1235⟩,⟨Z2188,Z6034,Z2188,Z2188⟩,⟨(R u121 Z2979 121),Z6912,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z705,Z4248,(R (R Z7731 u64 64) u111 111),Z705⟩,⟨(R (R Z1547 u78 78) u96 96),Z5050,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2419,Z6342,Z2419,Z2419⟩,⟨(R u124 (R u112 Z3296 112) 124),(R Z7058 u30 30),(R u124 (R u112 Z3296 112) 124),(R u124 (R u112 Z3296 112) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3637,(R Z7226 u64 64),(R u4 Z158 4)⟩,⟨(R Z964 u91 91),Z4569,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1838 4),(R Z5463 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2701 124),(R Z6702 u111 111),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3833,(R Z7401 u30 30),(R u4 Z341 4)⟩,⟨Z1128,(R Z4798 u78 78),Z1128,Z1128⟩,⟨(R u112 Z2065 112),Z5742,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2859,Z6825,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z551 4),Z4084,(R Z7578 u30 30),(R u4 Z551 4)⟩,⟨(R Z1311 u30 30),Z4942,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2230,(R Z6098 u64 64),Z2230,Z2230⟩,⟨(R u124 Z3083 124),Z6942,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u31 Z721 31),(R Z4315 u91 91),(R (R Z7762 u30 30) u64 64),(R u31 Z721 31)⟩,⟨(R u31 Z1565 31),Z5110,(R u31 Z1565 31),(R u31 Z1565 31)⟩,⟨(R u112 Z2500 112),Z6418,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3355,(R Z7081 u64 64),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R Z7132 u30 30),(R u65 Z21 65)⟩,⟨(R u112 Z793 112),Z4377,(R (R Z7816 u64 64) u111 111),(R u112 Z793 112)⟩,⟨Z1706,(R Z5220 u91 91),Z1706,Z1706⟩,⟨Z2583,(R Z6494 u30 30),Z2583,Z2583⟩⟩,⟨⟨(R u65 Z202 65),Z3707,(R Z7280 u111 111),(R u65 Z202 65)⟩,⟨(R u68 Z1008 68),Z4678,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1931,(R Z5527 u102 102),Z1931,Z1931⟩,⟨(R u117 Z2745 117),Z6740,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3884,(R Z7449 u30 30),(R u1 Z392 1)⟩,⟨Z1178,(R (R Z4839 u78 78) u102 102),Z1178,Z1178⟩,⟨Z2145,Z5859,Z2145,Z2145⟩,⟨(R u57 Z2917 57),Z6863,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z599,Z4153,(R (R Z7651 u30 30) u64 64),Z599⟩,⟨(R u31 Z1346 31),Z4975,(R u31 Z1346 31),(R u31 Z1346 31)⟩,⟨(R u112 Z2275 112),Z6206,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u124 Z3103 124),(R (R Z6998 u30 30) u111 111),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3489,Z7168,(R u4 (R u1 Z37 1) 4)⟩,⟨Z887,(R Z4490 u102 102),(R (R Z7841 u64 64) u111 111),Z887⟩,⟨Z1782,Z5306,Z1782,Z1782⟩,⟨Z2637,(R Z6561 u30 30),Z2637,Z2637⟩⟩,⟨⟨Z251,Z3757,(R Z7306 u64 64),Z251⟩,⟨Z1076,Z4719,Z1076,Z1076⟩,⟨Z1995,Z5554,Z1995,Z1995⟩,⟨(R u117 Z2780 117),(R Z6763 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z462,(R Z4008 u78 78),(R Z7483 u111 111),Z462⟩,⟨Z1211,(R Z4870 u78 78),Z1211,Z1211⟩,⟨Z2175,Z5986,Z2175,Z2175⟩,⟨(R u57 Z2951 57),Z6888,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z656,Z4199,(R Z7690 u30 30),Z656⟩,⟨Z1479,Z5012,Z1479,Z1479⟩,⟨Z2348,Z6294,Z2348,Z2348⟩,⟨(R Z3207 u125 125),(R (R Z7035 u64 64) u111 111),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3566,Z7197,(R u4 Z145 4)⟩,⟨Z917,Z4537,Z917,Z917⟩,⟨Z1816,(R Z5425 u91 91),Z1816,Z1816⟩,⟨Z2672,(R Z6650 u64 64),Z2672,Z2672⟩⟩,⟨⟨Z322,Z3799,(R Z7380 u111 111),Z322⟩,⟨Z1116,(R Z4764 u78 78),Z1116,Z1116⟩,⟨(R Z2029 u111 111),(R Z5678 u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2822 53),(R Z6790 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z518,(R Z4047 u78 78),Z7540,Z518⟩,⟨(R u57 Z1250 57),Z4920,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2196,Z6050,Z2196,Z2196⟩,⟨(R u57 Z3010 57),(R Z6916 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z709,(R Z4254 u91 91),(R (R Z7747 u30 30) u64 64),Z709⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5058 u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R Z2424 u45 45) u48 48),(R Z6361 u30 30),(R (R Z2424 u45 45) u48 48),(R (R Z2424 u45 45) u48 48)⟩,⟨(R u112 Z3304 112),Z7066,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3644,(R Z7237 u64 64),(R u68 Z163 68)⟩,⟨(R Z969 u91 91),Z4576,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1854 68),(R Z5472 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2709 124),Z6716,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u4 Z351 4),Z3841,(R Z7424 u30 30),(R u4 Z351 4)⟩,⟨(R u31 Z1134 31),(R (R Z4803 u78 78) u91 91),(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨(R Z2079 u102 102),Z5755,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R Z2883 u64 64),Z6831,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4106,(R (R Z7594 u30 30) u111 111),(R u4 Z560 4)⟩,⟨Z1317,Z4951,Z1317,Z1317⟩,⟨(R Z2238 u111 111),(R Z6129 u30 30),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u124 Z3087 124),Z6953,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u31 Z725 31),(R Z4327 u91 91),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u31 Z725 31)⟩,⟨(R u31 Z1571 31),(R Z5137 u102 102),(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6442,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3373,Z7087,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,Z7114,(R u1 Z7 1)⟩,⟨(R Z753 u111 111),(R Z4349 u91 91),(R Z7802 u64 64),(R Z753 u111 111)⟩,⟨(R u32 (R u31 Z1614 31) 32),Z5189,(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6462,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z168 68),Z3672,(R Z7250 u30 30),(R u68 Z168 68)⟩,⟨(R u4 Z980 4),Z4588,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),(R Z5494 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2728 53),Z6724,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3873,(R Z7431 u111 111),(R u68 Z366 68)⟩,⟨(R u31 Z1143 31),(R (R Z4812 u78 78) u91 91),(R u31 Z1143 31),(R u31 Z1143 31)⟩,⟨(R u121 Z2112 121),Z5782,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2898,(R Z6840 u30 30),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z574 68),Z4118,(R Z7627 u111 111),(R u68 Z574 68)⟩,⟨Z1326,(R Z4957 u91 91),Z1326,Z1326⟩,⟨Z2246,Z6150,Z2246,Z2246⟩,⟨(R u124 Z3092 124),(R Z6968 u111 111),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3441,Z7148,(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4414,(R Z7822 u64 64),(R u65 Z843 65)⟩,⟨Z1734,Z5230,Z1734,Z1734⟩,⟨Z2602,(R Z6537 u30 30),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z213 65),Z3725,Z7288,(R u65 Z213 65)⟩,⟨(R u68 Z1016 68),Z4693,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1942,Z5536,Z1942,Z1942⟩,⟨Z2753,(R Z6745 u111 111),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z422 65),(R Z3973 u78 78),Z7468,(R u65 Z422 65)⟩,⟨(R u32 Z1184 32),(R Z4849 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2154,Z5923,Z2154,Z2154⟩,⟨(R u121 Z2932 121),(R Z6873 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z625 u45 45),Z4174,(R Z7670 u111 111),(R Z625 u45 45)⟩,⟨Z1394,(R Z4993 u102 102),Z1394,Z1394⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z6230 u64 64),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3158,(R Z7015 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3500,Z7176,(R u68 (R u65 Z64 65) 68)⟩,⟨Z897,(R Z4499 u102 102),(R (R Z7847 u64 64) u111 111),Z897⟩,⟨Z1791,(R Z5361 u102 102),Z1791,Z1791⟩,⟨Z2648,Z6602,Z2648,Z2648⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3780,(R Z7342 u64 64),(R (R Z280 u78 78) u102 102)⟩,⟨(R Z1101 u30 30),(R (R Z4736 u78 78) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2004,Z5577,Z2004,Z2004⟩,⟨(R u117 Z2788 117),Z6775,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4025 u78 78),(R Z7488 u64 64),(R Z487 u78 78)⟩,⟨Z1224,(R Z4892 u78 78),Z1224,Z1224⟩,⟨Z2181,Z6006,Z2181,Z2181⟩,⟨(R u57 Z2956 57),(R Z6900 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z665,Z4230,(R (R Z7696 u30 30) u64 64),Z665⟩,⟨(R (R Z1497 u95 95) u125 125),Z5025,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R Z2370 u45 45) u48 48),(R Z6310 u30 30),(R (R Z2370 u45 45) u48 48),(R (R Z2370 u45 45) u48 48)⟩,⟨(R (R Z3258 u111 111) u125 125),Z7047,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3586,(R Z7205 u30 30),(R u4 Z151 4)⟩,⟨Z940,Z4549,Z940,Z940⟩,⟨(R u4 Z1827 4),(R (R Z5444 u91 91) u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2690 u60 60),(R Z6670 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z330,Z3823,(R Z7389 u111 111),Z330⟩,⟨Z1121,(R (R Z4784 u78 78) u91 91),Z1121,Z1121⟩,⟨Z2040,Z5716,Z2040,Z2040⟩,⟨(R u117 Z2843 117),Z6801,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4063 u91 91),(R Z7561 u111 111),(R Z540 u91 91)⟩,⟨(R u121 Z1280 121),Z4926,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2208,Z6070,Z2208,Z2208⟩,⟨(R u57 Z3015 57),(R Z6931 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z714,Z4293,(R Z7754 u30 30),Z714⟩,⟨(R u32 (R u31 Z1558 31) 32),(R Z5092 u91 91),(R u32 (R u31 Z1558 31) 32),(R u32 (R u31 Z1558 31) 32)⟩,⟨(R u112 Z2493 112),Z6382,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3325,Z7074,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3412,Z7120,(R u1 Z11 1)⟩,⟨(R (R Z757 u95 95) u111 111),(R Z4356 u91 91),Z7806,(R (R Z757 u95 95) u111 111)⟩,⟨(R u1 Z1663 1),Z5207,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6474,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3683,Z7266,(R u68 Z172 68)⟩,⟨(R u4 Z987 4),Z4606,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1874 53),(R Z5502 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),(R Z6728 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3877,Z7439,(R u68 Z373 68)⟩,⟨Z1161,(R Z4817 u78 78),Z1161,Z1161⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5803,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2905,(R Z6844 u30 30),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z583 68),(R Z4129 u91 91),(R Z7640 u111 111),(R u68 Z583 68)⟩,⟨Z1331,(R Z4965 u91 91),Z1331,Z1331⟩,⟨(R Z2266 u60 60),Z6170,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3096 124),Z6976,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3456,Z7159,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z4420,(R Z7829 u64 64),(R u65 Z854 65)⟩,⟨(R Z1761 u102 102),(R Z5248 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2609,(R Z6545 u30 30),Z2609,Z2609⟩⟩,⟨⟨Z225,Z3730,(R Z7292 u64 64),Z225⟩,⟨(R u117 Z1056 117),Z4702,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1948,Z5541,Z1948,Z1948⟩,⟨(R u53 Z2757 53),Z6750,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3987 u78 78),(R Z7473 u64 64),(R u65 Z430 65)⟩,⟨(R u32 Z1191 32),(R Z4858 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2160,Z5966,Z2160,Z2160⟩,⟨(R u121 Z2937 121),(R Z6878 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u109 Z640 109),Z4185,(R Z7677 u64 64),(R u109 Z640 109)⟩,⟨(R u32 Z1405 32),Z5002,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u109 Z2330 109),Z6262,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3183 u30 30),Z7023,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3527,Z7186,(R u4 (R u1 Z90 1) 4)⟩,⟨Z905,(R Z4512 u102 102),(R (R Z7852 u64 64) u111 111),Z905⟩,⟨Z1802,Z5388,Z1802,Z1802⟩,⟨Z2660,(R Z6618 u111 111),Z2660,Z2660⟩⟩,⟨⟨Z303,Z3786,(R Z7356 u30 30),Z303⟩,⟨Z1105,(R Z4745 u78 78),Z1105,Z1105⟩,⟨Z2016,Z5583,Z2016,Z2016⟩,⟨(R u53 Z2808 53),Z6781,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4033 u78 78),Z7507,(R Z492 u78 78)⟩,⟨(R Z1232 u96 96),(R Z4900 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2185,Z6022,Z2185,Z2185⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6906,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z676 u30 30),Z4239,Z7719,(R Z676 u30 30)⟩,⟨Z1533,Z5045,Z1533,Z1533⟩,⟨(R u109 Z2380 109),Z6330,(R u109 Z2380 109),(R u109 Z2380 109)⟩,⟨(R (R (R Z3263 u95 95) u111 111) u125 125),(R Z7052 u64 64),(R (R (R Z3263 u95 95) u111 111) u125 125),(R (R (R Z3263 u95 95) u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3632,Z7220,(R u4 Z155 4)⟩,⟨Z947,Z4556,Z947,Z947⟩,⟨(R u4 Z1834 4),(R (R Z5453 u91 91) u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2696,(R Z6686 u64 64),Z2696,Z2696⟩⟩,⟨⟨(R u4 Z335 4),Z3829,(R Z7395 u111 111),(R u4 Z335 4)⟩,⟨Z1125,(R Z4794 u78 78),Z1125,Z1125⟩,⟨(R Z2056 u48 48),Z5723,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2847 117),(R Z6819 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z545 u91 91),Z4077,(R Z7575 u111 111),(R Z545 u91 91)⟩,⟨Z1302,Z4935,Z1302,Z1302⟩,⟨Z2223,Z6082,Z2223,Z2223⟩,⟨(R u121 Z3036 121),(R Z6936 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z718,Z4306,(R Z7759 u30 30),Z718⟩,⟨(R u32 (R u31 Z1562 31) 32),(R Z5101 u91 91),(R u32 (R u31 Z1562 31) 32),(R u32 (R u31 Z1562 31) 32)⟩,⟨(R u112 Z2497 112),Z6406,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3351,Z7078,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3418,(R Z7125 u111 111),(R u1 Z16 1)⟩,⟨(R u32 Z772 32),(R Z4366 u91 91),(R Z7812 u111 111),(R u32 Z772 32)⟩,⟨(R u65 Z1698 65),(R Z5213 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2580,(R Z6490 u64 64),Z2580,Z2580⟩⟩,⟨⟨(R u1 Z176 1),Z3691,Z7274,(R u1 Z176 1)⟩,⟨(R u68 Z1002 68),Z4674,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5521 u102 102),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2741 117),Z6736,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z384,Z3881,(R Z7445 u30 30),Z384⟩,⟨Z1174,(R Z4824 u78 78),Z1174,Z1174⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5813,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2909,Z6859,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z590 68),Z4145,(R Z7647 u30 30),(R u68 Z590 68)⟩,⟨Z1338,Z4970,Z1338,Z1338⟩,⟨(R u124 Z2271 124),Z6190,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3100 124),Z6986,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3472,(R Z7164 u111 111),(R u65 Z34 65)⟩,⟨Z879,(R Z4477 u102 102),Z7835,Z879⟩,⟨Z1765,Z5273,Z1765,Z1765⟩,⟨Z2623,(R Z6553 u30 30),Z2623,Z2623⟩⟩,⟨⟨Z248,Z3753,Z7303,Z248⟩,⟨(R u117 Z1065 117),Z4714,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1982,Z5547,Z1982,Z1982⟩,⟨(R u53 Z2761 53),Z6759,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z453,(R (R Z4001 u78 78) u102 102),Z7479,Z453⟩,⟨(R u32 Z1202 32),(R Z4864 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2166,Z5981,Z2166,Z2166⟩,⟨(R u121 Z2944 121),(R Z6883 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4194 u91 91),(R Z7684 u64 64),(R Z646 u78 78)⟩,⟨(R u124 Z1436 124),Z5008,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6278,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3204,(R Z7031 u111 111),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3534,(R Z7192 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨Z914,Z4520,Z914,Z914⟩,⟨Z1813,(R Z5420 u91 91),Z1813,Z1813⟩,⟨Z2667,Z6634,Z2667,Z2667⟩⟩,⟨⟨Z316,Z3794,(R Z7360 u30 30),Z316⟩,⟨Z1113,(R Z4752 u78 78),Z1113,Z1113⟩,⟨Z2026,(R Z5671 u102 102),Z2026,Z2026⟩,⟨(R u53 Z2818 53),Z6787,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z514,(R Z4042 u78 78),Z7515,Z514⟩,⟨(R u57 Z1239 57),Z4911,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨(R u121 Z2980 121),Z6913,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z706,Z4250,(R Z7743 u30 30),Z706⟩,⟨(R (R Z1549 u78 78) u96 96),Z5052,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2420,(R Z6346 u64 64),Z2420,Z2420⟩,⟨(R u112 Z3298 112),Z7062,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3639,Z7227,(R u68 Z160 68)⟩,⟨Z966,Z4570,Z966,Z966⟩,⟨(R u68 Z1848 68),(R Z5464 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2703 124),(R (R Z6706 u64 64) u111 111),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3835,Z7404,(R u4 Z345 4)⟩,⟨Z1129,(R (R Z4799 u78 78) u91 91),Z1129,Z1129⟩,⟨Z2066,Z5746,Z2066,Z2066⟩,⟨Z2878,(R Z6826 u111 111),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z554 4),Z4088,Z7584,(R u4 Z554 4)⟩,⟨(R Z1313 u30 30),Z4943,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2235,Z6106,Z2235,Z2235⟩,⟨(R u124 Z3084 124),(R Z6943 u111 111),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u31 Z722 31),(R (R Z4322 u91 91) u102 102),(R (R Z7763 u30 30) u111 111),(R u31 Z722 31)⟩,⟨(R u31 Z1566 31),Z5111,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R u112 (R Z2501 u111 111) 112),Z6422,(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3357,Z7083,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,(R Z7133 u30 30),(R u65 Z22 65)⟩,⟨(R (R Z805 u78 78) u96 96),Z4379,(R Z7817 u64 64),(R (R Z805 u78 78) u96 96)⟩,⟨Z1712,(R Z5221 u91 91),Z1712,Z1712⟩,⟨Z2585,Z6502,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z206 65),Z3710,(R Z7282 u64 64),(R u65 Z206 65)⟩,⟨(R u68 Z1010 68),Z4679,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1935,(R Z5528 u102 102),Z1935,Z1935⟩,⟨(R u117 Z2747 117),Z6741,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3915 u91 91),(R (R Z7450 u30 30) u111 111),(R u1 Z398 1)⟩,⟨(R Z1179 u95 95),(R (R Z4840 u78 78) u102 102),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2147,Z5862,Z2147,Z2147⟩,⟨(R u57 Z2921 57),Z6865,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z620,Z4165,Z7660,Z620⟩,⟨(R u31 Z1347 31),Z4977,(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨(R u124 Z2276 124),Z6210,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3104 124),(R (R Z7000 u30 30) u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3493,(R Z7169 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z888,(R Z4491 u102 102),(R Z7842 u64 64),Z888⟩,⟨Z1787,Z5309,Z1787,Z1787⟩,⟨Z2639,(R Z6562 u30 30),Z2639,Z2639⟩⟩,⟨⟨Z254,Z3763,(R Z7329 u111 111),Z254⟩,⟨Z1088,Z4720,Z1088,Z1088⟩,⟨Z1998,Z5558,Z1998,Z1998⟩,⟨(R u117 Z2781 117),Z6764,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z464,(R Z4009 u78 78),Z7484,Z464⟩,⟨Z1212,(R Z4872 u78 78),Z1212,Z1212⟩,⟨Z2177,(R Z5989 u30 30),Z2177,Z2177⟩,⟨(R u57 Z2952 57),(R Z6891 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z657,(R Z4206 u102 102),(R Z7691 u30 30),Z657⟩,⟨Z1481,Z5017,Z1481,Z1481⟩,⟨Z2365,Z6298,Z2365,Z2365⟩,⟨(R Z3209 u125 125),(R Z7036 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3568,Z7198,(R u4 Z147 4)⟩,⟨Z922,Z4538,Z922,Z922⟩,⟨Z1817,(R Z5426 u91 91),Z1817,Z1817⟩,⟨Z2673,Z6654,Z2673,Z2673⟩⟩,⟨⟨Z323,Z3800,Z7384,Z323⟩,⟨Z1117,(R Z4767 u78 78),Z1117,Z1117⟩,⟨Z2030,(R Z5697 u102 102),Z2030,Z2030⟩,⟨(R u117 Z2833 117),Z6791,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z520,(R Z4048 u78 78),(R Z7545 u64 64),Z520⟩,⟨(R u121 Z1268 121),Z4921,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z6054,Z2198,Z2198⟩,⟨(R u57 Z3011 57),Z6917,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z710,(R Z4266 u102 102),(R Z7749 u30 30),Z710⟩,⟨(R u32 (R u31 Z1554 31) 32),(R Z5061 u102 102),(R u32 (R u31 Z1554 31) 32),(R u32 (R u31 Z1554 31) 32)⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z6362 u30 30),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨(R u124 (R u112 Z3307 112) 124),(R Z7067 u64 64),(R u124 (R u112 Z3307 112) 124),(R u124 (R u112 Z3307 112) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3645,(R Z7238 u30 30),(R u68 Z164 68)⟩,⟨Z970,Z4582,Z970,Z970⟩,⟨(R u68 Z1857 68),(R Z5476 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2710 124),Z6718,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z352 4),Z3854,Z7427,(R u4 Z352 4)⟩,⟨Z1135,(R (R Z4804 u78 78) u91 91),Z1135,Z1135⟩,⟨Z2083,Z5756,Z2083,Z2083⟩,⟨Z2891,Z6833,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z561 4),Z4107,(R Z7595 u30 30),(R u4 Z561 4)⟩,⟨Z1319,(R Z4952 u91 91),Z1319,Z1319⟩,⟨Z2239,(R Z6130 u30 30),Z2239,Z2239⟩,⟨(R u124 Z3088 124),(R Z6958 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z732,(R Z4330 u91 91),(R (R Z7768 u30 30) u64 64),Z732⟩,⟨(R u31 Z1572 31),Z5147,(R u31 Z1572 31),(R u31 Z1572 31)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z6446 u64 64),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3375,(R Z7094 u64 64),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37271 ok37271)
