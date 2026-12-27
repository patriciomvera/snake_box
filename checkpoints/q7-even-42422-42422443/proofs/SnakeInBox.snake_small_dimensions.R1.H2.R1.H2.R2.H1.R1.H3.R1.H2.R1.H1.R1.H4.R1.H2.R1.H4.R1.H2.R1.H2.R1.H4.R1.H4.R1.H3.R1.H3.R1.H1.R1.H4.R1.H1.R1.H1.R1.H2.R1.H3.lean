import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s41662 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1121531563521933496) (lf 6936768489915630878746) (lf 90117)) (node (lf 7046766631) (lf 15033475168) (lf 7046766631) (lf 7046766631)) (node (lf 55531042086981) (lf 138553498501216) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332287299617) (lf 1022425977131155478) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1646737) (lf 3178773) (lf 6936768496512700645414) (lf 1646737)) (node (lf 131403519221927) (lf 136347495596039) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124497688531337228) (lf 8855274923874838855732) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 66528037642343) (lf 1022435875017654328) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812111379) (lf 3293511) (lf 127556637229126) (lf 1812111379)) (node (lf 134702591025301) (lf 1116988373152940060) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 1117004865827668044) (lf 1728595) (lf 1728595)) (node (lf 8389533805) (lf 6936696424625011425292) (lf 8389533805) (lf 8389533805))) (node (node (lf 120409073868947) (lf 3408249) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124557991190806554) (lf 136351119769646) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709622509769) (lf 9372063005305799114848) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007219) (lf 84672327663636) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1138823) (lf 1711436586065756220) (lf 14765211674) (lf 1138823)) (node (lf 15637881001) (lf 16912539772) (lf 15637881001) (lf 15637881001)) (node (lf 14430052551) (lf 139654889193596) (lf 14430052551) (lf 14430052551)) (node (lf 8302034753247350751392) (lf 15234973722) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13624270987) (lf 3490077) (lf 7305793455477668479024) (lf 13624270987)) (node (lf 1369121227842846736) (lf 1008926172224684122) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8707800064226900869260) (lf 9298167918430513791028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108608659657) (lf 1022435875957178438) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 46731190542357) (lf 3424599) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577405095) (lf 1116994970222805020) (lf 16577405095) (lf 16577405095)) (node (lf 12544308436063486623764) (lf 1035945568885194836) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7584211047) (lf 108861046964236) (lf 7584211047) (lf 7584211047))) (node (node (lf 33537050976269) (lf 3408255) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107381) (lf 12482936890) (lf 12685107381) (lf 12685107381)) (node (lf 12765696389844703002650) (lf 1022398488668962828) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8121131061) (lf 990888684977258516) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1155205) (lf 14093884496544902398014) (lf 103364830920736) (lf 1155205)) (node (lf 11879669925) (lf 1135002772535476270) (lf 11879669925) (lf 11879669925)) (node (lf 7047159881) (lf 8855355985369596788782) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076771388835266596) (lf 1022413883442593828) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9961448974183116652550) (lf 3162411) (lf 990910677626060856) (lf 9961448974183116652550)) (node (lf 1466419) (lf 1144039658738401380) (lf 1466419) (lf 1466419)) (node (lf 1071978771065159878) (lf 9298077849736501100602) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9150634525732254580904) (lf 124809469722718) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10268893331) (lf 3375457) (lf 10268893331) (lf 10268893331)) (node (lf 1405154423310975000) (lf 1117010363385823260) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 119311441748119) (lf 1144050653250650196) (lf 119311441748119) (lf 119311441748119)) (node (lf 1974385) (lf 7305658328797149446158) (lf 1974385) (lf 1974385))) (node (node (lf 3422855203) (lf 125353251864604) (lf 3422855203) (lf 3422855203)) (node (lf 1564847) (lf 131955086458956) (lf 1564847) (lf 1564847)) (node (lf 123709890977997) (lf 15234859020) (lf 123709890977997) (lf 123709890977997)) (node (lf 8121147495) (lf 118757188632596) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 335889) (lf 3211529) (lf 8560036937906308562980) (lf 335889)) (node (lf 846773498378748044) (lf 1116994971095728186) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 6107521091) (lf 8855446057362144362542) (lf 6107521091) (lf 6107521091)) (node (lf 108203214782563847118798886) (lf 1022439172344627238) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288604689) (lf 3391803) (lf 127555966140476) (lf 3288604689)) (node (lf 29140480991253) (lf 12482723868) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432137) (lf 9298140900131284402234) (lf 14027432137) (lf 14027432137)) (node (lf 1941731) (lf 6936642381429482881036) (lf 1941731) (lf 1941731))) (node (node (lf 10268893333) (lf 3342697) (lf 10268893333) (lf 10268893333)) (node (lf 16711622837) (lf 1117024657037197340) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 8855446081551400173658) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085498367919390896) (lf 14765113358) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1368103) (lf 12080021509) (lf 1368103) (lf 1368103)) (node (lf 104466222612656) (lf 126458199326806) (lf 104466222612656) (lf 104466222612656)) (node (lf 1576329145255452758) (lf 1022413882368851988) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 66528440295513) (lf 103364159832086) (lf 66528440295513) (lf 66528440295513))))) (node (node (node (node (lf 286727) (lf 1121530463204868280) (lf 7674692296060883664922) (lf 286727)) (node (lf 3825606697) (lf 15301927012) (lf 3825606697) (lf 3825606697)) (node (lf 125907840311491) (lf 136354743648356) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401054597152) (lf 1022439171270885398) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 7379454317793767374980) (lf 3293461) (lf 8560118003799113007142) (lf 7379454317793767374980)) (node (lf 105015105904783) (lf 139647037456468) (lf 105015105904783) (lf 105015105904783)) (node (lf 112713566560397) (lf 9371864822732938641460) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642341) (lf 972880880249536572) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10134659219) (lf 3490125) (lf 127557308317776) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 1008905279020367900) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704933395) (lf 9298167931624653324364) (lf 5704933395) (lf 5704933395)) (node (lf 8389501005) (lf 8191075021639542636556) (lf 8389501005) (lf 8389501005))) (node (node (lf 119859250946194) (lf 3506553) (lf 119859250946194) (lf 119859250946194)) (node (lf 103916399583387) (lf 112162266251316) (lf 103916399583387) (lf 103916399583387)) (node (lf 136903762043033) (lf 9371981942711529554020) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023603) (lf 7674566191972782178324) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1204363) (lf 139104664395965) (lf 91270202834976) (lf 1204363)) (node (lf 3959775267) (lf 17046757502) (lf 3959775267) (lf 3959775267)) (node (lf 15503909063) (lf 8486313017503677579310) (lf 15503909063) (lf 15503909063)) (node (lf 1013430876934635680) (lf 1022413883174158368) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1155085) (lf 3244321) (lf 108863462883376) (lf 1155085)) (node (lf 1450159) (lf 1026943869269082208) (lf 1450159) (lf 1450159)) (node (lf 14966989003) (lf 9150611980239078457396) (lf 14966989003) (lf 14966989003)) (node (lf 136904835915977) (lf 15235334214) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83418980732527781374738436) (lf 3277145) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819161239) (lf 1035940071326973980) (lf 12819161239) (lf 12819161239)) (node (lf 52232775721043) (lf 1008926169741606996) (lf 52232775721043) (lf 52232775721043)) (node (lf 7449927727) (lf 122055186694156) (lf 7449927727) (lf 7449927727))) (node (node (lf 1318945) (lf 3539327) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 125356808634426) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610379350227) (lf 1022407284762116108) (lf 122610379350227) (lf 122610379350227)) (node (lf 7852564565) (lf 101165002326036) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 122887) (lf 140203773386943) (lf 7969876233336327274528) (lf 122887)) (node (lf 11476967565) (lf 98961684070407) (lf 11476967565) (lf 11476967565)) (node (lf 15638012103) (lf 1008901980485746734) (lf 15638012103) (lf 15638012103)) (node (lf 134705812644005) (lf 1022431475628900388) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9731956875) (lf 3260721) (lf 127555697705016) (lf 9731956875)) (node (lf 1482931) (lf 1135033558861054054) (lf 1482931) (lf 1482931)) (node (lf 1071978771065127054) (lf 1026922976333430842) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 893027) (lf 1044959923018727518) (lf 893027) (lf 893027))) (node (node (lf 963853893275631750) (lf 3514795) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511308765289616048152) (lf 1080987063388209180) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804250415303) (lf 8855446079352376918102) (lf 135804250415303) (lf 135804250415303)) (node (lf 13577312605488510992432) (lf 7674638246268285353998) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013838499) (lf 136348368306204) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866543) (lf 14362001492) (lf 140200551866543) (lf 140200551866543)) (node (lf 1135030266232520908) (lf 1022425976594284558) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 7986798679) (lf 127553281785876) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 79791760605869320014184452) (lf 3326217) (lf 8560118002699601379364) (lf 79791760605869320014184452)) (node (lf 1062952877562298508) (lf 981896877879017548) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 13758980235) (lf 9150611976940543574062) (lf 13758980235) (lf 13758980235)) (node (lf 135805324288199) (lf 1022418282294476848) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10805715087) (lf 3522875) (lf 122058542137406) (lf 10805715087)) (node (lf 33538661720085) (lf 14630469660) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101206729) (lf 9371954898024021098554) (lf 15101206729) (lf 15101206729)) (node (lf 1958115) (lf 8191020978444014092300) (lf 1958115) (lf 1958115))) (node (node (lf 10805780629) (lf 3375473) (lf 10805780629) (lf 10805780629)) (node (lf 16711622809) (lf 1144050653250650140) (lf 16711622809) (lf 16711622809)) (node (lf 53332287348821) (lf 9371972930014716657754) (lf 53332287348821) (lf 53332287348821)) (node (lf 958547) (lf 6789077440436839301140) (lf 958547) (lf 958547))) (node (node (lf 11342766243) (lf 12483338298) (lf 11342766243) (lf 11342766243)) (node (lf 103366442483872) (lf 139652339056726) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101321431) (lf 1022431474555158548) (lf 15101321431) (lf 15101321431)) (node (lf 13872496543863466164312) (lf 118757322850326) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 548875) (lf 1007675) (lf 103364428267546) (lf 548875)) (node (lf 11879653543) (lf 15436144742) (lf 11879653543) (lf 11879653543)) (node (lf 1026930679425286276) (lf 136354877866086) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025179345) (lf 1022405086678351898) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 2885787659) (lf 3227927) (lf 104464745218086) (lf 2885787659)) (node (lf 8781505959783715651750) (lf 1035945570965700694) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960662733) (lf 1116991671688134708) (lf 130306960662733) (lf 130306960662733)) (node (lf 66527500738601) (lf 16845865020) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403111059) (lf 3260753) (lf 127557845188696) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 1116991671687872540) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 9150611993433217990732) (lf 14430134419) (lf 14430134419)) (node (lf 1974509) (lf 7674638245168773726220) (lf 1974509) (lf 1974509))) (node (node (lf 18143888236557) (lf 3391869) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224227824150619963546) (lf 123157382692916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1008925627905540248) (lf 9372063007504822370404) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1859795) (lf 8560009907512451268628) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597587) (lf 1139548161054572732) (lf 7674638256163890004000) (lf 1597587)) (node (lf 1400995) (lf 95666437783598) (lf 1400995) (lf 1400995)) (node (lf 5436416071) (lf 8043618181331607306286) (lf 5436416071) (lf 5436416071)) (node (lf 1892579) (lf 1022425977802244128) (lf 1892579) (lf 1892579))) (node (node (lf 81000833945388945089052676) (lf 3195173) (lf 14765391920) (lf 81000833945388945089052676)) (node (lf 16174686383) (lf 1035953267681312868) (lf 16174686383) (lf 16174686383)) (node (lf 14027382927) (lf 9298194940028278063156) (lf 14027382927) (lf 14027382927)) (node (lf 132506789388457) (lf 1022439175163199568) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 83572884127876) (lf 3440987) (lf 83572884127876) (lf 83572884127876)) (node (lf 1107989974287270054) (lf 1144026463994478620) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 52232775720983) (lf 1080989262411497556) (lf 52232775720983) (lf 52232775720983)) (node (lf 1974511) (lf 81373390077966) (lf 1974511) (lf 1974511))) (node (node (lf 10625756950164750401552) (lf 229383) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 2072765) (lf 138550948364346) (lf 2072765) (lf 2072765)) (node (lf 121510733373595) (lf 1022421578413490188) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712114405) (lf 103364025614356) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1171591) (lf 9408965512754617893054) (lf 108862389141536) (lf 1171591)) (node (lf 15906250917) (lf 1116991672560844852) (lf 15906250917) (lf 15906250917)) (node (lf 14564335817) (lf 8265105211006091182126) (lf 14564335817) (lf 14564335817)) (node (lf 9003074085041039229124) (lf 1044959919126413348) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1187857) (lf 3522869) (lf 107764756545596) (lf 1187857)) (node (lf 1532083) (lf 1144040758250029158) (lf 1532083) (lf 1532083)) (node (lf 62128917192781) (lf 8265105217603160948794) (lf 62128917192781) (lf 62128917192781)) (node (lf 909387) (lf 16846225512) (lf 909387) (lf 909387))) (node (node (lf 3825410071) (lf 3457381) (lf 3825410071) (lf 3825410071)) (node (lf 16711622837) (lf 1080989262411497500) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631447) (lf 9150611998930776129622) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507192074449) (lf 990895281644470286) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 55528894275619) (lf 138547525812252) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819308721) (lf 15435874388) (lf 12819308721) (lf 12819308721)) (node (lf 138553297944780) (lf 1044959917650018318) (lf 138553297944780) (lf 138553297944780)) (node (lf 2040055) (lf 6789122477532624715798) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1384583) (lf 3260685) (lf 104464611000356) (lf 1384583)) (node (lf 26941189316623) (lf 1080976069681348684) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698504387) (lf 9150620984139798331438) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266394310) (lf 1022435874480783408) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879456909) (lf 3547567) (lf 108864805060676) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 16107044892) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16174948497) (lf 9371972912422530613306) (lf 16174948497) (lf 16174948497)) (node (lf 1859787) (lf 6493947545257412608012) (lf 1859787) (lf 1859787))) (node (node (lf 14563942553) (lf 3482023) (lf 14563942553) (lf 14563942553)) (node (lf 33539064487963) (lf 112161863598126) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332287332425) (lf 8486529217773582450784) (lf 53332287332425) (lf 53332287332425)) (node (lf 974899) (lf 6493947549655459119124) (lf 974899) (lf 974899))) (node (node (lf 127005338427555) (lf 1089620) (lf 127005338427555) (lf 127005338427555)) (node (lf 13624713411) (lf 131956025983066) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612375) (lf 9932922900) (lf 140202699612375) (lf 140202699612375)) (node (lf 13872496542763149099064) (lf 6789122479731647971354) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 1138821) (lf 2056379) (lf 990910675612794906) (lf 1138821)) (node (lf 12416524453) (lf 16644104312) (lf 12416524453) (lf 12416524453)) (node (lf 12027664485213765386246) (lf 138554572243056) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123709890961569) (lf 1022431474957811738) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11476770955) (lf 3162395) (lf 101166881374256) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 1117010363385823237) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 9150548929844295155764) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751488355205487591464) (lf 1022431477776384068) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14161240211) (lf 3424597) (lf 14161240211) (lf 14161240211)) (node (lf 12819308711) (lf 102260219002908) (lf 12819308711) (lf 12819308711)) (node (lf 46734814781461) (lf 9371981929517390020684) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980484301) (lf 990895281510252556) (lf 16980484301) (lf 16980484301))) (node (node (lf 33537051025421) (lf 3506557) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504349) (lf 136351522422836) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117015867454455960) (lf 9298276032309361573990) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2007157) (lf 8560027921910960783380) (lf 2007157) (lf 2007157)))) (node (node (node (lf 106501) (lf 69826975096895) (lf 101165807632416) (lf 106501)) (node (lf 12550791339) (lf 1080959577006932014) (lf 12550791339) (lf 12550791339)) (node (lf 5973286981) (lf 9297996778346138517550) (lf 5973286981) (lf 5973286981)) (node (lf 59930430971941) (lf 1044959918857977888) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 13758472331) (lf 3326245) (lf 104465953177656) (lf 13758472331)) (node (lf 1974449) (lf 1117018060839911524) (lf 1974449) (lf 1974449)) (node (lf 14966939847) (lf 9372080995515052818484) (lf 14966939847) (lf 14966939847)) (node (lf 136905372803241) (lf 1022439175700070488) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1237015) (lf 3162463) (lf 1237015) (lf 1237015)) (node (lf 1107989973884518550) (lf 136347495596060) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103367511432038939215151126) (lf 1135033558256894036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16040911023) (lf 7674566188674247294990) (lf 16040911023) (lf 16040911023))) (node (node (lf 15100813457) (lf 98965106622492) (lf 15100813457) (lf 15100813457)) (node (lf 174826577149998) (lf 119860458373196) (lf 174826577149998) (lf 174826577149998)) (node (lf 9224371956933029675162) (lf 1022435872064864268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443547829) (lf 990899680093700116) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 139271) (lf 3416479) (lf 999920074293493792) (lf 139271)) (node (lf 12684927117) (lf 918836587491065914) (lf 12684927117) (lf 12684927117)) (node (lf 1663051) (lf 9371909855430677545006) (lf 1663051) (lf 1663051)) (node (lf 9003074083391570215076) (lf 1022424878693253158) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5435957263) (lf 3277113) (lf 118759872987196) (lf 5435957263)) (node (lf 12550824083) (lf 1144050653720461432) (lf 12550824083) (lf 12550824083)) (node (lf 12396644407632368042000) (lf 9298122885732774887482) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1007659) (lf 5682263784414951669772) (lf 1007659) (lf 1007659))) (node (node (lf 5972893717) (lf 3408231) (lf 5972893717) (lf 5972893717)) (node (lf 16711622825) (lf 1080990361923141660) (lf 16711622825) (lf 16711622825)) (node (lf 135804116066455) (lf 9298239994716249522262) (lf 135804116066455) (lf 135804116066455)) (node (lf 132506789224625) (lf 107761669537806) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12148088997) (lf 11677319173) (lf 12148088997) (lf 12148088997)) (node (lf 12685090977) (lf 17046683732) (lf 12685090977) (lf 12685090977)) (node (lf 69825498701915) (lf 1022401787740766228) (lf 69825498701915) (lf 69825498701915)) (node (lf 16577781975) (lf 96767089967126) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1384581) (lf 3244303) (lf 14765293604) (lf 1384581)) (node (lf 91277957943849737030778894) (lf 1144026464464650316) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535388872717) (lf 9298276001523035996206) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870067985174806694) (lf 16845766704) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027202705) (lf 3162439) (lf 127556503011396) (lf 14027202705)) (node (lf 103916265447589) (lf 918829986595848220) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579089) (lf 963882476215369804) (lf 132505178579089) (lf 132505178579089)) (node (lf 1663147) (lf 990876589812301836) (lf 1663147) (lf 1663147))) (node (node (lf 32437539397643) (lf 3473779) (lf 32437539397643) (lf 32437539397643)) (node (lf 94905178124558541550665770) (lf 123156980039726) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426865689) (lf 9298194964217533874272) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023669) (lf 7969687075554907602964) (lf 2023669) (lf 2023669))) (node (node (lf 1384489) (lf 14362001415) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 125359358771296) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1022407285433204758) (lf 1843297) (lf 1843297)) (node (lf 136905641238713) (lf 990879889286758426) (lf 136905641238713) (lf 136905641238713)))))) (node (node (node (node (node (lf 548869) (lf 1121531563521802424) (lf 96767358402586) (lf 548869)) (node (lf 3288670245) (lf 15033171975) (lf 3288670245) (lf 3288670245)) (node (lf 97926090784102505085681668) (lf 139653010145376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457315920) (lf 1022431474689376278) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1384601) (lf 3195157) (lf 990888686185218086) (lf 1384601)) (node (lf 105015240155279) (lf 138547391594580) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082885) (lf 9371783757939645825076) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454243913) (lf 1044959920468590648) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3422724115) (lf 3342663) (lf 118761215164496) (lf 3422724115)) (node (lf 103915996881045) (lf 1135002771930857500) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 1144026463994544204) (lf 5839167571) (lf 5839167571)) (node (lf 7584194637) (lf 7674566187574735667212) (lf 7584194637) (lf 7584194637))) (node (node (lf 120409073868939) (lf 3424633) (lf 120409073868939) (lf 120409073868939)) (node (lf 105016045559987) (lf 138550143057966) (lf 105016045559987) (lf 105016045559987)) (node (lf 136904298930391) (lf 9372081019704308629600) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056439) (lf 6493974571253223391252) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1204359) (lf 1711436586065690684) (lf 122056126218266) (lf 1204359)) (node (lf 8560118009301034123428) (lf 17046683653) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14430036163) (lf 6862999539014284247086) (lf 14430036163) (lf 14430036163)) (node (lf 1013431976714764448) (lf 16845586458) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 11476885643) (lf 3522845) (lf 8560172052492199690288) (lf 11476885643)) (node (lf 11216124826914795094032) (lf 1035947769988956250) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8707854109071898132620) (lf 9371954894725486215220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803303) (lf 124809335324742) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 46732801155093) (lf 3178841) (lf 46732801155093) (lf 46732801155093)) (node (lf 16577405079) (lf 1144016568389681180) (lf 16577405079) (lf 16577405079)) (node (lf 12544308434414017740820) (lf 1080981565829988436) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523751535) (lf 114358605185036) (lf 8523751535) (lf 8523751535))) (node (node (lf 10478020867438799962132) (lf 3441023) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1548475) (lf 117660227125306) (lf 1548475) (lf 1548475)) (node (lf 12765696389844702937114) (lf 1022399588180606988) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8389566565) (lf 96766955749396) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1220741) (lf 14093884496544365527102) (lf 104464342564896) (lf 1220741)) (node (lf 12685025451) (lf 1144009971790233646) (lf 12685025451) (lf 12685025451)) (node (lf 13490512069) (lf 9150503890549486485550) (lf 13490512069) (lf 13490512069)) (node (lf 134706081112293) (lf 1022418281489170468) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1215980696489771014) (lf 3457327) (lf 118759604551736) (lf 1215980696489771014)) (node (lf 3959857203) (lf 1080990363332509798) (lf 3959857203) (lf 3959857203)) (node (lf 999913480043151502) (lf 9371864826031473524794) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9150666052579047833768) (lf 127558584336488) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 118207768879251) (lf 3408225) (lf 118207768879251) (lf 118207768879251)) (node (lf 1405189058262892568) (lf 1026940568519524380) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 122610110881991) (lf 1144052852273938516) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856913489) (lf 990883187016384526) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422871587) (lf 125353386082332) (lf 3422871587) (lf 3422871587)) (node (lf 2089151) (lf 136353133035596) (lf 2089151) (lf 2089151)) (node (lf 139103322218715) (lf 1022405085873045518) (lf 139103322218715) (lf 139103322218715)) (node (lf 8121147479) (lf 999920073488187412) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 598033) (lf 3227913) (lf 6789194542823244169252) (lf 598033)) (node (lf 1062952877965000868) (lf 1135009369605242938) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1679563) (lf 9298167915131978907694) (lf 1679563) (lf 1679563)) (node (lf 108203214782563297027211302) (lf 1044959919260631078) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5436088337) (lf 3440955) (lf 114361960628286) (lf 5436088337)) (node (lf 33538930286629) (lf 13690830876) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101206733) (lf 8412724206189379584058) (lf 15101206733) (lf 15101206733)) (node (lf 2056429) (lf 7231790286609372577804) (lf 2056429) (lf 2056429))) (node (node (lf 10805780631) (lf 3359083) (lf 10805780631) (lf 10805780631)) (node (lf 136901614280873) (lf 1135039055815114780) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076798002144061472918) (lf 9371954915616207143002) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1085498367650955440) (lf 122055320911886) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10846892702916925472774) (lf 12080685108) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 104466222612640) (lf 131955757547606) (lf 104466222612640) (lf 104466222612640)) (node (lf 123710025195735) (lf 1022418280415428628) (lf 123710025195735) (lf 123710025195735)) (node (lf 66528440295481) (lf 8560172038198548529174) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 548871) (lf 1024123) (lf 990895282449776666) (lf 548871)) (node (lf 7046832169) (lf 15435874309) (lf 7046832169) (lf 7046832169)) (node (lf 125907840344261) (lf 138553766936676) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025212121) (lf 1044959918186889238) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1138699) (lf 3326229) (lf 101166210285606) (lf 1138699)) (node (lf 105015105872015) (lf 981902375437156438) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793849485) (lf 963869282075836468) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129454227529) (lf 124809335242812) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403094675) (lf 3178833) (lf 1044956074325377112) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 1026919677798285340) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107619411) (lf 9371954907919625748556) (lf 6107619411) (lf 6107619411)) (node (lf 16175177957) (lf 87970325725196) (lf 16175177957) (lf 16175177957))) (node (node (lf 119859250946186) (lf 3187075) (lf 119859250946186) (lf 119859250946186)) (node (lf 105015911211163) (lf 12080283700) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930377) (lf 9298240002412830916708) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056419) (lf 7969714097152671875092) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1335435) (lf 139104127525053) (lf 6936768493214165762080) (lf 1335435)) (node (lf 3959775243) (lf 810743599364210734) (lf 3959775243) (lf 3959775243)) (node (lf 8486466154191170060422) (lf 9297969756748374245422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 827491) (lf 1022418281220735008) (lf 827491) (lf 827491))) (node (node (lf 42333143932939) (lf 3277089) (lf 990906279042613296) (lf 42333143932939)) (node (lf 16174686383) (lf 1026943869403299936) (lf 16174686383) (lf 16174686383)) (node (lf 14027415695) (lf 9371972909123995729972) (lf 14027415695) (lf 14027415695)) (node (lf 136904835915945) (lf 16845946950) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 83418980840614172431630340) (lf 3342681) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16577454231) (lf 1080976068271767580) (lf 16577454231) (lf 16577454231)) (node (lf 48934106587207) (lf 1080983764853276756) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523735087) (lf 127552744914956) (lf 8523735087) (lf 8523735087))) (node (node (lf 53328528777241) (lf 1089543) (lf 53328528777241) (lf 53328528777241)) (node (lf 16980091067) (lf 126456320278586) (lf 16980091067) (lf 16980091067)) (node (lf 122610379350219) (lf 1022408384273760268) (lf 122610379350219) (lf 122610379350219)) (node (lf 7852564533) (lf 7674692292762348781588) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 188423) (lf 1148555360443678942) (lf 8560172043696106668064) (lf 188423)) (node (lf 12684976269) (lf 1026919680013271092) (lf 12684976269) (lf 12684976269)) (node (lf 14027399365) (lf 1026916379263664174) (lf 14027399365) (lf 14027399365)) (node (lf 128108474179749) (lf 1022435873675477028) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11745239183) (lf 3309873) (lf 990896384243122236) (lf 11745239183)) (node (lf 12550840499) (lf 1144040757645852677) (lf 12550840499) (lf 12550840499)) (node (lf 1071978770662473870) (lf 1080966172667183162) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 893003) (lf 15235530846) (lf 893003) (lf 893003))) (node (node (lf 1253401) (lf 3375461) (lf 1253401) (lf 1253401)) (node (lf 1515701) (lf 1135030259721961500) (lf 1515701) (lf 1515701)) (node (lf 119311441649815) (lf 9371954913417183887446) (lf 119311441649815) (lf 119311441649815)) (node (lf 13577312605488510795824) (lf 990888684574605326) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11476983971) (lf 136347495137287) (lf 11476983971) (lf 11476983971)) (node (lf 12819341497) (lf 14630469716) (lf 12819341497) (lf 12819341497)) (node (lf 123160135155916) (lf 1022431474152505358) (lf 123160135155916) (lf 123160135155916)) (node (lf 17114800375) (lf 7305604289999667413014) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1106053) (lf 3178765) (lf 101166076067876) (lf 1106053)) (node (lf 1062952877964951692) (lf 1008918475643289676) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1663171) (lf 9298185929530488422446) (lf 1663171) (lf 1663171)) (node (lf 128108608413863) (lf 1022424879364341808) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879456911) (lf 3277119) (lf 127556100358206) (lf 11879456911)) (node (lf 64325524299797) (lf 15033171996) (lf 64325524299797) (lf 64325524299797)) (node (lf 16174948553) (lf 8486529196882861523002) (lf 16174948553) (lf 16174948553)) (node (lf 2056431) (lf 81373255860236) (lf 2056431) (lf 2056431))) (node (node (lf 12416393365) (lf 3408241) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 1144052852273938460) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 9371981937213971415130) (lf 66526426882133) (lf 66526426882133)) (node (lf 958515) (lf 7305586274501646270484) (lf 958515) (lf 958515))) (node (node (lf 11745435815) (lf 12483354682) (lf 11745435815) (lf 11745435815)) (node (lf 1597507) (lf 123159932829786) (lf 1597507) (lf 1597507)) (node (lf 140202833862871) (lf 1022435872601735188) (lf 140202833862871) (lf 140202833862871)) (node (lf 13872496543863466164280) (lf 14765178902) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 286739) (lf 2072827) (lf 104463939911706) (lf 286739)) (node (lf 12416524455) (lf 16107217008) (lf 12416524455) (lf 12416524455)) (node (lf 1026932878448541828) (lf 138553901154406) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025179297) (lf 1022407285701640218) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1812062219) (lf 3277079) (lf 14765309990) (lf 1812062219)) (node (lf 8781442908838841073806) (lf 1035945571099918422) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301325) (lf 1135006070466052148) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528037642313) (lf 1022431477373730878) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013723795) (lf 3342673) (lf 14899970142) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 1135006070465789980) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698569923) (lf 9371972922318135263308) (lf 14698569923) (lf 14698569923)) (node (lf 16980484325) (lf 96766418878476) (lf 16980484325) (lf 16980484325))) (node (node (lf 33537319477275) (lf 3416479) (lf 33537319477275) (lf 33537319477275)) (node (lf 9224218816401005428890) (lf 125356405981236) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1117015867454570648) (lf 9150666050922397696102) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1859763) (lf 87970862596116) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597603) (lf 1139548160517701820) (lf 96767761055776) (lf 1597603)) (node (lf 1532075) (lf 963865986829303854) (lf 1532075) (lf 1532075)) (node (lf 5973286983) (lf 8412553062806469427246) (lf 5973286983) (lf 5973286983)) (node (lf 1859779) (lf 1022431475360464928) (lf 1859779) (lf 1859779))) (node (node (lf 9887797105876965343236) (lf 3227941) (lf 122057602613296) (lf 9887797105876965343236)) (node (lf 1450153) (lf 1080989263820882020) (lf 1450153) (lf 1450153)) (node (lf 16040845521) (lf 9150666023434607001652) (lf 16040845521) (lf 16040845521)) (node (lf 136904835899593) (lf 1044959922079203408) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 810731505810817156) (lf 3473755) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989974287270038) (lf 117653516222492) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 48934106488855) (lf 1117018059967332436) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194287) (lf 82472901722126) (lf 16175194287) (lf 16175194287))) (node (node (lf 1297089471455625232) (lf 1105948) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16980091061) (lf 139650460008506) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066907) (lf 1022424876948422668) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712114357) (lf 7231979442191768993812) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1237127) (lf 3162371) (lf 7969930276531855818784) (lf 1237127)) (node (lf 12685025421) (lf 1116991671687872519) (lf 12685025421) (lf 12685025421)) (node (lf 15638077641) (lf 8855401021365870575662) (lf 15638077641) (lf 15638077641)) (node (lf 9003074085041039229092) (lf 15235055652) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1140973581) (lf 3178809) (lf 108864268189756) (lf 1140973581)) (node (lf 1466531) (lf 1135039056419192944) (lf 1466531) (lf 1466531)) (node (lf 62127843418129) (lf 8412679170193105797178) (lf 62127843418129) (lf 62127843418129)) (node (lf 909355) (lf 5903597691702104670220) (lf 909355) (lf 909355))) (node (node (lf 5972893719) (lf 3506533) (lf 5972893719) (lf 5972893719)) (node (lf 1515689) (lf 1117018059967332380) (lf 1515689) (lf 1515689)) (node (lf 118211661586583) (lf 9150621006130030886998) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507191877809) (lf 103363622961166) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 55528894308389) (lf 139646903238684) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819308705) (lf 16107044948) (lf 12819308705) (lf 12819308705)) (node (lf 138553499295948) (lf 15234875406) (lf 138553499295948) (lf 138553499295948)) (node (lf 17114783975) (lf 7305631311597431685142) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1646727) (lf 3326221) (lf 990899681167441956) (lf 1646727)) (node (lf 34637904994319) (lf 1117004866700378188) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698504331) (lf 9371981913024715604014) (lf 14698504331) (lf 14698504331)) (node (lf 9076870068535266394278) (lf 124809335144496) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14026940557) (lf 3195205) (lf 114362363281476) (lf 14026940557)) (node (lf 93091568025198314593222676) (lf 16643981340) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085556937) (lf 9298239979323086733370) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859755) (lf 6789095450437302304780) (lf 1859755) (lf 1859755))) (node (node (lf 14564139161) (lf 3359091) (lf 14564139161) (lf 14564139161)) (node (lf 34638576115755) (lf 11677630510) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769429) (lf 8855464099248444571744) (lf 66526963769429) (lf 66526963769429)) (node (lf 811091) (lf 6789095454835348815892) (lf 811091) (lf 811091))) (node (node (lf 15503515811) (lf 1106004) (lf 15503515811) (lf 15503515811)) (node (lf 14161584323) (lf 136354072559706) (lf 14161584323) (lf 14161584323)) (node (lf 17114587355) (lf 15234924564) (lf 17114587355) (lf 17114587355)) (node (lf 136905775456473) (lf 6936696432321592819738) (lf 136905775456473) (lf 136905775456473))))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 8191327230915257237530) (lf 1204357)) (node (lf 15637749925) (lf 16912449541) (lf 15637749925) (lf 15637749925)) (node (lf 12027736542807803314182) (lf 139654083887216) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123709890896033) (lf 1022435873004388378) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 13624254603) (lf 3244315) (lf 103365904662576) (lf 13624254603)) (node (lf 1450033) (lf 1117010364258517078) (lf 1450033) (lf 1450033)) (node (lf 130306960629901) (lf 9371909858729212428340) (lf 130306960629901) (lf 130306960629901)) (node (lf 108807751488355205353373736) (lf 1044959921273897028) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7748434236364146507923) (lf 3473749) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308695) (lf 1008908577555300380) (lf 12819308695) (lf 12819308695)) (node (lf 48933972254741) (lf 9150666036628746534988) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072813) (lf 103363488743436) (lf 2072813) (lf 2072813))) (node (node (lf 18143888187405) (lf 3539325) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860085) (lf 138550545711156) (lf 68723570860085) (lf 68723570860085)) (node (lf 1794139) (lf 9372063008604333998182) (lf 1794139) (lf 1794139)) (node (lf 8389599349) (lf 90169885884436) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 172037) (lf 69826438225983) (lf 7674692299359418548256) (lf 172037)) (node (lf 11745452171) (lf 1080959575597105159) (lf 11745452171) (lf 11745452171)) (node (lf 7047028805) (lf 918829987132964910) (lf 7047028805) (lf 7047028805)) (node (lf 57731139018789) (lf 15235022880) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13758505101) (lf 3162407) (lf 107764488110136) (lf 13758505101)) (node (lf 16174686353) (lf 1117018059967332359) (lf 16174686353) (lf 16174686353)) (node (lf 16040845511) (lf 7896125300132025040954) (lf 16040845511) (lf 16040845511)) (node (lf 9150666052579048063176) (lf 1044959922616074328) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1252013892092182534) (lf 3277151) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1515577) (lf 138546787287068) (lf 1515577) (lf 1515577)) (node (lf 103367511405016791359471638) (lf 1144040757645852756) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089199) (lf 87970459942926) (lf 2089199) (lf 2089199))) (node (node (lf 123156108083344) (lf 112159246352412) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564859) (lf 123158993305676) (lf 1564859) (lf 1564859)) (node (lf 9224371956933029609626) (lf 124809334849548) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1135043461982748852) (lf 107762072190996) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 204807) (lf 3514795) (lf 14765260832) (lf 204807)) (node (lf 15906349221) (lf 1026922978548154426) (lf 15906349221) (lf 15906349221)) (node (lf 5167996995) (lf 8412697177994545545262) (lf 5167996995) (lf 5167996995)) (node (lf 1892455) (lf 1022425978204897318) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 3309881) (lf 999920076172542012) (lf 2214731789)) (node (lf 1482805) (lf 1144052852743716988) (lf 1482805) (lf 1482805)) (node (lf 12396716465226405969936) (lf 9371909862027747311674) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 614443) (lf 5903624713299868942348) (lf 614443) (lf 614443))) (node (node (lf 3825475609) (lf 3424615) (lf 3825475609) (lf 3825475609)) (node (lf 16711622809) (lf 1117019159478976540) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571270) (lf 9372026971011221946454) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085498367919587536) (lf 108861181181966) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15369314469) (lf 11678031918) (lf 15369314469) (lf 15369314469)) (node (lf 12685025441) (lf 119861129461846) (lf 12685025441) (lf 12685025441)) (node (lf 69825498701911) (lf 1022405086275698708) (lf 69825498701911) (lf 69825498701911)) (node (lf 2023655) (lf 990893083158052886) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1646725) (lf 3260687) (lf 122056797306916) (lf 1646725)) (node (lf 97318524510351) (lf 1144026464598868044) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124497688531386436) (lf 837768492375031860) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1908841) (lf 1022420481854636088) (lf 1908841) (lf 1908841))) (node (node (lf 7674638256168252850316) (lf 3211591) (lf 114362497499206) (lf 7674638256168252850316)) (node (lf 103916265447573) (lf 95663149137948) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353737) (lf 1008918473160163404) (lf 132506252353737) (lf 132506252353737)) (node (lf 9224444023323630321834) (lf 8191048000041778364428) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 50031738724379) (lf 3506547) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665754) (lf 125356003328046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103971162662587912732344344) (lf 9371981940512506298464) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056437) (lf 990876590349172756) (lf 2056437) (lf 2056437))) (node (node (lf 2751782949) (lf 14362402902) (lf 2751782949) (lf 2751782949)) (node (lf 55530505150531) (lf 126458870415456) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332690018385) (lf 1022408384944848918) (lf 53332690018385) (lf 53332690018385)) (node (lf 136905641107641) (lf 8191075029336124031002) (lf 136905641107641) (lf 136905641107641)))))) (node (node (node (node (node (lf 90119) (lf 9187586568371679461560) (lf 6936804518712649908250) (lf 90119)) (node (lf 3825541157) (lf 15033491552) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 126459138850916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315872) (lf 1022435872735952918) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1646745) (lf 3227925) (lf 8560081975002093977638) (lf 1646745)) (node (lf 131403519221903) (lf 138547525812308) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510062301387) (lf 918833285667848244) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129454243881) (lf 15235219512) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1812127763) (lf 3375437) (lf 14765654096) (lf 1812127763)) (node (lf 134702859460757) (lf 1144009971319816220) (lf 134702859460757) (lf 134702859460757)) (node (lf 6107603027) (lf 8486466156383682871372) (lf 6107603027) (lf 6107603027)) (node (lf 8389501029) (lf 7969714092754625363980) (lf 8389501029) (lf 8389501029))) (node (node (lf 102264984453258) (lf 3449251) (lf 102264984453258) (lf 102264984453258)) (node (lf 105016045559963) (lf 139649654702126) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709622509721) (lf 9150621013826612281444) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023651) (lf 6789122476433113088020) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1335431) (lf 14020088513050675347516) (lf 127553684439066) (lf 1335431)) (node (lf 1400875) (lf 17046741118) (lf 1400875) (lf 1400875)) (node (lf 15503777987) (lf 810743596075876398) (lf 15503777987) (lf 15503777987)) (node (lf 1013431976714698912) (lf 1022407286104293408) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 13624369291) (lf 3178785) (lf 107763951239216) (lf 13624369291)) (node (lf 1369155862660448272) (lf 1080983766262743130) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8707854107422429315212) (lf 8486529193584326639668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404873) (lf 1022439174492110918) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 46732801187861) (lf 3211609) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819259543) (lf 1008918473160097820) (lf 12819259543) (lf 12819259543)) (node (lf 12544308436063486509076) (lf 1117010363385823316) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7584210991) (lf 118756651761676) (lf 7584210991) (lf 7584210991))) (node (node (lf 10478020865789331144716) (lf 3473791) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980091067) (lf 119859250413626) (lf 16980091067) (lf 16980091067)) (node (lf 12765696388194831515674) (lf 1022401787203895308) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8389566549) (lf 6936804515414115024916) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1351813) (lf 115457101795695841518534718) (lf 7305793446681575456800) (lf 1351813)) (node (lf 11879669901) (lf 837768495663366196) (lf 11879669901) (lf 11879669901)) (node (lf 14027399367) (lf 9298077843139431333934) (lf 14027399367) (lf 14027399367)) (node (lf 130307766132901) (lf 1022420480512458788) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9961448974183116652550) (lf 3178801) (lf 14765457464) (lf 9961448974183116652550)) (node (lf 3959840803) (lf 1080990363466727526) (lf 3959840803) (lf 3959840803)) (node (lf 1071971074081079438) (lf 963872580610719802) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9150666052578913616040) (lf 1859804) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14429659287) (lf 3440993) (lf 14429659287) (lf 14429659287)) (node (lf 11511308765289616048152) (lf 1080983764853276700) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804653084887) (lf 8412697199984778100822) (lf 135804653084887) (lf 135804653084887)) (node (lf 62129454063665) (lf 91268994875406) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11208532131) (lf 126452897726492) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 138552156323916) (lf 17114325167) (lf 17114325167)) (node (lf 139103053766861) (lf 1022407284896333838) (lf 139103053766861) (lf 139103053766861)) (node (lf 8523800679) (lf 14765162516) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 335897) (lf 3260681) (lf 8560081973902582349860) (lf 335897)) (node (lf 1062946280492531852) (lf 1144016568860000314) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 13758980291) (lf 9371954891426951331886) (lf 13758980291) (lf 13758980291)) (node (lf 131407277777095) (lf 15235072038) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5436219409) (lf 3473723) (lf 118760007204926) (lf 5436219409)) (node (lf 33538930286613) (lf 688156) (lf 33538930286613) (lf 33538930286613)) (node (lf 16174948557) (lf 8855446063959214129210) (lf 16174948557) (lf 16174948557)) (node (lf 1941707) (lf 7969660049559096819724) (lf 1941707) (lf 1941707))) (node (node (lf 12416393367) (lf 3457387) (lf 12416393367) (lf 12416393367)) (node (lf 136901614280857) (lf 1144046255204073500) (lf 136901614280857) (lf 136901614280857)) (node (lf 9076798001593970114710) (lf 8486529214475047567450) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085497268139327664) (lf 127552879132686) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10847144904496058220550) (lf 12080021511) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 104466222547104) (lf 136353804124246) (lf 104466222547104) (lf 104466222547104)) (node (lf 15101321435) (lf 1022420479438716948) (lf 15101321435) (lf 15101321435)) (node (lf 66528440164409) (lf 108861718052886) (lf 66528440164409) (lf 66528440164409))))) (node (node (node (node (lf 155659) (lf 1040507) (lf 8191201130125690634266) (lf 155659)) (node (lf 7046897705) (lf 15436128358) (lf 7046897705) (lf 7046897705)) (node (lf 918844288368394372) (lf 139653278580836) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025212113) (lf 15234940950) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1006739467) (lf 3162391) (lf 103365233573926) (lf 1006739467)) (node (lf 131403384938639) (lf 1008923973335646294) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301381) (lf 981883680853753908) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454227497) (lf 1044959920737026108) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12013707411) (lf 3211601) (lf 14765719640) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 1035926877187244060) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698602707) (lf 8486529206778466173004) (lf 14698602707) (lf 14698602707)) (node (lf 16980517101) (lf 7231916387398939181068) (lf 16980517101) (lf 16980517101))) (node (node (lf 981886983751221386) (lf 3219847) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029098) (lf 117659824472116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136904298930329) (lf 9372026978707803340900) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056403) (lf 990879888884105236) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597579) (lf 1139548161054703836) (lf 7231916398394055458848) (lf 1597579)) (node (lf 10994520702000933650442) (lf 837765197128482862) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1646665) (lf 837765193840148526) (lf 1646665) (lf 1646665)) (node (lf 843875) (lf 1022420480244023328) (lf 843875) (lf 843875))) (node (node (lf 42333143965709) (lf 3326241) (lf 114361021104176) (lf 42333143965709)) (node (lf 11879702697) (lf 1035951068658057312) (lf 11879702697) (lf 11879702697)) (node (lf 14966988999) (lf 8855473082258443518004) (lf 14966988999) (lf 14966988999)) (node (lf 136905372803301) (lf 1022435876628267088) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 83418980840616371656237060) (lf 3359067) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16577257623) (lf 1117004865827602460) (lf 16577257623) (lf 16577257623)) (node (lf 52232775721031) (lf 1080987063388209236) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175194343) (lf 5903624714399380570126) (lf 16175194343) (lf 16175194343))) (node (node (lf 53328528777233) (lf 138547391594503) (lf 53328528777233) (lf 53328528777233)) (node (lf 1548469) (lf 131953878499386) (lf 1548469) (lf 1548469)) (node (lf 122610379350171) (lf 1022418279878557708) (lf 122610379350171) (lf 122610379350171)) (node (lf 7852433461) (lf 990895282047123476) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 319495) (lf 1148555360443678910) (lf 107762877497376) (lf 319495)) (node (lf 12685025445) (lf 1026919677798285319) (lf 12685025445) (lf 12685025445)) (node (lf 14564270277) (lf 1080959575597416494) (lf 14564270277) (lf 14564270277)) (node (lf 130307497435301) (lf 124809335046180) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11745222795) (lf 3375413) (lf 104466221613116) (lf 11745222795)) (node (lf 12148170915) (lf 1144040758115811430) (lf 12148170915) (lf 12148170915)) (node (lf 1712209) (lf 1116994970223018042) (lf 1712209) (lf 1712209)) (node (lf 892971) (lf 16846143582) (lf 892971) (lf 892971))) (node (node (lf 1677910037) (lf 3391845) (lf 1677910037) (lf 1677910037)) (node (lf 12416622761) (lf 1144037459110920220) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415255) (lf 8486529212276024311894) (lf 135804250415255) (lf 135804250415255)) (node (lf 13577312605488242360368) (lf 96766553096206) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 8338730055520019054755) (lf 136348502523932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819341489) (lf 15033172052) (lf 12819341489) (lf 12819341489)) (node (lf 138553499295962) (lf 1022435872199081998) (lf 138553499295962) (lf 138553499295962)) (node (lf 16712130791) (lf 990876590483390486) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1187975) (lf 3195149) (lf 990895283120865316) (lf 1187975)) (node (lf 1433647) (lf 1008918475777507404) (lf 1433647) (lf 1433647)) (node (lf 1794251) (lf 9371972905825460846638) (lf 1794251) (lf 1794251)) (node (lf 131407143297191) (lf 1022425978875985968) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940559) (lf 3309887) (lf 7969885260326791331908) (lf 14026940559)) (node (lf 93091568025198314593337380) (lf 15301640220) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16175079633) (lf 8855464078357723643962) (lf 16175079633) (lf 16175079633)) (node (lf 1958091) (lf 82472767504396) (lf 1958091) (lf 1958091))) (node (node (lf 14563877013) (lf 3441009) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399027) (lf 98967723868206) (lf 34638710399027) (lf 34638710399027)) (node (lf 53332287348809) (lf 9298239996915272777818) (lf 53332287348809) (lf 53332287348809)) (node (lf 974947) (lf 82473304375316) (lf 974947) (lf 974947))) (node (node (lf 15503532199) (lf 13691297868) (lf 15503532199) (lf 15503532199)) (node (lf 4765294659) (lf 125358956118106) (lf 4765294659) (lf 4765294659)) (node (lf 17114603743) (lf 124809334915092) (lf 17114603743) (lf 17114603743)) (node (lf 13872496543863466033208) (lf 127553416003606) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 548899) (lf 2089211) (lf 990900780007997466) (lf 548899)) (node (lf 15637749927) (lf 16107233392) (lf 15637749927) (lf 15637749927)) (node (lf 1026932878649892996) (lf 139653412798566) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123710025113761) (lf 1022418280818081818) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9597722763) (lf 3293463) (lf 127554489745446) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 1080981567239487574) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 1144013269855010868) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642281) (lf 16845881406) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161207443) (lf 3375445) (lf 15571058792) (lf 14161207443)) (node (lf 12416606375) (lf 1144013269854748700) (lf 12416606375) (lf 12416606375)) (node (lf 14698569875) (lf 8855473095452583051340) (lf 14698569875) (lf 14698569875)) (node (lf 15906676941) (lf 6936804511016068513804) (lf 15906676941) (lf 15906676941))) (node (node (lf 15944730714125) (lf 3441021) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 126455917625396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117012018962432152) (lf 9298240003512342544486) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1728691) (lf 7231862348601457147924) (lf 1728691) (lf 1728691)))) (node (node (node (lf 7158066364012550996100) (lf 9335178535360133824700) (lf 6936804522011184791584) (lf 7158066364012550996100)) (node (lf 1400971) (lf 1008901982968873006) (lf 1400971) (lf 1400971)) (node (lf 7047028807) (lf 8855274920576303972398) (lf 7047028807) (lf 7047028807)) (node (lf 1859747) (lf 1022435873407041568) (lf 1859747) (lf 1859747))) (node (node (lf 9887797112474236461060) (lf 3260709) (lf 127555160834096) (lf 9887797112474236461060)) (node (lf 16174686377) (lf 1080989262411497479) (lf 16174686377) (lf 16174686377)) (node (lf 14966988943) (lf 9298239976024551850036) (lf 14966988943) (lf 14966988943)) (node (lf 136904835899561) (lf 15235416144) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 98966046916740) (lf 3490139) (lf 98966046916740) (lf 98966046916740)) (node (lf 1107986675349635222) (lf 123151745450012) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232641372183) (lf 1080990361923141716) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114718439) (lf 84671925010446) (lf 17114718439) (lf 17114718439))) (node (node (lf 10625756950164750401552) (lf 95666437472284) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1564735) (lf 13690896460) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 1022425976460066828) (lf 122610245001371) (lf 122610245001371)) (node (lf 16980549861) (lf 7969849205141493235732) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1368199) (lf 3293443) (lf 114359947362336) (lf 1368199)) (node (lf 15906349233) (lf 1135006071070359604) (lf 15906349233) (lf 15906349233)) (node (lf 15638143177) (lf 9150548926545760272430) (lf 15638143177) (lf 15638143177)) (node (lf 8707908163813707907236) (lf 1022413883576811558) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 2214731791) (lf 3211577) (lf 114361826410556) (lf 2214731791)) (node (lf 1466515) (lf 1144046255673950320) (lf 1466515) (lf 1466515)) (node (lf 62128917192777) (lf 8855401027962940342330) (lf 62128917192777) (lf 62128917192777)) (node (lf 811083) (lf 6493893502061884063756) (lf 811083) (lf 811083))) (node (node (lf 2214797333) (lf 3539301) (lf 2214797333) (lf 2214797333)) (node (lf 1515673) (lf 1135032458745249820) (lf 1515673) (lf 1515673)) (node (lf 135804653068487) (lf 9298194958719975735382) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507057856721) (lf 990896381156114446) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10773132748219717271556) (lf 139646432673799) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12819243169) (lf 16643981396) (lf 12819243169) (lf 12819243169)) (node (lf 1826911) (lf 16845488142) (lf 1826911) (lf 1826911)) (node (lf 17114783959) (lf 990879889018322966) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1187973) (lf 3162383) (lf 8560172045895129923620) (lf 1187973)) (node (lf 34637770711055) (lf 1135019265209892940) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 9150666020136072118318) (lf 1679437) (lf 1679437)) (node (lf 8781695141208057757862) (lf 1044959919931719728) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879587985) (lf 3227973) (lf 118760409858116) (lf 11879587985)) (node (lf 101716973740197) (lf 16912449564) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353741) (lf 9372026955618059157562) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056395) (lf 6936669403027247153164) (lf 2056395) (lf 2056395))) (node (node (lf 7969822190145161576596) (lf 3391859) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638576050203) (lf 117659421818926) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332377) (lf 9298185957018279116896) (lf 53332287332377) (lf 53332287332377)) (node (lf 679987) (lf 6936669407425293664276) (lf 679987) (lf 679987))) (node (node (lf 15503581351) (lf 14362001413) (lf 15503581351) (lf 15503581351)) (node (lf 14161600707) (lf 138553095848026) (lf 14161600707) (lf 14161600707)) (node (lf 17114587351) (lf 16845537300) (lf 17114587351) (lf 17114587351)) (node (lf 136905775325369) (lf 7674566195271317061658) (lf 136905775325369) (lf 136905775325369))))) (node (node (node (node (lf 1335429) (lf 1711436586065756268) (lf 118757591285786) (lf 1335429)) (node (lf 12416589993) (lf 16912523388) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821732469624815622) (lf 138555109113976) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709622460577) (lf 124809334964250) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10403045515) (lf 3277083) (lf 990896383437815856) (lf 10403045515)) (node (lf 62125695688745) (lf 1117010364392734806) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707854109071898132676) (lf 8855419039062914973748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789404901) (lf 15235317828) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1220629) (lf 3490133) (lf 1220629) (lf 1220629)) (node (lf 16577454265) (lf 1026922976333217820) (lf 16577454265) (lf 16577454265)) (node (lf 12544308436063486623812) (lf 9372026965513663807564) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1941709) (lf 104463000387596) (lf 1941709) (lf 1941709))) (node (node (lf 33537319477269) (lf 3359103) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860061) (lf 139650057355316) (lf 68723570860061) (lf 68723570860061)) (node (lf 52232909840411) (lf 9298276037806919712880) (lf 52232909840411) (lf 52232909840411)) (node (lf 8121131109) (lf 91269397528596) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 303109) (lf 14093884496544902529118) (lf 990895282852429856) (lf 303109)) (node (lf 12550758563) (lf 1116988374025961518) (lf 12550758563) (lf 12550758563)) (node (lf 5973352521) (lf 8265060175009817395246) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076773038304280644) (lf 16845635616) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 918813498284261508) (lf 3260711) (lf 108863999754296) (lf 918813498284261508)) (node (lf 16174686377) (lf 1135032459349426276) (lf 16174686377) (lf 16174686377)) (node (lf 14966907023) (lf 8412634134196832010298) (lf 14966907023) (lf 14966907023)) (node (lf 9150666052579048063144) (lf 15235481688) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10256777027746147745798) (lf 3318163) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 66524279119913) (lf 139646433132572) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610110882003) (lf 1117024657037197396) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114718383) (lf 90169483231246) (lf 17114718383) (lf 17114718383))) (node (node (lf 2617548835) (lf 9060384796) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 125358016593996) (lf 12819325103) (lf 12819325103)) (node (lf 9224362949183415074970) (lf 1022439170599796748) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2023543) (lf 108861583835156) (lf 2023543) (lf 2023543)))) (node (node (node (lf 335879) (lf 3383707) (lf 122056528871456) (lf 335879)) (node (lf 15906152589) (lf 1035930177802911802) (lf 15906152589) (lf 15906152589)) (node (lf 6107537483) (lf 8855419035764380090414) (lf 6107537483) (lf 6107537483)) (node (lf 57731273252903) (lf 1022431475763118118) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288473613) (lf 3326265) (lf 14765490236) (lf 3288473613)) (node (lf 31339638579237) (lf 11677319196) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396716473473078722576) (lf 8412697184591615311930) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 109412288176133264657432618) (lf 6051198665889813790732) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5972959257) (lf 3457383) (lf 5972959257) (lf 5972959257)) (node (lf 12416622761) (lf 1135033558256893980) (lf 12416622761) (lf 12416622761)) (node (lf 8191327264458147414166) (lf 9298276023513268551766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367919587504) (lf 114358739402766) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 15369412773) (lf 11677319175) (lf 15369412773) (lf 15369412773)) (node (lf 12416589985) (lf 123159664394326) (lf 12416589985) (lf 12416589985)) (node (lf 69825364451415) (lf 1022407285298987028) (lf 69825364451415) (lf 69825364451415)) (node (lf 2023639) (lf 101165136543766) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1253521) (lf 3293455) (lf 127554355527716) (lf 1253521)) (node (lf 105015240155303) (lf 131950455947348) (lf 105015240155303) (lf 105015240155303)) (node (lf 12248998395249496195084) (lf 8043618184630142189620) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129454243941) (lf 1022425979412856888) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1204243) (lf 3227975) (lf 118760544075846) (lf 1204243)) (node (lf 134702859493557) (lf 1008901980485435420) (lf 134702859493557) (lf 134702859493557)) (node (lf 132506252353681) (lf 1035940071327039564) (lf 132506252353681) (lf 132506252353681)) (node (lf 1941613) (lf 84671790792716) (lf 1941613) (lf 1941613))) (node (node (lf 10404224881745549475850) (lf 3252619) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 94905178124558541550600218) (lf 126455514972206) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103972048106303450790821912) (lf 9298240000213807661152) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2007267) (lf 8191048004439824875540) (lf 2007267) (lf 2007267))) (node (node (lf 3288670247) (lf 14630821978) (lf 3288670247) (lf 3288670247)) (node (lf 55531042021443) (lf 131956428636256) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018337) (lf 1022413882503069718) (lf 53332690018337) (lf 53332690018337)) (node (lf 136904835801273) (lf 8560009910810986151962) (lf 136904835801273) (lf 136904835801273)))))) (node (node (node (node (node (lf 155655) (lf 1121531562716496056) (lf 101165404979226) (lf 155655)) (node (lf 7046766629) (lf 15301910628) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115943860034904068) (lf 131956697071716) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1585320401457250336) (lf 124809334931478) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1646761) (lf 3277077) (lf 96768163708966) (lf 1646761)) (node (lf 96218744414351) (lf 139646903238740) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082829) (lf 8265060178308352278580) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500754985) (lf 1022431477239513148) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3422773267) (lf 3457357) (lf 122059750096976) (lf 3422773267)) (node (lf 134702322458773) (lf 918833285130780700) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704933443) (lf 8855446073854818779212) (lf 5704933443) (lf 5704933443)) (node (lf 7315693645) (lf 990879888347234316) (lf 7315693645) (lf 7315693645))) (node (node (lf 119857170497674) (lf 3473785) (lf 119857170497674) (lf 119857170497674)) (node (lf 103916399648923) (lf 102266661453876) (lf 103916399648923) (lf 103916399648923)) (node (lf 136903762043081) (lf 9298194966416557129828) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023635) (lf 6936696429023057936404) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597575) (lf 1711436585663037500) (lf 90170691190816) (lf 1597575)) (node (lf 3959808043) (lf 17046683655) (lf 3959808043) (lf 3959808043)) (node (lf 127008023044291) (lf 8264952088618760306734) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013431976446263456) (lf 1022408385615937568) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7453250302387237781643) (lf 3211553) (lf 8560181059691454447664) (lf 7453250302387237781643)) (node (lf 11879702697) (lf 1135026961925505114) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898083468) (lf 8855464075059188760628) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789404841) (lf 1044959921408114758) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 83417800140907063963435012) (lf 3227993) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12013854871) (lf 1026932871938015260) (lf 12013854871) (lf 12013854871)) (node (lf 1761367) (lf 1144031961552699476) (lf 1761367) (lf 1761367)) (node (lf 8523735143) (lf 14765096972) (lf 8523735143) (lf 8523735143))) (node (node (lf 10478020867438799912972) (lf 3506559) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12685107381) (lf 123157785346106) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825607806998102042) (lf 1022405085738827788) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389566517) (lf 7969822183543728963604) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1613957) (lf 140204310388959) (lf 7674728328156437577760) (lf 1613957)) (node (lf 12684976293) (lf 918833288956182580) (lf 12684976293) (lf 12684976293)) (node (lf 14564270279) (lf 9371864819434403758126) (lf 14564270279) (lf 14564270279)) (node (lf 134705812644037) (lf 1022425978070679588) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1215997189231337478) (lf 3244337) (lf 122058139484216) (lf 1215997189231337478)) (node (lf 3959840787) (lf 1117019160351539302) (lf 3959840787) (lf 3959840787)) (node (lf 1071978771065159822) (lf 1008908577555513402) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 909421) (lf 2056412) (lf 909421) (lf 909421))) (node (node (lf 14429642899) (lf 3490145) (lf 14429642899) (lf 14429642899)) (node (lf 1405189058262794264) (lf 1026943867054456860) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 122610110881943) (lf 8486511197877514797142) (lf 122610110881943) (lf 122610110881943)) (node (lf 13577312605488510992464) (lf 6936768483318561112078) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476967587) (lf 131950321729564) (lf 11476967587) (lf 11476967587)) (node (lf 12819325103) (lf 139651667968076) (lf 12819325103) (lf 12819325103)) (node (lf 139103322218701) (lf 1022413881966198798) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523800663) (lf 122055723565076) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 598057) (lf 3293449) (lf 96768029491236) (lf 598057)) (node (lf 1062952877965000844) (lf 963882479369502796) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14698520779) (lf 8855464071760653877294) (lf 14698520779) (lf 14698520779)) (node (lf 131407277777063) (lf 16845684774) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9731956877) (lf 3506491) (lf 14765506622) (lf 9731956877)) (node (lf 31339638464533) (lf 14362001436) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432081) (lf 9298167921729048674362) (lf 14027432081) (lf 14027432081)) (node (lf 1941675) (lf 990873291277369356) (lf 1941675) (lf 1941675))) (node (node (lf 14563877015) (lf 3285391) (lf 14563877015) (lf 14563877015)) (node (lf 16711622825) (lf 1135043453861691420) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 8855464095949909688410) (lf 1777753) (lf 1777753)) (node (lf 974965) (lf 5903633724897170210836) (lf 974965) (lf 974965))) (node (node (lf 10847144907794660253702) (lf 12080701492) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 104465954111648) (lf 138552827412566) (lf 104465954111648) (lf 104465954111648)) (node (lf 140202833862875) (lf 1022425976996937748) (lf 140202833862875) (lf 140202833862875)) (node (lf 66527500640313) (lf 114359276273686) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 286731) (lf 1007707) (lf 8560136011600552755226) (lf 286731)) (node (lf 11342766245) (lf 15435874311) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 131956831289446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025212065) (lf 16845553686) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1812045835) (lf 3211543) (lf 990896382766727206) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 1026938371845161046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 1026919677798547508) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500738633) (lf 15235252284) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161191059) (lf 3244369) (lf 122060286967896) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1080962874132037660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134467) (lf 8855464088253328293964) (lf 14430134467) (lf 14430134467)) (node (lf 16175177933) (lf 7305703363693911605260) (lf 16175177933) (lf 16175177933))) (node (node (lf 18143888236565) (lf 3375485) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227824150620029082) (lf 119858847760436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117015867454570696) (lf 9298276031209849946212) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056371) (lf 8191075026037589147668) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1335443) (lf 1139548161054703804) (lf 7305703374689027883040) (lf 1335443)) (node (lf 1433771) (lf 918829990421299246) (lf 1433771) (lf 1433771)) (node (lf 4899528773) (lf 7896044228741662457902) (lf 4899528773) (lf 4899528773)) (node (lf 1876195) (lf 1022424878290599968) (lf 1876195) (lf 1876195))) (node (node (lf 9887580933094851559428) (lf 3178789) (lf 118759067680816) (lf 9887580933094851559428)) (node (lf 11879702673) (lf 1035953267547095140) (lf 11879702673) (lf 11879702673)) (node (lf 16040730823) (lf 9150620987438333214772) (lf 16040730823) (lf 16040730823)) (node (lf 132506789388489) (lf 124809335406672) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 810731505810817156) (lf 3391835) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855785096216887446) (lf 1135019264605519900) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 65427317923927) (lf 1035953265466703956) (lf 65427317923927) (lf 65427317923927)) (node (lf 17114734831) (lf 990873291411587086) (lf 17114734831) (lf 17114734831))) (node (node (lf 1297054836503805968) (lf 1089564) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 16980091061) (lf 136351925076026) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439131) (lf 1022420478901846028) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980582645) (lf 8560136008302017871892) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 581639) (lf 1148555360443547838) (lf 8560181050895361425440) (lf 581639)) (node (lf 11879620749) (lf 1080962875541815348) (lf 11879620749) (lf 11879620749)) (node (lf 15638012101) (lf 1144009971320127534) (lf 15638012101) (lf 15638012101)) (node (lf 134705543946405) (lf 1022439172210409508) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 783705509597364358) (lf 3424565) (lf 990899682778054716) (lf 783705509597364358)) (node (lf 12148170899) (lf 1144040757645852679) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 1144016568389894202) (lf 53331750395977) (lf 53331750395977)) (node (lf 909411) (lf 15571116136) (lf 909411) (lf 909411))) (node (node (lf 2214797335) (lf 3424613) (lf 2214797335) (lf 2214797335)) (node (lf 12416622745) (lf 1035953265466703900) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631495) (lf 8855464093750886432854) (lf 122609976631495) (lf 122609976631495)) (node (lf 13577312604388730732592) (lf 101164599672846) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1351717) (lf 138547391594524) (lf 1351717) (lf 1351717)) (node (lf 12819341473) (lf 15301640276) (lf 12819341473) (lf 12819341473)) (node (lf 1135030266232520908) (lf 124809334865934) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16712130775) (lf 84672461881366) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1253511) (lf 3244301) (lf 103365099356196) (lf 1253511)) (node (lf 34637904994343) (lf 1035940073407561804) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663115) (lf 8855473078959908634670) (lf 1663115) (lf 1663115)) (node (lf 135805189808295) (lf 1022431476434206768) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805715085) (lf 3350935) (lf 8560181070686570725444) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 15435874332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206673) (lf 9298185936127558189114) (lf 15101206673) (lf 15101206673)) (node (lf 1958059) (lf 5903651734897633214476) (lf 1958059) (lf 1958059))) (node (node (lf 12416458905) (lf 3457393) (lf 12416458905) (lf 12416458905)) (node (lf 34638710399003) (lf 102266258800686) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769431) (lf 9372026973210245202010) (lf 66526963769431) (lf 66526963769431)) (node (lf 974931) (lf 5903651739295679725588) (lf 974931) (lf 974931))) (node (node (lf 11745419427) (lf 13691314252) (lf 11745419427) (lf 11745419427)) (node (lf 13356277955) (lf 126458467762266) (lf 13356277955) (lf 13356277955)) (node (lf 14967070935) (lf 1044959918052671508) (lf 14967070935) (lf 14967070935)) (node (lf 113643491687329514818043960) (lf 6493974574551758274586) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056411) (lf 114359544709146) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 16644087928) (lf 11879653541) (lf 11879653541)) (node (lf 1630279) (lf 136355548954736) (lf 1630279) (lf 1630279)) (node (lf 123709890961617) (lf 1022420479841370138) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 10403029131) (lf 3326231) (lf 8560118009296671146032) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 1080981567373705302) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 8265105214304626065460) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807456308923179341512744) (lf 1022425980218163268) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013756563) (lf 3391829) (lf 127558247841886) (lf 12013756563)) (node (lf 12416606359) (lf 918836583665713180) (lf 12416606359) (lf 12416606359)) (node (lf 48933972369477) (lf 9150621000632472748108) (lf 48933972369477) (lf 48933972369477)) (node (lf 1941733) (lf 101164465455116) (lf 1941733) (lf 1941733))) (node (node (lf 33537051025429) (lf 3473789) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548349) (lf 131953475846196) (lf 1548349) (lf 1548349)) (node (lf 9150593986187843141784) (lf 9372026979807314968678) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9224480056518695862450) (lf 990882087907393556) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1089541) (lf 2089087) (lf 7969822190140798730272) (lf 1089541)) (node (lf 11745452195) (lf 1026916381478387758) (lf 11745452195) (lf 11745452195)) (node (lf 5436416069) (lf 9150422825756193669166) (lf 5436416069) (lf 5436416069)) (node (lf 1876069) (lf 124809335013408) (lf 1876069) (lf 1876069))) (node (node (lf 9731940491) (lf 3309861) (lf 103366441533496) (lf 9731940491)) (node (lf 1450129) (lf 1080989263955099748) (lf 1450129) (lf 1450129)) (node (lf 16040730767) (lf 9372026952319524274228) (lf 16040730767) (lf 16040730767)) (node (lf 136905372803273) (lf 124809335472216) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 98966248267908) (lf 3539291) (lf 98966248267908) (lf 98966248267908)) (node (lf 1107989974287171734) (lf 131948912214044) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103367511432038939215151174) (lf 1117019159478976596) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1958119) (lf 6493974567954688507918) (lf 1958119) (lf 1958119))) (node (node (lf 15100813465) (lf 98964972404764) (lf 15100813465) (lf 15100813465)) (node (lf 69823216705583) (lf 117661435084876) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956933029675210) (lf 1022431474018287628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980549813) (lf 104463537258516) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1630343) (lf 3326211) (lf 118757993938976) (lf 1630343)) (node (lf 15906250893) (lf 1144013270325116980) (lf 15906250893) (lf 15906250893)) (node (lf 8560262142083443769540) (lf 9298122879135705120814) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003056068993060733092) (lf 1022418281623388198) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 3288473615) (lf 3227961) (lf 990910677894496316) (lf 3288473615)) (node (lf 12550824099) (lf 1135043454465704056) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192721) (lf 9150548933142830039098) (lf 62128917192721) (lf 62128917192721)) (node (lf 811051) (lf 78074720927756) (lf 811051) (lf 811051))) (node (node (lf 3825410069) (lf 3359079) (lf 3825410069) (lf 3825410069)) (node (lf 2039993) (lf 1144039658134208540) (lf 2039993) (lf 2039993)) (node (lf 122609976533143) (lf 9371981935014948159574) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057660081) (lf 104463134605326) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10773348921001831055364) (lf 139647037456412) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12685090993) (lf 16912449620) (lf 12685090993) (lf 12685090993)) (node (lf 53332690034775) (lf 1022399588717477908) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089207) (lf 87970996813846) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1253509) (lf 3211535) (lf 118758262374436) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 1135019265344110668) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 42336231399437) (lf 9298239972726016966702) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076843046387410583718) (lf 15235153968) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14027071633) (lf 3342661) (lf 14765555780) (lf 14027071633)) (node (lf 101716973740181) (lf 17046683676) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556881) (lf 9372080998813587701818) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056363) (lf 7969687071156861091852) (lf 2056363) (lf 2056363))) (node (node (lf 1269787) (lf 3424627) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 119858445107246) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865737) (lf 8855473106447699329120) (lf 66526426865737) (lf 66526426865737)) (node (lf 111830139851395718072385586) (lf 7674539170375017906196) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8486285992611741450374) (lf 14362386518) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8338874188302428700867) (lf 139652607492186) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144037465621479638) (lf 1022405086409916438) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 136905641238745) (lf 7969714100451206758426) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1597573) (lf 14020088513050675347516) (lf 999920073890840602) (lf 1597573)) (node (lf 15637815465) (lf 16912449543) (lf 15637815465) (lf 15637815465)) (node (lf 12027736550504451858438) (lf 139654620758136) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1013431976714764496) (lf 1044959918455324698) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11476787339) (lf 3375389) (lf 104465416306736) (lf 11476787339)) (node (lf 62125695688721) (lf 1144031961552699399) (lf 62125695688721) (lf 62125695688721)) (node (lf 8117504253868195217548) (lf 8855446060660679245876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835916005) (lf 1022431477910601798) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46732801122323) (lf 3359063) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416508055) (lf 1080966172666970140) (lf 12416508055) (lf 12416508055)) (node (lf 12544182333624451366932) (lf 1026938369496236116) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1957999) (lf 107761535320076) (lf 1957999) (lf 1957999))) (node (node (lf 33537319477261) (lf 3383707) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570810909) (lf 112162668904506) (lf 68723570810909) (lf 68723570810909)) (node (lf 12765696389844703002698) (lf 1022395190134030348) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8121131093) (lf 6936768486617095995412) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 565253) (lf 14093884496544902529086) (lf 8560136014899087638560) (lf 565253)) (node (lf 12550758539) (lf 1116988373152940039) (lf 12550758539) (lf 12550758539)) (node (lf 7047094345) (lf 8412634127599762243630) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076773038304280612) (lf 1022408385884373028) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1171471) (lf 3309863) (lf 114361557975096) (lf 1171471)) (node (lf 16174686353) (lf 1144039658604183652) (lf 16174686353) (lf 16174686353)) (node (lf 16040845455) (lf 8855355991966666555450) (lf 16040845455) (lf 16040845455)) (node (lf 8855486620552901755048) (lf 16846094424) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1252047977019793414) (lf 3342687) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 66524279119897) (lf 1008923970718318620) (lf 66524279119897) (lf 66524279119897)) (node (lf 119311441748167) (lf 1144046255204073556) (lf 119311441748167) (lf 119311441748167)) (node (lf 1958063) (lf 6936723447322287325198) (lf 1958063) (lf 1958063))) (node (node (lf 2885984291) (lf 117656804573212) (lf 2885984291) (lf 2885984291)) (node (lf 17114325179) (lf 126457528238156) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956382669815962) (lf 1044959917515800588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523817079) (lf 114359142055956) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 204817) (lf 3178761) (lf 127554087092256) (lf 204817)) (node (lf 15906349197) (lf 1080966174076698682) (lf 15906349197) (lf 15906349197)) (node (lf 5167996939) (lf 9371927869829187059758) (lf 5167996939) (lf 5167996939)) (node (lf 108203214782563847118798918) (lf 1022435873809694758) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5435957261) (lf 3359035) (lf 122058407919676) (lf 5435957261)) (node (lf 31339638579221) (lf 12080021532) (lf 31339638579221) (lf 31339638579221)) (node (lf 101553901350691461164236816) (lf 8855419042361449857082) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958125) (lf 6789068428839538032652) (lf 1958125) (lf 1958125))) (node (node (lf 5973155865) (lf 3309929) (lf 5973155865) (lf 5973155865)) (node (lf 12416622745) (lf 1144040757645852700) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571222) (lf 9372062999808240975958) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8892402629997261095088) (lf 118756785979406) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8412526037914533249156) (lf 11678048302) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 855787295642878112) (lf 125358687682646) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1576312652513886294) (lf 1022408384810631188) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 2039929) (lf 990895282181341206) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1384593) (lf 3326223) (lf 6789194543922755797030) (lf 1384593)) (node (lf 97318524477583) (lf 136348368306260) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124496039062568972) (lf 8264979113515059462196) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 66527500755045) (lf 1022431476971077688) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1543675923) (lf 3260743) (lf 14765572166) (lf 1543675923)) (node (lf 101716973625493) (lf 1026916379263352860) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855446076609772716176) (lf 1080976068271833164) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584194661) (lf 6493974566855176880140) (lf 7584194661) (lf 7584194661))) (node (node (lf 10404368996933625331722) (lf 3375481) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 94905178115550791936065562) (lf 131953073193006) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103972048137830297584074776) (lf 9372026976508780085344) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007251) (lf 8559982885914686996500) (lf 2007251) (lf 2007251))) (node (node (lf 3825541159) (lf 14630838362) (lf 3825541159) (lf 3825541159)) (node (lf 55531042054213) (lf 136354475212896) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332689952801) (lf 1022418280549646358) (lf 53332689952801) (lf 53332689952801)) (node (lf 1121531563521933528) (lf 87971265249306) (lf 1121531563521933528) (lf 1121531563521933528)))))))
set_option maxRecDepth 524288 in
private def p41662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a164be88a8a5070d5c4015281931a21b293fc17124fb03d4044527b80a6015419a52798ef61e0c1ab8800a4ef0ae43ae52758f061bac3bd86b70eb611443ff527381ee0222938c1a907d149be1da83e6a4db205c2e6526b8b9a3b1a934c5c91d8d499e48a852095532aa45558088a4cb01a40eb926391622182432c06910ca24a292fd25f10c54986493925f92fa243a92ec2bb011122ce4be88b295832afc5608088a4b703b4044418b82e602220c4c18b0052062292cc2bf057a022292bc2ab24ab1ccc14a481da24a1e94365881ca4a70ce4198811102ca0522928c20303a9493e91b85bd0df614542898235046200d2926c2d905ae47da904c8150e7a4822925c8e911e224da924c8150fa61cd44265227a44e2132490c9851241491e07c8088a48b23c4474495d92e22572921c4290ce126764ce88df107f203441f877106f149064a18604a47f45a44c7523d8e920a6c1484831874a20c291dc993128548e63e28727107948de37887910b79487e11c83908b27164c90f52358e1a20ba8fec4e50989456e231849ca23f113c044511d903244741c9911f05ae0b648fe4831903220c4419878122b522664c58898a46722ac918c86500d1447640c86f9047a08fc88e522f9152235e4be88d691b724f446d522d8a1614e2915c66b0d8148a6391892c90bb217441e52278f120e32912c7231079259639987608dbb259436e52238e2247ee23692189047202c41151cd8faa212a497c8190f2a0b5c16c91fb0b7d216642c899090bb203c4ce89a110ba21644c7892f239a1b2c41151dd901e117438491dca38f08e437d492d901e164c90f892d107a21743b391c6a443267c496521f901e168c2d086d123d5210e4068842a43b020404281baa43710a488c49478e62467a2c9c80b133a268442e8859131e24bc2c9485b90b6251a897c819225d46ee03491bb0691164e2d185a10d961da440e458f8ad214e22b1c58f010a164a2aec5630f0e157290cc7310df5485e237846b00694856406881d2427474c908c80d0f8a1c9c41f46638c5a198a907c6310e6e10a43ec8678a41b118c8ef520b8f4a3242413c7a5104d48261e4884ca40f08541078652a40b18c431a81f692c721744b186dca4071b744c7899f12c54806388904b04c60aac0fb493590b624d28ffc993125d47f623991fb88e200d28fcc233228320641689140a3ef11a42328034a3eb20f48b2d165125d47ce0188186a3e31c6c13151ef8cfa19828f6c95b134547ae3b7883ca3d318cc31a803487230eec40c8390920f25c448351e78b8e1c6441951e58e92478e4c8899312d547868908968a3bf1c748cf51dd93422164497899d10ba263c40e87690b3d476e39191d9901a20fa8ebc62f0f6a1c4c32951d58c5e1c5c8cf51d3a38626724adc98512b547461d8917ca39f0ae4131515fa2be21128e6c80f0b3e1da441051cb8e024726405881c907b203441e51c7931e20728e2c92d2387267c4c751c192e2230a8dfc109026504be02091af025d46f61a3806923772364432c96710c946e616a8797022a0cca140c0550cce0a040fb4313808a083c0e281de86130c243c08312a36f220c8dac98d114d46ce28685b8a363036c0d751af821e04343cb51ad85960e328d5c7dd029146a61648332a34f010c3d98136a2331f6c88c51a5808605ac044466d8c6219b437d51a380aa08bc11881f6a09f18bc319840ea09708441078262a08b4114827842f2095411621a843b2089468625c91a1085612b41f7849ca343110c222849ca33f206411986faa33b1cdc8cdc4630df54666085812ea32f08241a0438b830a061c1c585b50df54656085816b025d1556117871d08ce1bea2a7c5550a9e1e5a8c9c057089202228c8d05f0e8a41528c7c3d12065463608582ff025d462e05e871d04c546261c28184a30f0f4c1ee909e916326344584001801e00040ea40058022001400080690832217c47cc98b11f1461640a87cb22fd13ce2798088a307202c8c085a306f624b43b5882590ba263c41251819016237c473885d10b6263c49a85a10b461da43658824a2ff1cf41e2884ca2fb204c38987b5105d45ee1b3917986d202228bbc453011145d63d2880d0f8e140c8ba8825131e217446f897306f21b5c3bb51758d921b343bb837922e725dc4c288e2a2e3042409a513b902e179489d516f80fa16428b6c5030ad214da8b5c73f099545a64cf88de83d30b4c1a981e90661459e8a18602a2cb21644d0511ba23616fa8b1c81904660e461d18390a2c31c6c1d88266a2bf44cc1be515d8a0a0494290515b8dce0e328acc7190b95455e1658310a2ab15a430151538c5e19428a8c89112fa21e28a7c7dd0f2d453640b84670b79449e40b9126a297204c38c8467106a1dfc2de514986c20c328a3c44d0ffd45161688796a28744844a0514187760e3289fc813106144f640b850d0bde44ee23685b6a273205c28685ef08da16fa89bc81905a20e3289ac80d1082210c3b386c7103d44ce4d088e193262382898c2c306f144be1688239071944b622786c2a2572034496892f10ba21644c789a1103a1b1c41e512990ea262c485512788da14342df5125901e14142cf512387de110c3d88410a243267c4ce511f8b7a1e541c9511d8b7a446e289851500694466318873903ea19e235ec7d710a11aee35d80870d79) (q (ReplayFast.packedGroup 6 0x203c2d145a7901e169a2cfc80f0b3d168640785a08b4b203c2d2463f8c5618fa320c62b0c8142463889090a56b205495a52b38c624aca974c4e525d128d63878a349467204c5195257845e495a91ac8132469473640a91cca357014c8d5428184220a02903c62f240d46fe02191bea3cf204c8f351b3902e46ca8d6c819235946560219194a333010c8cc517f902a45fa0fbc05503ed10ae02b842a909f2054427484d902a2132425c8151095214640a88508d7b205435e45bb902e16ea2dcc8170b710e5640c83948b7f205c2df45b7902e16da2dec8170b79452e2e2914a817b010405e41cd8c6a07321fbc63307ed04d602181348263010c09846798c6219e28b8c04322e105260298148819f01440674133808604ca09bc043026d194e31786528caf18bc32b46778c6219da33ac6310ce919ce31886728ce318c433841df808a077a207c047081d1036023840c8827011c2094411808e104220ac04708290e3640c838c871f20641c7439390320e4a32ac62f0ca919663178658906b204c41a4833902620ca417c813105d20b6409882ca4f31c2c93c52c98e224b2291bc817246d481602a9204a09f011c8275123808e448a429c853002d4a96072843125490286067809f01421bea98cc069024e220c43053178b5a062298ad0b5215e1f9c84c5313885618cc1fa8796a6171e5c08d930aa6231bcc11f823d0f2e4c3e287851100694c3682090d50c024362985c6f30de2029c8f453098e4e1982983c77d0f0a1ffa149c05100aa0a4a96fc63103ea4b7a982c7b10d5a1ffa981cc010bb22fd2921c7cf0e6218c43519242a603015c2ae51478c6a1bcc0ef8264a1230aec46f4d558f8a1f1c6aa4f579eae09c4848435b86b6051419a46518f62451c32852cf828a4b3a97fd00303223c4a97ecfa9031e401a948c7cf0abe1dfc4014809805a11bc9484807900e1de440452fb8c5249a62c59268a5f3063c0cd8ef8a5ef059c0b28802a5d31cc423184c6a59f16242ae523ba51600bc08881f70671484e3e8928b06720cc4929814506b2022252ec0210046061a51ac73109ca1d8246fc73109e21d82461c8e911e24b3a412c80b104901ae890894a803b4b249558a33143a0074023927925ea237c974806b1456292c5228a570e0a1e8c40fc227076e484a035ca33143a4bd446f92e9003a011c93c806b146e296c55f83b7118501ae38287a710160104022807900d60ae413287d106ae4b5437791a307ce1d8419881a9099a1e0440185670c3a28d440f89918c1248ec4c8406ba5d2007403589e9076e2892035c7050f4e4ba400e8041008a01ac39582b904ca08948e182b925aa1e9c00e8a5c91bf287497a88de94bb485452e52f5808201141cb92f3857209aa909c72b2387202c8e14a4382ae46f246fc01d1486278c1da88c38f4e0074405804724f2010402282b904ca4b5411286f3118628dc516870511bd230e3e8880b008e49e490988c314b5484e9098a0ca5d71dfc2a08802a4271c143d392129487290c1e18a5694870ed41e1806b808e49e45218abe803b01ac03c801d00f601dc97552f18f461c14977c80b103d4bb615c823304c94bae3e8835705a20eec95e8333240a07dc351872d0eb6201c338854b09da1642974c7cb25694b9e3e59208a5cb41bc7d882e7216d4b8e0ca8e109043202c4105131844e44c2970cf93032a3c2a96fc6a30f9a4aca96ec2430df5230e395804724f2089c161837911ca23a44b888f1118626a49088aaf0d464acc96a81e1053609da96dcf9325b33c2c0ca8ffea5af1cc42768760a5ab1a8c969c72d0eb94b4628585dd0b41470e40f899da38626727f9c5dd10793c0677a8f01032a3fca77ac18f03363bd2521c7050f4e202c5328a43044e237e1618379104b209446f52139016484c40f52cf93524842966c2b107824b2e1ab83e6a593010402282ab045e0992955c7b325554b1e3778760a2e745cc3bb52c58bd2189a955c043008a0b2495552c383f6398a94dd29b00d14b06034929b01694afe39884ed0eb54af61ab92bb87760cc295cc731256f13943ad52b58e5e2132959c72d0ce54ac63e785830ffd4abe39982b10eb94ab61ab87d1100149e63179278a5470f0414a52798f621ab43284a339466010402292790dee4a8c3ac826492a325c44a852a38dd64a8a955c357061d030e02480c2a55322ac0d952a78e4e197a431c97d10c601a2456c913036223bc45652a589ba497e92f806894671bac51992a385721d82931c06924c60752950c31306694a7e3d187050c560c3c18681cf072e18fc40f9295929e26144ca528582ca022213ec27d03ed49f693f9179100549d6491888d93162232934c58d011145e60b7927c92eb264c4ba8776946749e493a92690f061dec94a88030eb21ae451991789d7f06c4733d285112128ce75f8e790f1a1e0c37b86eb00a6014402a80571c1e375473382931d561584138853314654a764928883931a220a934c4fd09f249a294dd28110c14a6645481b4a4d3205c934529782b646f2060c2a3018221f6465893d10f94a563fe86b9252e4a549475297902e1394934529580aa014c3c1878f06694a4e07f813ca36b235c463486d835e46d443652918856132a947c58d251b13f4044528b80a6015419c52898f5625de4c289770eed249e4be8926a50f229443ac98b10e9) (ReplayFast.packedGroup 6 0x508628285a0a83f1004320541d870e1e5aa0dd2170df550663d39340a6d31ee49b45417a392474c42054158a42504e48b89a0a823160ca01540f89c6118c9dfc737277d50363dc9152a8171b542cf54098f96213aa03c09500690f1639e83c4a80b1f3433c4c6f8e5631ba9dbc7cd27fd0ef61de93b6a8071f3c9ff538b8f4e4e2aa00c56b0a394ffe3d9836110054ff60ee8652a7f719ec33953b784724eda9fcc39f27ef1e9c41053f58f361e9469e53f390ce263a9f8c0e3246748cc0d753ef90c621e29f6c087010616622c7c5030b1d4fae3cd9340a2931ecc8a44cf38df2099a65ac0ef094132066408cb5073233ca640c39f073a32029f4c07f010606ea77ac6df0dce3bd29f3c7790f022134377838ca7cb020420751b5a36a0a929f1c07d09fd4f861c2818884b7096c37d43c5878a21429d0c39f27414f7e0ee93dd8e2e19629edc3bf27814f6638a8410a7af1e949a091c524754f5636591c8a7a70b0c1bf53d18a0614729e7c7c70ad221048a18604a79b08cc1c653cb9232253c4bb852105be1fb292fc43f041a497c26d53c98f7e1e6c89553c793424f1642c91c8a7871c143d191c8a78308cc9db53a78a0a4e9a995c46726554efe21484c0a77b1cdc3bf8779085219c43fb855aa7771e943e3856927734eb430253b7874246b29dac3f308191f4e3e9873510954ece33d8670a6e30ef49b8512ba256167c36586d12392474c41e53b18f5a25da9d3c7a526c644ac2cf89a1274d4ebe478890ea75b250c4a0885922424eae8e486c710794ea6890859f274f1b4441e53a58cf6105c33853a3926a16829d0c12503454e7e33d939d8ace1fa29cdd1d325dd4e66092839f0a464bbc9cbc91d13314d662e39358a72b19e433882150d894e4e042850d224e10842c0855b0aba4e4608891aaa71f47fc2cf538d882e13029c5c39f25dd4e263d29340a70f1fa49c2c91f12fd4e0e22a90fc8ca31acc328538192ea26829bfc33b06154d6e389935aa6431004990537d813a033a9bdc85913014de63ce867f0fd54dde2b49241a6c64902465c8cb10c14dd61008862a6e705ac099537184720e329b7c2c306f54db682f90570fce40e2151c86111960a8a9b5c67f25d71c1c9755321a64248ea9b4c1dd06154d9e4d091ff24754a4e9499116a6cb47149775363a3fe216440e53618f660c329afc13d26bb223442b535b8f6a454a976c7cf0106162440392ed10054d6638c882ca6af04440c253558762479a9a9c4e308c613029a8c7cb10954d3e15782ad01114d3633d8567100d4d2e1e2873d0d794d261618380a68f18f49a2c51d268724744a953418e12472299fc7190b8a20b299bc227266d4cf61d2917ca67747148e4533988da170c2db5337873a4bbc91f837ca66b1c6441753338e764732998c5730c054cbe07b81baa65b11742cf532b8b8216da994c73b0bda212a993c7af10014c9610f86bea6470adc1598088a643147448c8930a63f1e7c2b987e8a63b218446582a4a613178c28685b6a5e7087c976c7b10d7d4bae200863ca5a315bc3f452c1844e0e0295ec21f0d854a9e3e592a58e76212a94fc9210a6d130e37684c2a527431c3f3910ea51f0fbc21552538cfe1fa2928c85310ad493e2b587e8a47711748925227809e4a92060c0d70181480601c92c0a343202c94f518f902e493a050c0510141451e317914690130084404518d85aa48ea8c5c4fb251d46269459252903b202c40e517980aa4802097c169025d446e40b911aa26301048c546518c5e194277ac815244d267e02b91a0932718b4984435b8f9e0d6a4c6c78725d5262e0ce8ef4930b2044898498380964a4a4bec62d254d25ee38892f292f31c44976427d80aa09f24b9c21d22f125c616892bc92df20349684967807a49424b0c16b2319255e1e9918e929b025c8c4437d90220df231ec62b0c79049e01d81268cbf18b432f41d7807a075a0eac03d03a9101601f8404880700fc20140b3807202ca057c039015d02c601c80b0816b00e405a413d809604f209fc04b027d04ee025813a825700ec09540c580920312063c049018d079602681e483c701340f1412d807604b2203c03f080d079e02681e6825300ec094441b809e106a20ec04f083910660278418883f013c20f4841901a2102330c62d0cc1245e4c989169293264c4a64867933e219a48fc99f12ad24464cf891e917b259c45e48b592ce22d2438c96710e123264b388c890f7259c43d48ff92ce244247ec96711fd23d64be88f4912325f4448488592fa2212478c97d11f9234647888d0914723c4451491d92922472484c949121122864a488a08dbb25c436e495f92e225ba4a7c9851305233e4c288ce9233261448c493f930a253a477c8ef127d23de47788f6927b23bc4b0492b91de24aa489c8ef1225240e4778902927324f44af48ed927a23b2465c93d119522fe49e88be916f24f445b48f3931a23ca116c98b0459214e4c588529183262c49c48bb931622ea3bbc97b0eed21a64bc877690cf25cc3bb422d918208b2034c86900d12186433806890bf2184034485790be01a200bc857002d215642a8016a637100438387a908fe02a413481cf0c81457e1db872b101a05ec113915e91d323a447889a9108947be390862d23dd0de64088378870320441c0437b90220dea1bfc81106fd211640688448b47))) (q (ReplayFast.packedGroup 6 0x4efab00c4670b6d57fe39686a30eb557f643d889cabf715cc92055f992fe1fb2afbc7d1066557d63e3850b225557ce9cd883c8ecb49643b1c7650dbe1d8aaf8c163029157be3e1856f2bdb4724af5d37b0fd157a63ea884eabcf197c3f484170ace156aadcd5b90e8d579620b84cd0981578e48f898eabc3265c4af8746925f16fc239892eabbf14342ad55dd88521f642ad4ff38f8e3fca94cc8632531576e33d8746abb31a243f453c78e024f1a8cec6312339575e1e19248abab20648a255d39346253c3f455d184660e8c8a055cf8f720774ae6c3ad0615572e2f191b2ab9307dc19855c788da1302ae2d5850c7d570e2f1932aab830b243ee8332ab7f56143f455bda3b21b4c1bc55bb8fd656e64a7896c86ef1b5c1bb8974ab6f1a74adac72d0eb556ce2c2862690d31b7443455b1a9324762ad7c58310054a9e2f692a6ab5b4ed420683ef0ab556ae4a88932ab530f7440155a7ab4611faad2c63d08f6568e484895285bf0b7c43355a18bce212aacfc44f0829567634f8804ab3747142d0559987862132acbc8150fae53eaacac7230e0613443a355938cf60a6c3a455918fb61e5a8f0c7230f7e1a248f091d8ab1f098c13482b701794dfe271915aa3f326944d18951129e18fc3f581cf26fd30b638091f9104647241ce87a5185955feabf89a4a3f31c048fc83971045455e1659157061605ac098558d83ba1c5c131558b929225aaa5cd4b913455626344863f2b0a1faaac3c6890c7956164a48980a8972544a255583a2424762ac0c39d104555fe4af8748aafb1e1c402557b8fa20d448d455798f4e0e6c9775143a28620f2abbc16d0b214ff638b93fca3c347843a355758f4a4722ab9d56f02ce05242a083252ad955c635c801d011155be08981152adb1fdc3f98796aad700bc0148143293555a68d79548aacf0b9c0ea5565a33a10aaab1c11502261e5aab0c09501ce02f4067952188c61cfca90555f88325576481887eaab71ce41485559805603a40f780ceaaaf06141de80ceaaab059c2a58148aaa703fc09555518dbe1bb425054058d7e501436244a7894e1b9424f554f8936122c37d48ad81c622b426c554d85ae08f41c9554b824e0d0446d8888aa9305a4098428d851a54828cdc411081a1c548cd48bb9176078c13680ceaa8f00e406f8856aa8b1b9c37c84a2aa8705bc074911eaa8300bc0158184aa7f114c27f953d8eaa1d4437d553b833604a2a9cc101031e04a2a9bc2ff026554d63fe951b2a671c2c36055318c2e1d82a97c903112d132628d83ed0805130e26184c8aa5b1804887552b880621ce47b8872aa5303e427f552780fa165aa92c49309fd548e36f86ed0945548638e9424aa3f05c42cb51178e8a445a932c03d0d0619f4932551d8cfa1012a8dc7fd0d855466a4681310b321ecc8d754c58e025312a8bd0b30bfe42b2a8ac43510c5544e16494c2aa231f5c427550f8fb61ce40fa8672aa1b1b9437c8262aa171c6c3db8834892b121c24a86fa866f081401e804b02a248c2197c3370f120cbaa84c22108aa1ff436255078a6604f2a82c5430b21540e4ae8868aa0352fc48754ff822e1e5aa7ec0ff025153ee1648796a9f307240ef54f78c2e1642a7ac64903bd53ce32586c4a9e3049c00680aea9df149c2c854ed821604c2a75c323062e1e5aa74c3270f2d539e3258410a9cb123420654e38202065409454e1812e02f2a6fc0a3030d537645b8888a9b70fbc947869f0821536604680c30162535e9408876a9ab049ca3f813ca9a70b5401a54d1a94a21e244dc10502fe04f4448889a83cf22fc0f3483fa24245a441f54cf8f261e1419a54cda3b2532e8998378a993026407980bca98f085c0ef54c5a3ca4722a61c7d1066153060a794a9020a21e4a5fc8910279447e023911ea97b192c20a54bb8a1a157aa5cc94f0fd552de2ee93c8a96b1ea43d5879d192152ce36391d8a963219c4bf54afa52a18f2a56c77106f152ae06b80d5206152a604980c2a94f038c06c8f36a94b224409d54a3807600fc01e8f94a9431f6c33c549f887a3acaa4ecea11cbe197475d469b90c224e434d549ba61e157a9ccc7a7273147b63e2921123da25f2947c443251d52664a789a2a92f06f40ea54958f464852a49d1430c0d52462818974a91f2064168914ea91b05b409b548b82e2164404081baa913474c41142d985b20e4aa43c569024a52162818520a9071cdc0f98678a903049ca3fc883111d51f639b86faa8f7025c0c35479813a061a8c4c7db03ea4622a3bc72b108951d609282eea8e7081c9185471874a0e3aa37c79b10410e3e16883bb071d51b6383941ea8d7117423f5469824a148aa33c7bf108151963e893fea8c71f1c420546183ea0ce2a2fc709104551760888148a8b71dbc368859ea6c30d449b054599086210436394578ece4722a2ac71b105d514e3df9416a8a301f4098544f8e3651361d8882ea897073c31f54498e6e1f642148670a88f1154362544590821b4c3b88380a8870e6c4c254418e56210a9b0c2c926c150fe1d193cca7cf1e944104ef5877e0e949f38ef5105d45fe3eb917ea87b0d5c3d78802a8771f044bb543981ea06eaa1bc7b7075e20baa1ac2d303ed50ce366837ea8630e74978542f8d9a4bbaa16c22f04cd50ae1178294a8531ee43cb5427853606a41ef5425845e1beaa11c59b0b99) (q (ReplayFast.packedGroup 6 0x4041738126adb700cc21281f6adb3020c042866b0d8553ce22794f2adaf183c0dd56d58c920c4ab69c1670a8e0522b68c04d2d9f2184b66c8db0681079645f81e4ad97021409956c9810201fc208803303bd5b1e0a781051d7e04ea94ec129253a15ea2a8c551022a0522b62c20506815b0e0b68130a2df02048b756c191fa48c40018418a9d30384a7456bf836246dc094517781f245dab5ec03f087248c2a72c44b29c95aee04980c49db30c04b13498b93163b640c98ee0ad732bdc57083b715b95ade3db87b503bd385e70b819f03263692b5ac5331c155ace825827d06655ac675d85fd1d915abe04e91e8a9830354a6056ad9c36180470c56a78de65a9ab55c6011d0137966f28e431cf60ba46f156a981aa372aa26c71b0efa5132b53c269298e099ab52c3512ca95a0e6ed81591c69597647c841a9a5f1a046974e9b85ca055c0934d1b829a03fc09d4d158c623454b2e84011a36345e33e8d169a2b1a2433f8d15080234d2653c62f0c6232966528ca90d02329a74cce991d3610dc75952c3ad064b0c72856a385d2525ab50c15d02aa37aab4fc6f32d2a1e443c9862f0efa015418991e9061a0c7c08d569da462221c094569b81ce5a6604a80ceacaf595c0d74e179c2e06446d756979cf6067c6d65695808a010413456898de61e4c31786350efa099c131922b2d115a4e06d9691811e02baa63c62f0c6a531ab47c16d0b315a3607280d71b955a2e22684109c8b39141865689861a077a722c333196705840848130995f32cc6574de59c8a37941718ddc9c8b0b941738e44ad0f0fb45405685892602f2b41c207040238fa74cc43f08763a62b40c1bd24c559feb3f819d03263762b3fcde5031e385ab3ec0db01c636daa78c88329e159ee24b8412acf3591c692566bacd636bc0cd8de4acd70674b35564d83565932b3bc02100da02f2b3ac2632ce70bfcb2a56719d66180475d566f84c60d2cb2a566d8efa20bab35c19f1b41395672a8e7503fa398a72ac20b04023952b1bc4472c6d59a66f586011bd1599e0b984470b315996449813c9baf379c2998dd6acc72d6476751e18dfe47825acc62f0c622d62b30c61b1059597e0b48136acbb18bc3188d3d1a6f34cc33e8d36acb704f493a857a950314b45405629821604d25acd62916b259663408689169d32ce33e8cb2acaf2294446813aa37f18d418981df010646fca6756558c5e18d47045653aca635c43448d76aca719fc3408d72aca300a405e40c1809a09c40604e2f8c7638bab27c14f02795936070931cac97013c0258e00ac9302f40148132ac8f18bc3188d210cfe347ab22c7850f221584256855eac873b3c75e87e71d092d66317863116b219fc5a8564186fe1b6c2d24eb98f0a1e4c75c563f8c5e18d410d81dea68f1c1c2009346ac7b3a7428d8ebcac7705ec2eb850b0b4158e63178633082124e649c8860ac6f18c43198543085558d694080aeac673af475a86011c7558c6246962f8896103ab16c2b504421d7293dc7850f2649ea915c043245558ae7288def05ce3a0ab14c62f0c622d865a98b610cfa2d6ab13c16b026d589622580f3091e13fab10c62f0c6201cc03886be91870edc46189849b7736ec0cd8decaa4b03cca9254e990c6588a465c8cb05414ff618982909d73051c19a4e098432077a22dcea51d7214cc70443fb8e0e0fec22d847ea457042c04b91e89ec718bc3188f5b810a020c35f4f59932e263c4af916928661d1a7a7c7230f7e476255dc7b927f929362248a4c80b7012c02d8f3290cb21942bd4a81887a17ec20c93af09b1294e43088db232d193e36f86e705290c9e18983078e2e454a02dc04d1e8a013c7ad805b063e3d3c19387b30f7229247af864f0892110c7b283071eb1193e3dc87b3009a3d140278f5b0ab23d645268f65060f1f9c3278a811e7a146c1838f309493059c2a5832d888e1652193c04d1e8a0c7c7a7805b009e3d6c8b88f31065a3d7c0b3854b088e165489187b10fee3d6418983271ec90cb68b88f31009a3d1418f8f4f00b6013c7ad8a490a363d64221832c949301347a28a4905ce3cf418986490f623d943f38a80865b45c4798805b009e3d6c89183ef0ab2191c1968f64949b0854915464f8fce18ec55d455987de1042196c05b009a3d1418f8f4f0fce2a04529851b05ce3d6479e864f08210c9e79e82e70c76293202dc04d1e8a013c7ad8dd500b6059c2a584470b2a014c1968327063e2004335931280b701347a2832900b60c7c7a7455388da131a02dc33b00b63cec0b1804d1e8a013c7ad8dd51ba60cb419391b9029201762a985590f2d016e0268f45009e3d6c6ea8dd300b6154c2ac94e880b73d7c7b1804d1e8a013c7ad805900b60174b10866b1eca0c7c7a787e7068e235cb11c8a9036558860268f45009e3d6c6ea8dd32c420ca4196831f23720522b10c08508560fd419694e88cdf19ac33787fe9ec7013c7ad86010bfa3d742568f62ac3f46aca74508184ea420233bc211043e19dab0ec2d12c371f6c199561985ae08f41c656178cb2086c8a955878f3a561ab0ac0f101f2128265ac0f71969584e07784a2a28715cc3df91430c095846074937cac1f119c2e085ba925f1e54497560d8df208f411f911a8b4f142c2d3560b87760f9ab04c76307ba201ab03d17b01121ae4403560588025692b01c46309ca) (ReplayFast.packedGroup 6 0x55caa553cf8bb64f3a988c81926214c4e02b9312afd701f4a764873886e21cabccc43d2fd54af622292bca7a31e949e84ebf820a3afaac8d2052b215dce3df9798aed30414bb9556b829e5da236cc0772ad50dde36c8376a6ef175c9bb53218f524c82976c08525d9451e3709146afff054cbff527380a649cabe1c34b2f855b760ab96dcb04b0364a54582381ba02cac10c0d901855b9e21d96e6a85318bca14550782a6541ab72c0d92dc95e8e23897a2ad4707ecb51562d8e2258b2a9dc1552a75536606994d8aa870884aa144c988661322ab3c2052acd54d622a9534aa370884a8d54db889e536a9bcc7c126f14e4e2f29392afdb11342ca574f84365d3a8d6c21b2fd90ea61d491aca9eb086ca7a42f584320bd2b8dc1612e355bbe30896eea9e7086ca7956ed889e5bb2b7ec44d2df9525e0fd9496ab0f1bfcac356a78dc25a9ab49c1912d2554de0b59536aa270d44a8955b78e1656daa41c7db290552ae06c94aaa94f0394a5353398bca4ce24c9c7c51325260e0a6898292fb1f144be427d842209f24b8c7d112e125860218960affb039cbfe581f82d253b202dc04900b515662218558a7bf1134b1c4a338f724f7a167c6e314650b3616782cca53b056494e542d855650b2c0ed24513362082c0dd16906f160660bd85a2b02f5ce433858158fae2132c09d24b06fd60468b28844b01f1b1c36694ccab9f0b241a595ceb01b1ab4c05c7b1255960262498760b00f11542cc418b843a062ac02c21f0d8960060b59800af071034bc18410b00711442ca574f889e5d3a439c0df08f2101c43980b4b0033b64b8457ff8a66041409e57fd812a5fee39f80ceaff31cfc9be57f78096054c43157f58f62194a435c0d910de21ac47888750832004406257f38dca131abf8c5830ab95fbe39f84c4a97b113ca5e57ed8c96077abf5c5fb09b15fa60af8862afcf1c443af57e581d64df2894d12909b15f8e01582812de55f8637786f909954af621492bcafbf4a04bc257dd81e6124ca70577782da5ddc09857db8dbe1bbc13157d987e21032bebc7cf0ac945de10f9176afab029405186faafa711d4b9c57d181ee13fa95ec75925790b361668034af9f1cc4231870f0df55f3688d818100695f2e384845d08f549ce0b19272af931c3c23192e92f8f09ecbe2c0eb0141478e8f1874aaf870b24ae653598f5e4d62be0c77f0f0e200a4c6c55d0f9e26342ad562381aa588aa68d4a9020a5342a93c875111a030c006813a852f0204a93428f852e1bbc14757bf8c5a1c844b157bd8d3e543abddc77f106946b68d687b70dce20d2327c22f0552193c13357b99352210abdbc3c106655ed63d395f2af671a8c40357b18e3a1272bd7c3c325695eb63ee8560af574f64251449f893e128c38a8558af370b441dd979aaf5318cc317808508215e9e3c38332af4b0d2c8d457a3805a00c428981850b795e863c08332af3f0e641bd579d8e1e087c3ac911f09395e6e1ab8332af331e6caf957978e5a19c2bcac7870efe1ffa44cc17f11322202b8ec43707da5c72a7ec14d29f95e4e2ab8148921b2434b835791a46224a42bf578f89864a3cb9c84630e6e131abc6c40d2e720fc426041e783ce2402bc5d72b02755e2616a811aaf0f5be421554ff823253fabc2c08d01a602c2bc1c7150ca55e0612486fa802b00540eb577f87da5cc2bbec43b24615dee0de81e2aef300fc21b9230aeef008c00d816d08a20222bbac44701115dce01c80e3029e012cbad57718fea1fec8d7576f809e4a62bb6c41f2ed7240c03453efa7de52a2b42c0f32d095da60c781b0aecf111c0b885430c261642bb2c86f016211d4206529b832a023c06f929b2e695d8e3aa86c4ad8b0b9cb6257618c325d7e0b88598aebb1154ba8575ba46209ae449813a84c30984373826aaeb304f4babd52f08395d5601894e6aea7063cb63575182e25b82ac8c02f03ee0b54ac8574f8c961b02ba6c5ad0b995d2e73381b2ae930654b995747889e1042ba2c44908555d0e18381deae8303bcb9fc49701795cf60b987fd08aa1652b9dc0ef017946de09391b7035d50a61649428ae730fbc221840cae6f11342c8573581be11e40585733811e02c2b89c7d50bea213a486c90f121a23c494097132e6310c420c4ebf829e3afc09e572f84420222b96c151041a04ec1a3972b91b62252b94c6e509955c9e04680d301855c96385875cae47558c0a4522f835e48bc1a3432b864a0cac3cb5721914e06d2b8fc09501ce02f2b8ec53508315c6e0848148ae33086c8c95717814a0612b8aca29144a0222b89c01101615c4604b9130ae1f042cb615515809e5452b86c01b00460222b85c019004202228d3d1a702615c268d78130ae0f10c426c54f1a50253c2b82c07d01021662b81c3f1081d5c0600680b0adff04cc8d3d1a7235d5bf624b840cadf71f3c3e6842a85eb0bd40ef430184421b0217bc13305ee0c043cb56f98e6e19cab7bc2fb26e554e60aa9538adeb0bec8ca56f38132026c37d56f18a8e5b8aa5fc0ff297d5bbe22881670a8e1642b76c64b081d539e22794e6add709d406256e9915206bab4ec03b2d395b9e1f6865d08355b96046847901655b8e0b3945cadc301040778088adbf12ac25b86fa91f710bc1f68419080623cc47d53338bea4ccaa85c3b32a150a1638592be84f709ec14286faadbb)))) (q (q (ReplayFast.packedGroup 6 0x2e440928aeaa9a70b4ca695957a89a1c6c40b822f313d655686c90e10fce42daca9c44b098165462e9913cb29b205c28687dd3299653e0228043062165363db94fab29717cc4275949a6ce2102c0bc72d302d47d68fa923ab28f3d3c035989cb28b1a74a2458178d3a605c8a95943858e0b1442988af03a9569e38384010e1a204c39982ab284a08bc22c950d04ce073c05495a7283d650649a923aa38310048e0593f9f8a443428d90f6b27b40840c78fc4b277171441a593992ee47fca0559378e6213943af59358bba4e9ac99c72b23b14ace3ed92b2b2631c8c380939aab07560c4c7592f96964f0c5a3592d902e1ccc2aa592b91c6268cade581db03a26128e3c733238d64a686c90d10a363ec2c93c08d01a602cac19c733306564962268598b2470514c0358b18abe15743c687910a22143c02b98b0b243205439e91c6b23f060c0c091e8b23b17c442752a58be64a92c8dd0c52c4e3f12c8cd05b1f8a066c793533f8f6e4cfa8e6c5f1239963be27298eeb22f0e2437d59158fbe158c1b585cd17d606245758bdd02f615ac80c59138d3a1d7ac58d8b10df5644638784e530f5643e272990d88c612828d4c1392351642e67393c319c564260f098c6a3530cec8d4548181fe0534a405641a3fe2384b204eef83423bbac83c95d318d64160bd9862b097612cc4d588fb00e1154c4754b18f8652c492754258e365134a125903889a1052c80c5730f3e627434498fd12a21dbc4c387e8b1ff011c0228658b1fb1e7c2009345313963ee07480a0a643141499058898a066222c7cc1c504c963de23384a2b1eb051c288811aa87718b4a1d58f3b1b61472c78c9190f4a202c31592eb080225dc3f0851cb1df118c398870f09824ba42ac98ef09414c463ee9310b1df02e405d80cea383263c910986f0a0a265448c8997120e4704a35540d8e165032c76c6f10f2d63ae0bd85a4b1d31cdc33858e78f4a202c3e4c5030f91639623685baab27160c3e794ba83e307c4ac958e38c761012abec77f2af9638621f8862b1bf049452b58dd8e7e131ac6dc67b07f2454ac6cc1570a41635e3f485172b0d63560c78520b1a719eca8758d180aa015c33c58cf8df20992c39c72130e5633652484c0b1970fe432a58c9838a07dac63c7210d021f0433058c58e2e1952c61d2870361630638a9152b17f04040935481a90204eac5ec03b007e148ac5dc90f11ea1012c5cc6810f821faac5bc5e11182242a3e4c62d0f9162d603e9650917f46bc09a4855917e2152c20c2d3308162ce23685e50b7562c611d8237006962bea7f8184a6874d0c32058ad88021ea4315845d0e06254448386dd25d61d0c23d58ab823a1482ad1d5a328d562a62868796b14f178caef58a5a44261ba927c79f249d628e2d286db06f961763cf985ca803140ca0058a18db60dfac4fc73f08da1beac4ec4012b0d626e0fa8330b13305ecc37584baa1e612c88c5897921e5c1ac4ac73f0981493e3e1924eb127038c75f5891810a623e04186c4b11b4d0c291558bab161d1ac09d81330dd4fee0bd8bf6a383065429147c98f9225da13bd1c112be09dc3a481e127f5622e0f0833b066144b60f0833b225962262b58520b10f113420658858bda213ac41c6e50df209a2c38c46330e16206022804104c161fe0168031030961f6227840cb0f7118c25158799f5a3c640cd903cb0ef068481e587582d653b27f8c1971fe10e9e11982cb074e0e4ac39c6810e9161c627184c69b3b36746c5cd8b0cfe365224cc6891b31122624484990df5619e3d4840130ce61be282986ca6372544483931aab131bfcac4586d88ba1692c35d6f3017961a6ae18186ab1f563c04b8268b0cf56ac32058658dbe1bb424e43f187e2104ac31c7a90dfe1a24282840108ba18f4ad585a4b0c31f34339512f878e44ba8f9c02d23e5617e034891309b161763e1856b0fd9616e02b84270069616610981f6b0af1cfc148585582ce0522aadc1f52ab551863ed9460b0a71a046c458518a0a1692c27c2672e3e50aab0bd6170d86454ab06c59502ce05cc1975207a40e07da9c2c1f7065d44b63e087210d0219849c287ea925f203c28289748ca7194c8968658872b58344978394a71f3fcc28585dd271e2682c26c7b7289d512e344879d0dfe55fc7a7829b134a512c131584b8442112436258498572611e3888760b08b05940a4584383ea1f6ca8783310cf60cec3f555938e720a44ac98672b08308dc0f781ccb07f1c143d1863eb07b11cc01a56bd8a2611c42db51df8e3a129227bc46723bd13ce27b84f284f355fc7a7829d053e2694b5e91c1009a012413c56bd9e9e26944a895871346253cabf86890f7e60e43f4815f2d7a23648cb583b8e62179426358318466098aaa6d8312a9960e634494b9a9723d3aabfc7230dfe3d3c344957eb06f332c59b817b1a5560d63e5884ca47b1ce4a8781f50cf648f2c0dc98f0da6606a89bc233226d60ce11787110df5251e388846d128d570e28695c2b06300ac0178186b05f20343958227076e1b74472893307021dd42d255bbab761d22c16c02b0462563ac15d4991e9d4e6e9cd91d8a51b13ec9465829aaf248fca21582786760f82697c6891a5d52fe0a694bea4cb1a1493255718d6e55c2b5fc1552d7d243606f890c85ef05ac17b56898dc25a22b60c04f2d815a7e370969eaa97) (q (ReplayFast.packedGroup 6 0x1bfc162879f05921edc1a583af061a0c2c8fc8cb3039e3d3c31f83b512962544722832f123e261c3ed81e1249e47bc6a34b2597d62c9467487d725492c9659283c318052c96613881104f22344ad386890c6e18ac3a082c50fbe2cfca58812507320b0ca258d4b07622c92a25c79f289552c63ef8563192e328c2b5911124921aea59fc8110f3e2c2459f82c32897140ca584c2784f22344ad386890dfe0b143cf82c90f6e0d2c1d7830d061632cc0e7863f1296254448f8987184e0f0c9278d4a984f0d2cbd2832f0fae1f6c0e2820f321607da13cc95517d60b14c259959058a2facad3984b304e23443cf8aeb184e0ed47a7998b0e360ec413c4c278c6e612c3df86890e821f7c38d83b1184e0e6416194cd18c22de2613d84b172109e6391944b044a08bc13c8c26b1d318c435d8eceb1b7171424e582797d6609c601588d8a8e0ccac25d44d3299569ead38bf8b04f1f741e1991cab4f47441624e898fb663a26bbc0972e75358e4a789190f3e1494c6d87e89a930eec9e04d07875e45f2630d95f055208bc35d82631f5e0c4cb139171065d2c961e192490d763ebcb13965f07c52346cc78d6317d623444aad5d1174d23463df880d058a1e7c38d83b111a22d244aa8c9f024a0e641618e890fba20bc3c08b25299a3182592c6370fbe0f04c2582a907ca35dc35d965f0cfe3eba4aac3b1289a0b243db834b2a165f0cca6830d0b8a073c6a4811d1a0e51b428184013119234616283b1289a1c6c3df880d0c56204c3cf82b9246a64b4a1b877f0b8a655c59288d10732321c6138707283e0edc39582271296258c8908459108a175439890910b7e1bec3ae94e1046253d44bd48d18f3e1efc162871b07620ae4a1b992d0b8a48d43bf9957164a569c0928bbb05860ae43df879f283e255449f88d105de0cec1f083b53255569e406862b190e309c383941f076e1cac113894b224245a44b1884506fa11642ea81770b7d2c96406862b16122c9457e82c3283e0edc113894b22d2219c1c0850302ee44e459f50e58e3264ea77ac72d0fb6658a6b1d98f058a358c87295a71afe3bd467255a7af5e33a6ae88ce8a1cb0b143cf90e52f5e0ec4386943719460b0c5a68399024a64b42e28d0b0572569ca0f8c6512962554113916911a20de417783b5304d25961588964b31f0b141d8998ea1cb35fc1e190e49ac7358cbd78d60b3270b0c3df94ccb323063c7e054cd876e1cac11394ccb31f2fe416287b5246a2ff2cc6d7d503093a263ef8d490ac615ac744879f0a0615ac4339266b3171a2437f87bf0f3e26944d1997512a2253c16ec63f05ba1faacc4c8ff11b1661e4bb89310b3d65d6344862b0f7e20343cf89a5134625444a798d712ed65b637c8294b25f051c01a541f8e0e507c97581cf0cf65f6c3ae592d8e1a20cac8ac2c906960cc2c85c1e103ea631c6bd58cbb11662e2a06c91931a94a7ebe284c48d3b1a743ae50e58fae43928b9c7d70e762132872cc03256a2ff2671c505024a1e7c161817b07321f942d286db0daa45cc1bf4373a53e268a162cc01058a0eec1b94b478dde099a1b9c2c5076a64543cf8c0307822de45758ba70e56089c1ce899d32c90b163cf98cb058a4f045ee85030ad62bac5c8995932f64fe2162d97532da1e7ccc385030ad643941628373163631fc9fc88d5824a65ea1b9c79f076e0dcc9a09965164a2c2457e839b2af24bc43808b47169218bcc9643738ad6140c3cf89951232656429042c5b30e65d4162990b05b615ac28187bf0f3e265c4ca895d123224844a7851d0a42617492783f90876055c33d820d0682234c47c888d1a3614ec1f696e70836631ccbc8ce5281a338a162d0e5330e65d43cf82c532ca573cc9742c585b615ac28187bf10161e7c4cb899512ba2464490894f30ba493c10698bd0a3a148421d81570682234c46a88f9111a23cc68d85390a7620ec02783ed2dce106ccbc862d31ce10141b982c7058a1c24429845f0db943963ef99870ad6632c8725987b1962f72cc2c71104c9660e0f78330b3031e54a6984710b7d65ee4ca89190a4152cea5991c8a1cb158c872590bab9e642ac65d5d1319565ae20483f6867f1e7c2bc833f0fd9632ecb687dd0a1a65d43df879f32d62bac5d38b9132f60e749fc812505860edc4cb899516f2257448c88cf129e0bc417781cf31960b4c16a85ef140a2804c1e85d308ce16fc0c28097014665fe38e997d85520992c1ed6bd307a16dac65c33b0f7e1e7cc21833117f60784cbc8993318e2fe433d87e717fa149438598cab2f72bac5d38b91073a4fe4161898f224245a4ade596b8a1a205c3cf87dd174e1efc164834b28520cc45fc81e12786265c4ca898f12ba253c890997917f6610ccb559798cfe264a9cfd449273e5772cbbc20d2a9565d6c8a8c02b2e71c4413359718bba2f72cb6d5d132d965be3938662b2db17345d3818917d62bac0bd9020a7ab47fc42c93d530a165ae5bc9969876e64cac8ad5d1322948263eb9208b22b0f0cc8a59678586089c1bf59158fae652cc8a4d718d1235c2529c20914a51f96161879f126224dc49a8919119e491429082ef06fe1f9436b8776b22b2e9cb899914b2cb0e7441059638f8615ac2818921129e14dc9d2924eb03b0e6cc0e596185864fccabc595f845e0aa4aad595da38a5082cadc1012a955ebe3eb97aeb2b3) (ReplayFast.packedGroup 6 0x34d638098c72bc64722698c7b70f72302a29cc7990ef224844a7853923521fb24b7c5dd302225ba529c0e514a534be6988d3d0cfe34d2677cd2f1a6d3306340867d1b1d24e6677932119811a6649c8698a86f160ca1b5a0985c2681e2689166b40b48ecad5946ca7731e942b987bf2771680e2f699f8a6af02749ab5a01898267fe223842ab3fb02740c2533b857265ca996c7090ede1d9c99d932cb3f70f0c8b959f987865442b97c4532e5d67de2ed99f58f8e4892cf9c7d1100967c61ab87d1100567be1d89234b3db17649d359eb8b9a1272cf4c84326c62682cf3c4210985321e3cf8701190e493acf2d24f29323fcab40c1fb2d01678e04680c4b3c31ebc41656bb8ff615043cb556b81aa55ac94396bab3bf42bc7d1851b214946660b49198b3bb221c09559dba5d61004ad159d988c6139424e59d78bae15ac4c0898923fe245c42d9421285e063c30259d5b07e4a549e159d38e1e671a685c2b51a1563a631798e8a38f20648e359658f4a6592c71c43b31c5155640b8554b0ef066cc3b589f902e627ac1dc4ed307521ae218886aaf330364bcc596f81b2031aafac5d92be91b6603786d8b2271c2cc894c61875a3182cafc3c132bd51b63d4946cb21f1f14cb755938bc6564aaa1c70f321d4bae3d492eaaa370144aa1543d88aa546aa1bc7d128790bd638694368393072417a59d1a326022402884c2a3f31e748fc53cb8f424f2ab68c03d2da1673e03f86c4b39b454406259cb97b6639c5f759c985620f82668c50519a24bbc36486cb12ee24c48924d7b88ce1c642e28d7ab38f13d43b059c58e6e154abcec70f0eb65e743b059c38d9255e2ce0c19b29b166e6cdc93c2b1ff1c4cc7f59bf9832309c60555858cfe2cfcac2931eb37319fccdc59bd8bc61434236913d2bba185c9df55b98e421a04adc59bb8e421d1acdcd37b263d63ce38987b50ae61e7c48c894f31e566de1fc867b26b566d66098681183156e6adc931e911723dc4458126b1e763cc98f54d581fe5352cd9c22706f166563ec99949a5734ac2ec8d2c9adb35f42ec8d6cb3630aacbf359af87de103acd6c731098966ae26887030e9566a63918746b34f51245ef59a5902e18c439c8554b2271cb4c8959a38e121c1459354b3930225fc42c91212965506e398941aacb7054cb2d579f82f65e7acd0c4f53091667e23685e50b7d24ae408872b044e1b7245cc92b117157663ce95d8b33b03849195425902650929b3d367108954d61109534b09f08bcc27599b8bd2187aa64c71105720984bed826329926122a15c73f28556666117873305560a42128c4f504a161b60bd986cb32f2234b2759958852159295bc7310e1e4adacc7cfb11f26064c0cf8f8129c23baacacc3991735653637286ed0eb964ee1cc8c2a84a31c3c4b242418482094437d593983323c2ac95c4f50ec56476a248b7ca81f17a4a07590ba8922eaac6dc6f70529102638a91f7081200d2c6bc4170a756226340897c8813102424e437190b24f541b88820b0971c642e28832b04f174c2db5817b01e4e6a8acc50512e944fe1d787b7286e456489f576b823a0c22a12c73f284959068b48984ac5b05ec5f54d7b9af620b2adfd1d327850bbe092839905dd502e011940aab071c443ae469d8e5a1a724bac9750d921b3cac191c8984f1e7c2008c26ab4f1c6c4194c518e02202c3cf91c9278a265c4ca8951129e3142ac6c231235952c6c2d8678a85f1e7cc44540b80de04ca8d2c21d2349455e16583110216455a9e2c62b27e64f0a9b5c42307ed46ce0b781baa2cb16642b04c618552318280dc17b0b4135fe23385c521ca35ee3bf85b69a975dacb984d47b2ea3d3a685c2192fb658b2674c70d0f6a605a668c995131e25dc910940a992f14342df8c97236507c611b81f091d323a41c04ca391c22164a178378992f119c2e94c87a78a260234ec70b0d393186117958c98a31e7c34498d6984f1a24adf9586967f1e7c9b54975901625d44bb89a1132a52ca3f2c6810cbd0b863df922484f3574413c8ba6858b25bc8b28ff284f309e4407859b0fbe0dac17082c50ac62bac0bd8b3f07861f9259fc27915d605ec3ef82c50ac60b841b5880f0b3645cc3f2c7e50f7e338c64b856b0bba06242fb901a8fcb203c6a58ca30f86338a162c2e104f2203c57582c507861f92162c2e104f2203c57582c50fcb1f943df8ce317210b1613c8aeb02f60dac2cd87df2f5e0b14924863703121aec5fe868920491f960bd8505101e328c161839919c659043f287c112d662642d085a51af6342c2ea86cb08b21b44a2493bf2c0619ec26687471afd0b1613c8aeb02f61f741708505058a213c2ea85a117f245f41cb8b910fcb05ec282880f024a1f92592c2b91469259e407883d134664e44d048d182d206ea170d84d058909e646895a704f22c9459f8c270e46203434486ff0c561e7c281856b249e512c4c3898112a2257c48b989d2b0e18fc3a4874707fe070407284d9121e22cc4b382e10a41309eae88cd0967f309c4688b250e46203413c95a717d60b146288c97167e662c1da8f4e98a31a2437f862b249e512c4c382c312a2257cc4e95870e8e321c1fc84cd0e32119cc6d4b3fab4e18ac468868904f22c946138b3f0f7e18dc3a082c50fbe325c161812507325334628871b07623182613c8d1164a1efc13c95a70d12))) (q (ReplayFast.packedGroup 6 0x11b43dc87b30efe1de42f78429277e57742289394860b1ecc60b8aff0f6622e418285d917fd0c1662d837119da4f0c4cb87b311722ffc4af89510c0e316c57f88b906e21c8c9b189a110860ed4382892d06e24f0c4ca89190a0a166c3db82db0f321de41a597a5060a53143468c7519ba173465990c520b63f1430098d532b533760b1943898eb1734858430586e21c142cd87b70f320a6c3a283e107ce18f418281a90b9a3f1428d92408c0f2bfc62d872326c6268442183b512860dc4382874b0c0e0a6c0d48cdc98cf1f1cc9a48b98f66319c63a88b91b271ecc6c7cd49175d34c639b87b90f661dfc3bc85e92bba10a42c0939498eb2bfc3d987270e461cac6c9888b18e922e667683710bf22bfc3d982db0f324f0c4c791211fe634c45e188b9182d34c61b893c3131e45a4910899712ba1ecc579850515fe0dc43d9877902f60e74a1098a310720ed4c8a81e1182e2f948f7940f182133b63d98bd4997b1c8c4214aff98b62bfc3d98779182e4ca45ff8cbd254a2fca65ec3c306e21c143d98bd52aea266442d898f2442265448c850505b61e643bc884f2e2617545f294210ad24ddc8aa98d50a42135c2304c678f6e307262dc7b70f66307261fc7b3182d30ce9e183709173265448c899712a214144058401315a51b497585230a3a06fc346868b02b2075445c857e9687060c0f997cc963b6574aba4aff8f66307a46ed2eb252a4bba34bc67d337513de4cb93c288c304040aa91b6880b1d1c1fc84cd33d50dc63d987b906e230221efc995129e265c4ae87c10f321e043bc866131161faa1b8c7b9179e1ee41ef8d31080a1efc1b8827908c21c04aba8995129e263c89092250baa67dc57f446188c210143df8d3106e209e4cf683df0f721df434b872d11ba4e246c78c5b187e13dc61948dd88c21ee446e8b7a927b08342b98603087e4ad246ec4050f7e0dc413c8995129e4c7c33d950f07bd1a5e3df99ed18ce359c34b8995129e634c98f4697a71266946874461880a1cac1b882790ae634c43df83df0cb60b6c3cc8461277220f49d689a31342180c4a78859263e1fb4aba820d087e056c3808697068224f446e4461880a34c41b8827907be1ee42ea85db163a260442c93892aea1c042304b1d86e209e420285db0baa1efc1ef87b915ff2c745ef437195fe0dc44c79121080a1efc3dc872b23b20edc6a48ba8963b1e643bf939e95ff1ee46c78b7a870311b42df43719b1e10143df8d3107be1ee43cc8cbd27b60e041b8996523921c046764371963a2bfc5a1872b076e0dc48ac43819a621ee43cc93c1074e0ed40bb871d23921b1c38091d913424f541c08d66a7b74e245de4cbd9a921ee469884051b1e4e2465e877f341532f665e8b27133a30fa17ec3c7225e0bf46b44d8f87be222e1a587d3878235a2202da0f07be1f4c20282790bda683a202c88b080a363c69883df341e1ee45d48bed0baa1cd43bc85f117be658c4ca996515d94ae63809574a4ef119c2df488bb41e1f4c1ef481d8942174a202da0f07be10143e9446197be2ef4b018c06880b14142b98d3105b61e642ea95fb08c226544c7891924421484202818f284111863dc8d31341e55d438097af180d10162829363103a508491d859f1286265423086031232147429084370202055444584049b1f4f6cd0743818e5a0ae4ce342c78ae626544c78919129e45a41c087750ee20b1c290931f32ee1fb26c4d86f238a4e226b4c7810ef2626a6b2d461149244624cec72b044e0edc1ce899d32c933ae2768762969f013c026990e92eb00ec01f852487bf57441ef8d8f1a621ee44ba8d8919d61efc39583b723b2268442c9965169d33761a583e692eb25d43dc8ba892eb1ee44ba83df181925d66c787c112ea49dc69887b90f321dfc1db9211134626844a7885927126594d0882790ae64c7caba93e71a6e1fb437e839706760f8495c82b91a1d25d61ef8d8f1a621ee44ba8d691aca33741db921113422d0c42c996492eb1ee45d487990f7234c46c783df12ea30341db99a092eb14146c48ceb0f7e1cac1db897506e30dc48ec527787be1ee460695a104f234c41da8d8f0f721e643df872b23b252cc4d0931f10b219ec9f595750dfa1c04d0999652572343c3989276a57319ec95c8b50b42732f4676cb2519d956861da83df1a621ee43bf95a1342633c45d59211134221649c49a0b1979684e3dc8c0507be1ee460695a1076a34c43dc877f2422268442c938932ca6846d058b26ab430ed41ef8d310f721e64ad08bed076a301460699a18f824564908837186e22682ad0ccf117564854380870919da32f439899a087bf0f7c13c877926514ad6302860302b6038cb6743dfab424ad42b98d310f721de41ef83c32f5e68444cc885b0c0a17544275a11b2ca2d421efc1a91b1e09b43bc83c3322a5e941a583ad07be0acc0fb81c519660c22ad0c5731a621ee43cc8d3718094ad62b98d310f721e646028d3717521ee43bc83bf256a301a9bdd37b27111cbe39795a0b41f1ee46065387b3321c4415581eb0eba1d8422986c09b1f4e1c1e08d8eb41b26849085a0b8bca4caac08c5c12299363e6c793871a621ee43cc8779322a0d2c0f08d35180e0ac41d683e0abc70784c8a53878f722dea619cc3332ca2bfa8d4c7c1270e264a6c7c7b9180934f62a385629a6f1f0438086812bd9) (q (ReplayFast.packedGroup 6 0x1cc4c2456cd981e34c45f14949860a0ef40bc93db0bb209e42ee85d506e21ecc3db82db0f321e043bc83c11116645494597a503de25246098a0d17c2051c9e19217132e2654c15895112be253ca428c0e92931de41e0991503d60784bd2878125160dc41de830532f225644a48b3f10b205e42ec82790bba17543db87990efe1de4a568567278628745e28be70e7e61c40a2855b0196108404453db860a0dc4b6695bf16ee0f044458bef0cfe1c9c9ed57cd8efe5f34698582b8e7e094427698cd236d5f362768d92ad9b0ef46a495bf174a267457455bf8f6e2fd2ad1c1e129594f462009389272e4f42ad0d82b2bb152b633f91a8a9334e3c1a054858e0a1efc39186892862561c3a487472bb260fc3f583ff040603942bc84d933120d02a18d89d283f4a549c453eb8272635a505c7bf2b7e47621dec3bd16e60c143df872b27d647641db8a0aa7d72774adf8370877b1edc5eb83bd0782222c182837117a22e8433f872715ca0f7ca1853db87be4f0a9ced1ed2422105c4d1855b129e4e729eacbcb0bba2f229d6c73109814ea63be877b2a4106b60d681a2a71f1a44102983ea2bf5b3444a4ceba4424ea2035c06b167d30c62b9827894a711749c742fd978a2cfc609417985fa05e43db95d1176114e6adf923885fb05e417e85392ba22eaa29cc30506e21c143df87990a720ed4a0b481f8846130229cd239143e268a17ec88b14a6574418283710e0a05e417e881f04f21efc3cc93c3282e26544c783b50a72448441e872b337a30ba529c81f060a1efc9d3817906e24f0c4c79121107a1cacae88c30943f253c4ad830506e21e043bc997931164de20bcc30505fa207c13c87bf06e21edc3bc8179143e2e0c1e0888b322a304c0f0867f0e4e19844ac895b1292268c59f82e1178a094460c4a1f82f2294c18282fd103e09e43df83710e0a4bc4bb98997132a263c393872312a2448442083b5129e0c141b887b90f660b6c3cc8779322a5e9429c8cb3143e4ebc4458c0f056233aa50fc7050cf62934c1f87eb0fd218f410285770af20ff428d834111a623e420c8fbc8a47042c0c2417986e20c1452987bf076e1cac42289a110b24bc411388e106f21dd41be8177134624644d2895105fa207c13c87b705b61e643bf8a1b143e2bd48af8bf530222f1420092eb0a461a440bc538788da60ea8f0c34b07d1294e3db8371060a207c8f093ad0f7e0b6c3cc8a1b143e4e1c5298c18a70f47843db830506e2207c9d6938717064f545928bc4a7ab0c143df872b108a26944a8881f06e21e648c153878f721ecc44583c10e664e1a9d6c397076a0edc1b68b83275a30641a599c8a3c30e5c182836b05fa207c13c883706e20e748f083b506da4eb457896b90e220ae43998251309d478618287bf06e21c143cc941694a72764abf983923c215dc2bc8a528a730c142b585030a714eb6cba82e0903f1e641b883050f7e277450593ad0e0a57cc40f872716e6657c5e853ad873a2b92505cd49174127763db8bd693b31efc17094992bb124f6a878c5685fb0c143df87b713b2277441e82fd0d8e2ec449e8ba093bb0dc43db89a31342269c42c885b13ba316c50542fd93b20c143df87b7247220f4363872b05fa4eb449ec93d2ae94ebec8e8b74a75b2ec41de8b8293bb4f0c5eb42fd97a20bf45b949d9860a1efc4ee89a31342269c42c885b06e2282c38289d89417253c18283710f6e0b6c3cc8bd71436287c2b9931f0fda1a3c34892b493bb0c143df87b7247220f439589dd1826222c5c149dd860a1efc41e86c7127a2766aba958115c924f618287bf107a1cac16d8799132a26644a7885b1416222c4ec8b7313ba24f2505c99910b626544a792390f7e2f445058a0f127b15cc98f893d0fd94e7e0bd85d90b254dde3e38b4099db474c42140a985720eb4bf3897b099a02a42404c5b8e0a55d2496c569290913de1db8842860b13dc592830489ef33b41b88c5b125a13da952c18929c208cc13352418b7e183c2de51b78ba2187a496c92d0f320dc4182895123071c4415c83ad283d456607894e0a2ab11642df4d93885266549df9483028e485a1fdc84310821b4ca56417992a251b44838179032a0fecca14cdd873a460a63ac6c10ec51a662818698987f1414200852295ff1c44bed87608d3315a428e447f88ba14143838401101a18acd02923b264224cc4988951120e1b7448c92eb08fe11ec3938523040e10fc06f81590d311a3620095a328d919c645a88d8860b1ecc5ea83050f662fcc34685d50efe19c499587b315fe2ffa5a1d77f275e5c1a57fcaff187e1c8c1b88c5b0d1a175433884672786265c4af895d0e0a1ecc3cc85db17ca181c608867d0f8a48548f794c50e8e25f413784cd082e62545c04a9b8cfa3042338c68d0baa1edc3bf867108da609a338c37118b64f0c4cb89510ce266f461f87b3182219f4975892c8ce31ecc60b8c5b0d1a175457f83710f661dfc3bc892d2712265c4a892eb0cf619f463a8d5308da1cdc33986710b7e10945a08a9b2a1e315254dca9b153a26745a18cd698eb316c9c4898f22422bfc39187b30f8e476463a83b71b1d31d63d9837118b64e244cb895125d619f433d8c112a1e2e02496c7b317851a363468c5a91730d2c1f0468d86e24f0c57f8c3f0e46263c89088432472364c3d983b71822222c5c046078e6e) (ReplayFast.packedGroup 6 0x60fc1828995129e257c40580a905b61fa43f58517271e4f140e08ad111163164a624c73aef22364a4c4c598fd215e4513874701ca00f49314ad1877a3462445c3bd132e25441b881070f3225241828995129e1fa46188567058e60fc0e7924f1a321c941de80a915a2355c4458c5895a31c9438f80a90efe1de469884630bd2138c5688acd18e61304263855f3082108c066992e9a3302a460d4949877a02a44a48721183525263cc8371060a26544a78107132e254438287c10c7a1fa42bc83ff12be0ef405489490e8e306a4a4c3050f82041c4cb895d0cc226544a7879906e225449bc938f307e02a416d96d101ca531460d42c786e21c140838799132e254431e83ff307e26544a7895f12ba19cc1de80a9060a0b6c68e82c71a321f0439091ef26f21fa43a4874703f615e407296d08d231f04cdc43bd877a1a4408380a906e24f0c4cb895125d62f1a348c0a90f6e3084182869123820fe469f8c3104f20dc48c186f90e1e041c05487990efe1c146b59575132a263c4cc894f22d2216c98f877112920e5c37c8225099a180c2ea85bf02ee0e241bf8bb2a383041c1b88799077a1c14a5795748d2302a43488bf6929312744a484a08d2347048c186f90dde4ea4272870f0f721df43bd86910ec2156494f51c18f7247042ea93a931dd470627291830df21c3c08380a9060a0dc43cc877d0ef60ef43828d6b27864d8c4cb898112a2493c31e83f90942558497485e917d1460e3be877b2f9d365e3e095e69ad730c413c87052aea265c4ca89511232253cc1f931f0fe2073c3b7833b2ed6148269fc70f09ea34ee23385c109392526377870f04a66022348d54304a628d2339d41f25d5041e18283710d1202a408383bd0ce6347433f8d971a7e19ec5058948820f0dc43398799060a02a41de8d6b0d220b1c16d8bd90e0a141420093891b12265c4ca91c112a2241c48c98f12f9651ac61f851d020e037c0478159024e221c565c871015d1a46348867f0d1e0b6c68c8acf159634ec20085050e0a4e246c48997132a47044a88907123263c4be5946b187e147408380df02b24c626b5c67306e20ef4182867f01521edc8c18d191ad634ecc1c8c3127a265446ab51839ab60ef433982c706e219ec0548305141651245f44d5b81522f624bac6f909392526a248d5a923f429431d90668ce70c141b880a90cfe305433980a9060a0dc43448c1a8ce719ec339483ba0ae067c79246738e1e1394ada4607899a4cc21dec7b701523082163c0a92bae2f1a003c57318b6265448c89751332216c4a7899712a21c1498f863d307e1fc43b783ff040a148495a80072a950a363df95a080d701ac90841798cfe25f2054c3710ce61c1414682c7077a0c14ae8888b10760edc0bc8b9f08024e24a18899701522eb20bcc949077a05e42ea83050f721dfc99582790bb62e8cc778606907719cc0bc82c712920ef42ea830506e21ee43bf883b16e24cac13c85db31de181c5ba483b8e0a10049c49431132e2dfc054c951120e1cb4a3692eb039e19ec0544673851a0b1c3db95d111160f7e5d883b717050a3614682c7129205e42ea87b30efe66f4a24999532465772146c2c712920ef40bc85d5060a1efc1b887b90f6e1e643bf877d0ef61de41ef8be710762edc995846704f230c4a598737263e576433d8be30ce663bc14692e890771edc1ef8be7058e196c1de83050f7e0dc49c48997131e254489092eb23b219ec395888b275d0f7e1638949077a05e42ea83050f7e0dc43dc87b70f321dfc2b585db04f24cac1ef8bc5278652cc4c7924f2bb2448433d8bc123b213b4395876305622dc21efc5db04f215ac3df93d1337e1cb417ec4ed30910b1e4a483bd02f20c141b887b70efe0b1c1ef85d50f7e20ec33f9211134a268c4a8894f167e493c98f82fd176d20ee2ea918318250f7e16383bd060a1edc1da83df17ce15ac48f43df8efe0dc418281790baa0ef44a482c710760ed43bc991503c20f7c8c1cbe10ad6176c9e8827926562efa1efc949077a05e42ea830506e21e643bf867f295a0f7c618856b27124cac5db4a1f872e4bc217ed32b04f10b1e4a483bd060a1efc1b8877d0ef611b417e827918620b1c1da891f278666e44ca894f1a9257645d58c0f076e60cc5be491f860a0dc43db87990ef2304cad19914858f0c141de82fd04f2252489c817702f217541b887b7123e0c141de87bf06e20b6c3cc8705278648544c7912122d235248ec8bab0da60df41ce82c685fb25241de81790baa0c141b887990efe4cac17e8a1f0e0a4f0c90a8997177e2544a189183181d287e17e81790baa0c141b887b7123f304c33f939c85fb05e42ea89490efe4cac1de830506e21edc3bc83b5143e304c17e99151296078448f9978943f1de43c083b5251605e44a493930baa1dfc99583bd060a0dc49e18997132a254450f8a0d177e5e94a1892eb028a303c33d84ed0ec94e763df87990efe1de49ce4a0b8ad64f424a4c949060a0ef40bc93db0bb209e42ee85d50f7e0dc43db87990efe1de45058a1d14422e0c5f397cd1a92304c5d8867f076e4e72505c949060a0ef40bc93db0bb209e42ee85d506e24f0c4c79121290a0ed450592110e56276c4ef8b752f9a2df2a42c371077a4f6c9e18995143e1e6416d830502f217644cb895112be253ca4282790bba5b34c1cc4ed3057))))) (q (q (q (ReplayFast.packedGroup 6 0x364415c86f3290a1b8413154859b221ba43709485298e58fc3ae54859b220ae46c886e90dc252143ae5587875a0fa2ac2c20901c20a92aa5d205299d532e247840ea4bb011410b925ca96f18c4319854b0855396671f863b1cb152ce189833084fb1e143c986310c6a0ccc13e94ce9c5f38bc71254ad8de61b84132949985560ad49024d919b22513461054858f2650cc3be83ad19660c32a02c6e12cd9468610d8d5f08aa50126c8d4ad290a5264a19867b1b221e1431786310efa200c22a86bf04361e4c3be8e851ca632cc8d08df305ce2e72a56c62f181952666c894958efa4ab26c8cd911835521660d83571b233644c7454338f0a1e4c19994cf078250b2735c2c310cd37866f0851b1cd550c67298e8505ce37caa16c2152409507e31786311b37020403f86be9b2318c46c886890cfa366a6c8c62f0c62614c6c8540f8e8a39da9edc80308aa4c929e9c1112d5d4ec60748294a75f115435f506d85ca0b9c83653a987820f9a9ced8df13a52da6229888a96bf2da45ab867f16bd350e65c8b6b024a350a9cac6e70dde1d729c7c68118294e0e06d8155033606ba9bcc451251a166292dc45124b54d7613c8bfea663416c88285ff22254ca682d910d0c02441298cc6df2fe54ba66e08df3033638ea968c43b26b94ad63df85d90f3e30c467595f8a53f30c43f6514fa9a6453a931c50b296d494e384879b0d0257849a052518d6e1ae4044522d8ef21dfc6ab52038dbe5ca28fec4e30985470e3cd8d36a3831434b0051838f9e1662568c46d15a1456e39d8463099544ae398805700a2118c8fe50cf9e46405c0ca8fbe9f731f049294d81888e11442604d6b873e1eda6afc0452e31356e3e095849aaf014c02b85649a7f57445d64d3197c6176c5fe4d298b82138c25341d188024e62055c12509ae266445081a5015602b40d189951232265c4a887a50e12100446e946d27321494103844103a2141c284815d24a1347638e937e986710046194d19817a1c44b79489b82a6226a67ec0572ee9331e5f985d9183d1af61e186bc98e70b0cbcf4c5b82ca517262cd0cf1f5a146c86b4c4988c6138c26247f18e561fc261dd433271530ce0928fb88bd717aca884ad18e76132a567c46331b92a7e222842a91730eb445c49dd85360a3a4a4c81731da16fa48bc7c51089231e0f994a0916714149d84825873205ec9e94481904a0dfa23ec4810d9611f2445c6310c5e1b023f8d1c30fe21daca6547f1a3b21d9c8e147b9a49207da3dbc70125dd1ece16195bc8e6b0e841854729a44244842d185a10da21dbc422468f8a1617743e3912a8af3085419745378f5a049417842d9826a58a416c44d78e124e2a1fed12123b50f1604b8034877b1c14a4a4371902e62a2182c3c105224d3c0a28355065d0b1e1d895a68383603cc0b981b25dd040e6188d810ad2357a054c007008a010c18740078ef21e641b880a9060a001c0e087c30a0615ac26b880f058e1c149e193c5132e26544a889191242253c1e2851d0a421fb43f483fd0206055c33f83bd0bae4ca413c43bd8a6e48b420d952f02750b1e18280070f861e640e0856b058e1fa426b82db0af20ef413c42c7860a02a41b887b70d120b1a2bcc5d70ad6140c3e1898112fe675c48b89110a42520491644d78af21a3c18281c1000e02a439a87790e52135c4ca4729986656fa347cbef077a0c140e0827906e21edc3488bf489b70f0cbd244d7b2c61754425400984060a8446388b310c600240ea4405809a5a02003c0a9078602a418281c1000e09e43bc9884800f135c00380a90ef2652cb898bda878b0ffc347863c800f02a43bc80070baa135c427400781520f0c00342c7af5e3062003c3c503820c141b882db0f320b1c2b98505123214741ff852126424f0cafd9363131e05544a192212662508407198d50202049c44388ff09b61a2400342c781521edc16343c5838202a41b887b7132a316c163d71317cd070605497af17a60b1c0e089dd060a0dc4344870501521e643bc95ef179217d41e242c7877a2f320e0c9dd060a0ef41b887051016352431587b70af207046948cc71892089c39282c719f64f0c22e9202858f118c39286890e0a4f0c4cb895112be1c74202958683831e641b8830513ba1a2438280a90f664f0c4cb899512a225744af894f2b0e0b1c394874709a230ecaeb8cfd11f607023d9c7b706e20c144ee83bd0af21a24382871d0b9a4f0c4cb895112be561c1fc87290e8e13348ad47298e4a2dca2bcc0a90ef2652c26bc3c301510ef63bc9329015302a46ad42c78f864b420e0c7c10e52197a083c711285902a605487b718420dc49e183bd0152306c18281c10ede252416383710e0a041c3cc899712a218f41ff983f007a26544a7924f12320ef405487b90f661de4445871f0af22b3c13c8c310fe22b449c78c15153e10a4a248679042a1b142708455220643f426b976c959f02a454f940f18292a7e0548be891170c140e0876f1292041c4ca894f249e24644cb895f12a20ef4054837105b61e642bc888b159e2a7c5688d311861222e38287490e8e0394c1f82030c7a0ffc01e867310c6243c26c857311161fc22bcc57931b21fc2568c0a90f721ecc3bc804f159e2a7c21494490e6e4e0c9ca488b8e0a1d243a380e5307e080c639863c83830dc438281070f32265c4a8863d07fe) (q (ReplayFast.packedGroup 6 0x3b14b1889cb1aa602fc06d80392f52527ccae976f1cf9272e6a980bf01b600e43c2877d100a5ea474e8ec52c62527c31786331cfe272c6f596390826156404284751d4253b4a8a8e1b10de06446e649cb817e036c01c8e9d0c5e272c0c885592c6218bc31996390826021423a8e8130be013cb258cb31bcd3a066f494ed1c31272e3f389cb017d39fe6a980bf01b600e43c2877d100a5ea474e8ec52c62527c0cd995d1cfe1f9c4e5c9cb253139fe73f8ea09aa702fcbd48e9d1d8a58c4a4f862f2ce25aacb348d531d0239fc2ac8ea09cff083405f819b01b63a74027862f0c66104c23a92009aa702fc74e8ec52c6259c4b5596690336036c01c87850efa2014bd4949f008e1e4431886011cfe1f9c10696ad32963a7c027951510be21bc44199c70ad266ecb1c8dcb00e6021c9e9828b0ac25b446a959c78dd21bc4a7e8e0300a64f4c262594bb2ba3a72b56c0bf03363a74762963101b65ab4ca5995d1d3d652e04780390c5e18cca8a886f299602c2b55c0bf01b600e4bd48e9d1d8a58c431786332c72104c2ac808508ea53b4b56808f032202c443796ab2a2a3a843008e9ead57591c10696aab26b13e4a0f591d8442447a6e6c0b12f0a023c6e6976d1c35391eb3992c31c8e14cc18f8df8b1bf36a4b398dacac8f08341038e7f2ce6392270ece1d031e37b2692c7850efa591c3ff8d24b1af38740c98e8ab077014cc1d5261887a1364930857ab12705740a78e049cb7013c0268e5aaf5305740ad8e80ad6b07e490292c2ad53038cb54569f9c3e3acc7058caf31250a2e3c287930c6218d40fb828b066532be75d96b51d4d32b6317863527d2077a653c631194e32bcbe586891959584e082965aa99711d4209440fb0121e143c98338817f02fc2078e3aa60f0c0cb1f440f9d3a637c74e991d081e1ba4378862f0c1e1564260440f8c5e18cc983921d3296584c2075307a7be374c30f97a90dd21bc43c9805101d264d4b8f98d7012a5e7406785e5260e06241d19370a60f0aa498386e90de61b84a65940f182e590c1e983d90522098cb39969ea81f503c76756138de21b8407b9612b37f0f3ca614caf8c6232bc6535653aca62ffac8ed91d1d3966f63ad9662a9ab0534a6a5977acda2a4a05fce9d323a3a7405f86e90de265dacddc62f0c66104c7578475092e5e146db59b98c5e18c4cdc57e988665fa2cdcc759264964d637886e1094664d2cd0ceb70a66381acc4c62f0c6659eacbbd95d098965d6b218c1732c73b3ca078eb4b2bb18bc2ac595b8dd21312ca8c5f90375652ebd481baa997532c75a59438dd218bc37086310d7636443b059358c5e18cc20954cb8c5e18cc22594ca9c033b0475185351c0d116e22d99350a5a14c470059359d4214d4702592f82c651729f2c62f0c66025c24b93e52e7d648e0298111078964762259638b1e31844c77c0f731db05c40dd58dfa43a58e2c6cc0ef0375635e31786332e8d63360859639010a04c2a6bd4d7015d52de22394b6b15b038c0d958a98f0a1e44c45c05300ae1582a03c051280d62160ff8344b0a7124c2e9584188a25a3ab29c62f0c62594ac1dc10923d160e608496d2b03700a4aa4576d80a25db254fc6310c662a7ac0bc0e90375603e9409690af6f15ec618857ea7634fa437486f3240a5edc1e093b0af6f1e143c981bb02c65eda1e2c6350c6601041e25809842209fc90256c582ae5b12bf9c3ad2c7d50ce141937c8ce30404a1941d5868a19c40ea57cd8f261df4126830d298d52660a894d0a8670554093542d8dd21b84a4c9433285a1d72a19d4330dc24abc4b29661842a2da2a19c2b10f0a1ba437987930dc21df41ab896507820ccc14a83e725ee03b4a19966103755f2e33f867d182d5e7e028805505314f6e3c2862f0c621df49ed8800aeeb02a452b576d808618d4319809d021600d2bb5c7010e0a36329fdd3fb15ed5ca60cd8da8ae3322940d7569799ee32e4641839d162933deb4b839f073233dab4bcb6b07362c8a73dce7b1c560674b4b922b1bc55c4e37486f307ae0f2c14856d1ada23a7ab66d6cd1c61527ea4f8441087e3ab2a4fd49f1d7558c631786332c615b46759865d1cb95b36713865d1c7159b6b368ecead5f18c431985ef08553a5e74b863b1c8d5a06725851b1bb936ce6d98db90a363682b36ce650cba3aa2b1ec2fb2c4d58067678e9d0c76394a717ce2f1c7156fe3d495be9bc337847384a1fa89a287aaf3c4551b214b8e9718dd9833606446ec4d91843e222a50fca1f2bce08846c8835706962da4b2a91cf0dd21b841eb8760abcf287c6c895e72bf31ba437083d70eb9579e50f8d912bce59548e7c6f30dc2473aaf7c6f30dc209a2af3c34b143d575e37486e10ec156fe38288dcab7b58f46f955b585f2099aab8c21503ed4b8e9718ddaa90b08449025433a4f655c250fcd91143e50cc3c2879329320f541985433943e52146c886e90f261b843be95b5079e1d74185943322e237945ce55b5943e49ec6c895718f0a1e4c199833102c61ba431786e10c621d843ae845301ee0854ab886c0ab4f1e143c983cd29320cc2ad0c2050412390250fd485143e1df4be18b9c943f57446108a1f076a3644689c2b907cd287e6c886e93092287c6c895a31709287e5d98d910c5e510c922899b143e2d5c26b84e51a25287e50f95a0ab470f0415883e6ab43) (ReplayFast.packedGroup 6 0x22bc6e18e291c623774c0483ed0a665b3420e8d051a9a23e420089230af522be30d8ec490a70e4c6e080df00021ba43788e331d5e183c26043938bf2370406980df00c600141fc86f10dc218c43198a9f2e8a12847018dcb1d5a3acc25e8eb10a620e4c70c976d1bd2146c69242838c3a0a0a1c9c531000a18bc082965b17be10045db4283ac8a2a7a0f3c1692dad06d61ee827c8003018c00280db01aa06d4000967d1b3e3774c048dbf1b5612c46da83ed0cba079c6d188531b4a04141418393083a54bcb274393896236d429385350a6636f46dc861108a255da141c00101b6079c6d180632cfa03546cf81b5301236ac6ee8dbf096236d432e8283000a0fb402880d11b420e4c2998db908a204e2429c005096236d41f6976d096a36846de853507275d5c4c141e781b600040da967d1bba36fc06a8d9f301236ac2588db50cba0a0c02893d303cd0a0e002862f0c6201141418aae83cf000406d81b501aa367cc048dab2cfa37746df84b11b6a197402880050f0a1e44317863103ce010c0b0971b096a156c92d8217180a0a0e31d8da883cf036c00081b503ce093400080db036a03546cf98091b5636a4002967d1bba36fc31d84b11b6a197431786311809079e6d28da1031e1bcc3c9877d1b5e0e4c0f38db106365f341858de515bd079e1b78ae0800306d407180d10de61e4c3be8041049e0004b5482531c92014404a98091d0e39740f388af1c320e4c429983b05060c446f48e9305d20dbc5c348af849e392491596a31bd1214e00081b52d52602406887850f260ce404a828283cf038c00081b5049e3924b5498091cba06f404a81e690a322ec45741e7915e018406888ba8287017c03189ca800303540008dd28273062c13e400180025f740289923008202548f480fd0272381a000cdc500a2010404a91e901fa06d4c048ddd049e016402f8061000a00fc25881431d4e382c7318e1f1ca20fb4c1d81bd1bde063c0f381271102221c42988b50001079e6f7824f1ca20ba4b1583d71d19050e0da824f1bba02546e284b50962377c3c9877d0f0a1e444a4980900c2034400283f90dd2379c1418851143e033c13681431cb23a5cb73865d03cd050e25884b500a2010404a91e90f0a1e443178bed0bba2f7c2ad8143054e496a141c283019d379eb428e069bbf06d4c0480050c5e18c47308e4f1d4a3b2431d865d1809377622999b89b8b0254028804123d203f4b4281389397272c09e4db787da106209cc13900be018c00284b509623804751813d07da272e44988fd083106d60708e76825b082c10682071bbe39a2083c62f0c6a07e410181df1c9902fe21a923080cb04b44419720800b3a749ef8e9d0c5e18ccba380bf0c6218d44e5800503f236dc0328ebb036a082c10382011ce2397c1278ddd020e07da032ce9d1d8a18bc319967b00c92a6672a824f258501960028a99040236dc4e58e9d1d8a58c405f8dc51cba18040324dc5817e36dc0028a99040e272c0fc820b1bbe3774030831f1b893776b35824d2e5237726efc6f30dc23904ada96549b8b18c431a81f704da60240838ddd1b5237e46e299e31b9b454468d4107849a5a940838b5880cb01940308ddf1b564b0cb2a82db0336379a54ccdb7000a019403089cb1d3a3b14b1880bf2ce237bc6e6965505b60be4746819d153236fc6f3d4f12e41374607594329b9b018405f8e9d25865ad4728826d04060c7c73a8e0b3012346c6e888932ad621ec70f99e327ca36fa6dbc00513963a747629631017e18bc319967b2ce605ac2ac92c329da0c7c0da8db72ce236fc6e6969e9b6f59cc961831f00c2081cb238da91c8e37e4709860103223afa0dacebb040e392a002c9cb1d3a3b14b18949f017e18bc31980051d5a06d4b3d816b1b7253b470d9769196638120dac00532963a846db80bf1d3a3b14b188ead01c63aec31786332d4237ac01d95151152104c24b81b51b7136de74e8ec52c6202fc0d49632800b3a747629631017e379c05f800513963a747629631293e652c70a815d0c5e18cc721803b10be01a494088831206104c74e8ec52c62652c05f86011d3e11d424b8db7033602c400680112a7615a420c4e43817e001430089cb1d3a3b14b18949f329638540ae833b0c5e18ccb34967b02d6104c7408e431b6e11d442f92811cad001674e862f0c66532c7628e9d2c62527c4e5994b000906d605f819b0369001670a80bf02ba0cec74e9631008e18bc3199639082601cc04284972cfa390c42f80692502244c26c8e9f1b6e395c7408e19033602c4bc280051b9614cc9e98e029caf0644b994e43807600f401c98df1b41385672d831f2c95379e06896a92cfa0254b9f4de388ea136254cce9d33123b124e5ce9d1d8a18bc3198de313962a64b3d8dbe95333a747628de313961e143be8805017e5ea4b18949f0c5e18cc209855908ea125c6da8db91b6e36b402787e70c02038c54c8cb31b4200ecc2f4a999b6a013c6dc87850f2215846d1853315325e426f1c7850de61e4c37086310c6a378c105820d040e08047348e431cae0934be68cb32d65378e7418209040a39d472897cd1aa732cc13e49cb9aa602fcbd48e9d1d8a58c4a4f89cb1b9a02fc06d80391d3a18bc2ac976f1d4d373605f8e9d033606446f798cd1c3d272e05f8e9d139637340cd81911bc6633470a4dcd9d3a))) (q (ReplayFast.packedGroup 6 0x1a0498f47efa412289232bc08d01a6535ccf141ab8f524d1a054ca6b0bb229a200fcb33011217549a5970b2e1a2abcb8a880d0e7e11b44f88b35035605244fb85db0f8e140c5008d2513da195c5038401003e543c4d7867b13c64bac16492ab0152254450b833b130e15ac3f7401f940e27dc00f80470baa10ac50684c109da284c35f8d28935f18ac59a87db2a1e07d433d92eb1296219c16082c306720f1c4f4465793ee1cfc6a88a1d0cae2834a8797bd0cf6285c4d5d37b249d195e6a88a1d0e12007c02280470cb61c9c21584c1099a13b450992532712285c4cb87b112be576c32b41ab93e22cd4236873f1356205c01b87dd0a1a44e490d8177141a655c50e81ab1a4a27b44d781850e1244bc1cb92ef132e25446d789e3015647545034dafa55650a450b8b3f140d06ae90d8a0d227244f40c28a0110361c9c0bb89f1166a26ac0208037008e09b41b5912f072e174c4d793e72a86265c4cc8a1312be22846d187011a6e285c95589e3024a068c0d685ff03561d1c1dc86850d0648c44754d37986234da6cfc7dd000e0b241b84d298cfa43bc29a8fe29a4b01040238d289a0b0aa4c404aaf9b3e17549a58b3301125c34b8589fd155e5c542ec8a011a4a34144f44d2593e2486c50687c50c5a28744078505166a36bc5098701239226544bb82c1058634944f14daf84a20ac427692d70ec646dc38585830d81368e38092149b3f17549a58b33011227f455797150bb2280459980892e1a5c2c68289fd0baa486c6a8880f26965c544f88a0d13d2281c2828b350c5a1f146a689e30586219c4a59355286e27b459f8a169aa31ed4c7f4d4d859234961a580a8991b0ec46464d05830e487a656c0070592653a646c22f0e365a5259ac79f0f5a285c95589e2966717549a58b332e290a6602a80510df21bb414c4b3380ae446402a805100a61754261873f22d611b423197e105261b9414c829b076a2ccc3ee8565245a4ed44ff85d9140a13b4bf89617142a2864abf8a08966727ec2ee89fe955f5c544fe85dd13ed272e1f68069120653bc20c40158c760054c714901842a112433586be9177110ccd748afaace5374b6e48538e8a10fc151485181b25de2402d48d000e5c221c9c14f2cad0a0e73381ae82734d7459a40ad85ce3eba031ce8927d60cca02cc7072c09005e2e992770b99004e706801700b222bc00b801301a263b2009c0ad00c6016400b80130f0a1e4c3be9645153e04e475b8ea333420a0c1278ddd06162014761965f139659e2141c0170272018c06886e10de6098c3c9877d11a20c34656413980b2591454f80ad000a005c00982531ce63adc75180d73342373cb8f84750272146c6f68169075a04da09cc8fb000902b6a26801330a60162031c059002e004ca2680630c36614a031c01702de0164009804101a21bcc3708063015a59cc098963d04c6008c014821d09e602f2056c785002e016403186150f22187437885b7050615843c286e90c2a212c50f861d02724f54765406381a246ca02cc0170026034402c839300c602b400283f90f221bcc3c986e100be5c7c08d91b307a60f6469d840f871a06221c9c00507f21bc4370849d2e3e3abc06c8dce80c7005c00980d10de21e4403194e1289a174c92085d083cb3794ade8c8d191632449318c92827300141fc95bc80c709f402c80170026010406887850dd21bc43c887930f1618c43be806300a2025402f811b289a033c09c85cd037648742d681710db24c4c2604139800a0fe43c286e90de21b8431886331a761864307818931621304215808707465a2202cc0170f261df402c965f2b9a004c00b80592cbe1e143c9824f03b2018c145833480b3005c009805900be02b61ee8063ad1a371c06c8e6e80b359cc00b801301a21bcc01483d907ba44c200bc01300021e443c9839300c600041c98e11020a02b400981e500023844009804101a2017c6e180d7012638a41278ddd1c4a016400b8057153e111409c964480b318bc127800507f237747179485243e2ea4576839d04a638b200bc005000238c41f68e3900b200fc71381bd002e240cb7343938002004c20783931c65103e00080d1081d02b600080d1015a2144719840f81b203946e18e292866103a428c013015a00041c9d7dd1c6d02b60098001000a0fe4056839300be370c06b8e29049e3774717944d0c5e302a1c9c0ad0002004c0f2c0292d0a38da056c00100261e443c980639c6603640728dc31c52025402f824f0236018c0008e253012389c0de806101a20b6c428949680c7589c13e405f808218d431994068027370406e839310a622ecb228a9f002639b46fe80dd1ce214cc0008e2901a2234406e800507f2378459980ad11f5004e13e8dc101a60004009980907ba370a009c27d117637744299645153e000402f806300c2001455783dd1c6a389cb668e3107da14cc20e97591202004c0f24aaf84fa00041ee8df69397001431796810a3630c46f78dd70c76354245dcdc101ba037c0008e33036a39ba429c39301a263b442948b58dd21b84928875c90a7000471d43939b8200041c988530c3a185c71b485381be3ad21c9c7850f220e4c2f4855e87273704000839310a622ec4e588b51bee186c70349cb9c6a186c75b48bb800a0fe437886e1094a186c71d48b58bf20374069800100be018c002862f0c62) (q (ReplayFast.packedGroup 6 0x1cac0208045008e26b45098f4f157a269438b895f0caa19ec3a4874d0e061334ae88a7514c6128416f9882806f00dc0218045139e0ffc7cd49cf803200744d681bf15a6295c55e86ff053e1cac3e895d114c6089c4ed89850f8a2394564873704ed26b60df8a0c87ff0b941ab89f0853f00dc0df80190e560a6cc4083970746273c53183b7044e0b0c4ed883f0ece23344fb82f0806f06fc00e8ad3135a00643958043006e011c4fe829b053a0a7cc40839707460eb44e78a6314aa0edc11382df0586276c41f8ad70ece233452b8abd150604941778fbb1f6e0ffc1e792971f25281e0ca900293fb06fc4fe81bf003228741138a06943b06fc00e8ad3143a295c55e86ff0086011c5158a2d12d22a4431d8fbb05d20b9c86883d7217528b600c872b037e0d5cae88a63076e20fc17189f0945706fc00e8ad3143a295c55e86ff00321cac0218045008e3e8cc40891f05d20e8c3a48a6312d20edc41f4a1d837e2b5c0df801d15a6006450e8a131579287600e87bf037e2b4c00c8045008e1c5c51986590caa29543cc867b2ba2298c1db89db05c652e2509c1bf2afe28361db8a07aba2298a4fecd4d14a927de0928a8293e3010c022906b05d23ea24edc2c3299900760208045003a25ea4dac70d12f31ebc417401d837e0ec43888979003a2b5a4bcc1bf0082011416f897914c50b7e3df8397003206fca6682c3075a295200cc2df003206fc52083af195a0b7e0df8019148228ac16f8a390e1a276c4f889b493b70064515804313ee28c44ed8fb093ef00640df83b114810b7e00c82df146127c600c839707325a541198a2c93db0ec4c4042df803228ac00c81bf1482354451b86ff0e461d043d580430082011403c807b0762098414d89e9147a1b1416f87bf0d1256ec056c2e3015927a63d7944e85bf00640df8a411aa228dc37f87410f5618ac4068043008a011c03c807b147a1b143df86892b1218fc7cc90751296146416f49db824a26d24dbc39b08ed237633d94c4837f574400c89db037e1c046a689e9076e11dcc14839d136d2316092942e88ef0edc23b47f189a24412116c7c704591fbe119969488ef089c3f841bf837e27c2116c5db107906fe40d8a13037e1c4400e41bf9a9a006411681bf0f7e28f4528847714e64e244c791690152574453044778082011caa1422d9342238442c9389045a353400c8a2f148e02a4ae88a58845b268442c870f25ea4f9a0dfc019037e64cc4ed41bf837e0edcae889e8837f00644ed40a9876e510a00cc01900820114566401980322acc0548a1d13e223743f793a718ce1ef43e293d714d6299c53783c106ae06fa00ccab3003229a400c8a0711ba0d5c1e087d101522a8450e89f10fde4e244c79121247220f455187c71ad256bc54541d1a78e4892054c7ef015217640e840a981521fbc50e801913e20104023822d2a862a9463399ed152a1f1490d8c0e845b02a43f78a1d13e223740e88c6733da4f5c23b87c514e2490c53741d1815200649648aa481531fbc50e89f12572263c89099f7132e257c38087230bf2006411681d10cf61d1c26880a914ce48e490d8a6e83a31fbc50e89f12572263c89099f703a111de50e801913e22a2c9eb8a66845b28742fc801910360104023822d0b9a129a116c7ef143a27c495c898f224267dc4cb895f0e021334cd4867b03a3006450e89f10fde27f44fb99ed28921f1450641bf8b0635a4401401b86ae201a00cca1d13e21e943f780192396263c890807700ea01e403d801f32be48e45064019803600644f892c91585006e95588dc803328744f88041008a08bc9648d05075a65f437e871d0032006c54a89ed138e29c4527850303a1006e50e8d05072e27c43d28a7f0f6d006602281bf06d60104117997d0dca006c00c850d0bde06142df41bf957e0104022822f259234141d1997d14be1c7452c87ef143a1c8c4f887a5101a09b40218041008e1c248e5899712be3bac7dd8df108ee11e436e874b012206fc116820301ba231415049ed91ba27b43d88a5a95b726944af99a895b3001c1b088009587293c09289c695231c8c3a44a57808a011c52b4a7f80f201dc03a807b003e1fbc4c791212472657c3f78a91259267d45614a0791ba1fbc3918727154a4b7c55149ed808a011c9ee8a5a91bb27b43f78a1d11ba1e6c3df807700ea01e403d801f14fe281c56ac7230e0257ca503c041008a08bc96482a9140e29c253fc07900ee01d403d801f0fde287446e87092ee61fbc39387232592657c56148dd943a01040228a7f0f4a08bc9648d050552305c1cb82650e021c7438b8a731572237433e995f158d2b36117997e957f010c0228f9a943b323450e4ab380ee01d403c807b003d2abe025935e950f487c168921b231129e6385865894cb18ac9444a5ba5922aca500cf8b1e0a06547fb49d38e02208a3f7c7ef230a28044e94a578f624f72503c71d04c928065038a87045e295c09280430082011402382a91f76099438b871d14022afa503d2ab0fdd28062008a788fdf45fc3f782db069628023f7c7ef22fe299452b82c314b62b6454383b115b64b241548a0715a9296e8bf8cad13da2a1c021939d1f6128967708f8703223dd250bc15b1f4d281e0208045045e657c1328acd0e2e1f046288abe9403295c164977493db0e5c68249e394b6354453149af8f82) (ReplayFast.packedGroup 6 0x465a00cc019116939fe00c925a9cfb00649e94e7580324de2738c01924a133f600c8cfc9cdf00648a7439580320e52182c0190609364e00c8d928ecb00643b24e6d80326742733c0192835398600c94b0881300642044e5f8032534a72ec0193079395e00c99809cab00649884e518032616a279c01909e5393e00c928c9c9b006493942cd80320b320c5c0190315392e00c91769c930064b034e478032526a722c019261d390e00c934e9c8300648a34e3980324c2a718c019264538be00c92fa9c4f00649344e25803249f270fc01924fd25ce00c89729c3700648c54e198032484a709c0192499382e00c918e9c0b006492c4e0380324472700c019242d37f600c91f69bf300648f44df18032446a6f5c019232500d600c8034811300640444de9803245ea6f3c819102e06226f2c72b12dd37861dd81849bbf10bc4e54dd784ce08d4119818499db33b43db47b9a2fe1ee26e7d6b7105d372e00c8451248d371e0a8813a9b8b0234069886f0165370e2fc92b49b7f1bbcc244cdd82f633726dec7cf2d7533464058cd0995b001c656429f887a0a7a459c80f1165003e101800e872704141c94015840e00526dcc04f2fd1101601e84049b6f1c8ccf2496f8f8e25ba628c7a318a136d63c6880490a301244284db187ae569a6d7c163037535ae0b196d69ad31e9c6b54d518f3e500261fc7a9187d353638399da8d1b1c1c3464d358f3634d2177c7ad05dd352e3839866950f176c9dd4a578202295a39ac42f1b6d19c60c7867085970b2c39a43c7878e2a1a0fdc1fb2ef5136e3eb84da95a3143c9b545f38be62b42694c2d531e9349600397c28617001c1854311800e0c42186c00706191eee00387ba9a2b001ca7a42f78ef61df43bf877905ed05ae0b5816d100d34161e082ad03d60a3a671c00723f132b61648e4487175f541c54c8d8f8256e2628c80b27892cd639897c8966758e48cd4ad7800e455a177c2c305dd2b4e3d69474959b1e9cc0e4ac9901e338a563c7bf29712b0e68a8004957f006422a821f24fd2af6c1085ff31852ae610494e895670fccba345518aa2587a552c0072da92a8e23c8a129543053407f85351496599214fc5fb053d2a56aea98ae9517216447082c32af21b341bc4a8386720cc408a984494ff1eb4a43469980a2015c2618a2914fe17dc02b805108da131439b87310e3e5fbc50289fb13be285450887c733ee26944d0895f10b22a0c4f78a8b14421a643cc876b21ca0e5ca6683ab13d51a6602b805108da13143988a150e6e2844cfb89a51342216438f895f150627bc539849d07f2268c48c869913e52a2e95c89f29507134438187470cf61a0433e8a19141227a455d8a212832279a53fca2900a2015c53984c30baa44f453f89ef13fe2a0c510932d15152a0e037805715052a2e8ee9239107a284438f87d931a129fe02b805108c6131439b8a73227a28a4502807300de015c02989ff142227cc3e299ed14fe2882541c05300e629fa53ac7af00de015c029807314e929fecf0882d14eb1de43bf916494e71b7c37284c494e31de43bf856094df015c029850d0f9e1582535c15d02b61fb2534c05700a61434beb4a6789c64d4c26197fd2a45298e91d95ab25d5298695c91d333ed297e95b8a3509ca1c3c23187310c6618c4002974507f21314aa1961505565a6252dc81908c6139438787310c62580c21491c7097e1312192c3250f2d29660b6968f14b21f3c2c84a5982da5462457c1bd115d295e0cb8e9a861f001c1874a5594aa30c45ff856917c929565e68bc90ade2f520b2c1650aa253aa25fc4bf2f89294635392d2949f0064b9741d78a6a3afa007d823001e075a525c87b11fa030c0088418948f11d41f5840c86b30d64a614a45a2e617da520c0bd04ae5bca51ec04f0aea15a46a54a39812e16b40c3494d8222253251bc08100fe1b0a518c019036e4962517c32f286a0cca516d493197928ae3cd87a724152876b07971e9427036c72b4a0d807600e476d480582da20124fec019323e0dc2404c09d101127de1a3972b027d27c61398271211d27b67a58f4304de3d524f1cfb103363c6a39ac0070e69273e0a981512181272638e8235017209924e3c03d28e5270604b986929c114960a9813c8a3f14943b4851e8b4b239c9228935133616943658822935b0f1c39982390521239638d826104ce1fbe0e381de87ff0064044818b043e200216fc01901f245dc0c58800853f056429897b704ef49d44c141bf8032014c94240ad8f4a4d94c28407b8d4a1d6a03cc6df0dde09a203bcf6521d609d484a40758df21282023c7a72395006600c99fb00ee01d403c807b2e2901163d7945480871f5cacc4041800e565a01bc70d0ec1007639884ed0bca571a00cc03713d201046a68a5107621c6cb4a823314c200641cc89c88033006401b89e900820ec438d9695046629841db8d511572007460b86ff0dde0894c40829b1a9a294439589db130a1ef43e288e504ee2b1a020c03700820e9438d87ee808300dc6a6804300820a6c4f640438f7e007400c8a5f149e276c1cc89c6808300dc6a887bf1a9a00640df83b10082278c52589db07322702020c079003a01ec01b8d510fbe1b143df80190e56010c3ce86ff0d1255fc3a495bb076e25b4522893f015a18fa01bcd4d037e29540df803715ae0a7c00e8ad30032)))) (q (q (ReplayFast.packedGroup 6 0x1fec0e483f30f2d106e1f688f111ea547420d524782a203fc172812aa42f041421e961318623102909c20d0076055ca8a520b82b205740af8f84a4131bc4cad40a3813a028c14a51f9892e53826fec43731761362325c1c505020154227864b048237f4b8151f7aac657c28f4c1710b21474e4059960a38f0f0c1f351b7b3ee504c496519b8ad267dc2ed9166a32f15a4cfb85db340d464e2ee923aa31f05ec5d6518ba7f62eca33cc4ad096619e28c4c0eb011131567c98f811dd631547b651858bee45ee39d9834a2ef2bacb168ba6a1cb175c8728c02a17f40e48618601217d45ce07480eb07cd459623191578e6e13128a8c05300aa0cba8a7c9410c09451e02a8215011145167e3818f20b9105645d995308292ae60ad8ab8a23b459c65e511ba66a172a877c4ef09d20222875c6e50dbe014402b84caa1cb65c45f550c1aa5a441a85dc04b01fe4d7a84ac5311881423e80190170e8a40922ebd08f17ee175c5f4508f8bb617645ed50758bfe17f4881506b8bfe3f9a7fbc6e70dbe5e7a7f1c17b05893e9e2b3851e86f31eac161870725d610044a595a522d21b6c1bc4f9982f628ea264c8f309913e5e217931c9f2b021c04185909f0f10044a9891d0a3d1a6e31d843b0d353d562cf845d173d0a2614484ab0df53d2e1db8b729e871b2c3b4859e9e0b1cc42a94ee18732276a6cccfc5291a44326aec3b715991d960dc81b71aba39c42c5861d0ec935760dc81b71c9239c427d96089ab313f427d8de9100e1d641f3437d844e0edc1be465f85920d44187452b8f86256c4a7943b0cbe14ac3f44d55833a3c2a69cc79f253d34ce3ce893f129e18fc3f581cf06760c2a674c50508ba1004a369a0519b2254c2fd890908f53366200934528d9335e04293e299ab086c110830e94e729cc3b04ca9a4f233c263ccceb131d31c61618a6498df52d465487ad1a6531a6393872318dd0fce1f9841098af036c62ac1910725314e10e821904c1310e0a984330a665eda620c1530afe49d42924c3781be5d22545c39b151530be28685ef10a92d0607187ed0fd229ac92f4b1d8da21b3ccc34b018dca1bb424596f32e75296eb9a84792a5505fe082817e947f18bc3d88796947708f42ec93a2908708f42ec99408ecf208c41086c70ece2172420c5d9047a2104421893528b524f638b97f4922f0b2418548538416214a394c16d2e6d11fe1db9476847b17644d388410bb2269c11e8842847f1f3434f87b1100108f62ec8729134e245c65e823f047a303c3e3847e8e5317644d38cbd047e08f43958b7e847f269c4cc85d928b108f63948a3b047e08f44d385d9147e1a8ca31893c947f28ec11e85d9134e35544204a3b847e08f42ec89a7122e490c60947298bb2269ca20423f847a17644d3946713321ca211ec2c7047e27a411e48e78eea0dea11ec23d0bb2269ca338bd48e5321043e38728847f17644d394630bb2269ca33823f13321ca648b884110861d9c363872b239228fa11fc5d9134e32f44cc87291476210442187670d8e1cac8e488e7047e486c6ac4a3b8bb2269ca3148e798ee490c62b47298bb2269c42189a713321764363872928ae2102394c5d9134e245c69c823d8bf2166c11e85cc847f1cac3519243127908f628289a70bb221043b388430da2167c4988919317a1cac3e387bd11ce08fc3948cbd28ce26d411e85d928ce245c608423d847a28ec0bd8b4124362c0251fcc791b31239e2ec89a71082269c3e385d9197a245c60788430e562dfc23fd21b17c508fe1cb85d9134e32f4a33891711ce0fec42088430f8e08fc58e8bab08fe28fa11fc72b0bb232f448b8c0f163a08fc61a47298bf2166c2e687290bb23b841d28a5a963b17e42cd83ab0b99296e4d39467122e2eac65e884110861f1c51f823f08ff4b7c23f4a3f8e5630bc61b924318691ca677085d9134e519c63885d90e5224542829467197a210442187670f7a1f1c363872b317a2c7411e8a3b19b2486c61c4a3b947630dc4da8c34947708fc4da847fa436335a11fd21b19a908f638f872b0da617e42cd85cd225e2064c68863108fe1c648ce823d136a139462a8a5b0ec108f611e823f1032305c62987af1c8a451223fc5d9147e305c51d8c531882512423f869f16f528fe4da8ce9147e310c23f8c6898f3357490d8c7898e317644d389171dc217e42cd8c711e0a1c8c60789b50b992c762ec8b1c9e0b17644214c718bb2269ca2085d918e2245e393891698e32eac8978c709dc317644d388e7288a17644d388429d9315645334ec382be5b3a75bc11d06760c32107c20f31913aceb9c935a8d4f4544b9341ed83da1a9c9594d9388a613fa237c7db0e6e63449078429289207cc10a88550f1a391423793bf0996114c076809f01120284a9f92cf0e2a5d8a42ad449241e08540f984290fb61cdcc688d930ab666540a381671c0239fc26541fb809a21540fd4eb1a51e1312757c039007a00fc01d8f971dba125c7ca4ea58e025224cfb4e9f8f9e160c9824e818f4a3a049cb91ca9d3b025c0c242f1807a00ec1784e9b8e22424473892be9d2f160c3e792829d27160c3e787b1250528c638585e909da4afc96b86af146256cc7024e8d8f9e629a743c7fd07d13a0e2e182c69d031414c5e42f19232233cc5e877505e1190638292f1252a00f401f87a30c8122d60a88dc72e56) (q (ReplayFast.packedGroup 6 0x66ca3954d381aa036c76b54cb8efa3d8c40054b98b5a4f822bcd2490af24ed2a5ac19b1e250b5e16b8034a963025c1c38184a95f5134a7f4f239e46066c7df54ab8e8a43caa53c0b925ba4b62a4fc8a5114e21d494094a914263b5aa43c7451ec94f660c7819d20214b6638e824b0df5144e8a684a731ee144c22693d8a13b173488a5083a322423c841818f213933463d28cd09c731df43c987911c713b4e0708ed298ab3154a4392d8a9370144ab0809525b9525e0ca81971e35524e92493b4a9131c74133548798aa063c7f3c19b1df93f760a7815b1fb93ce67f68fd90e8a3f9a76aced51e7107ee0de81faa90b0f0c1f2547b86ae0fa2783d05b21ba064c8104ef99df23c1c81e547781e20ffa3f8cae30fe22baa7d7c193031e3ebaa3acf131e561d1479153b5a2fe4ed22cbc07300de165aa03caed280e2bcc3449108a8e73e8c7e487451f7d51a605e825f2de5519e1eb93daa8c7053c79390a31ec1516e00382fb1001445688290b10e8a4452a2cd93d20b5247e48f90b4a8af114427f54458e8218c431793af32c5510e4f485d2a8833cd48518efc81d703ac1ff509d9f461d147e45017a0aa3efc0c790169db73b6c82d5083a11e46440c78fbe93e31aac04449ed93e227b4841909ca86f3e8c0c79002a323464481954358f2a0cd22e4c46d08c61722a19c4a72a8a118c2268b3307de130203ac6e700e93c669ef93a288d3129c01684692f553be677c8f190322402a77cc1931df150a60c4898aa7471b84378849c894b1b8437884a4a10709d484152f985920c32971c44d1a76062296ec7930f224e8a853c2311be13fe60cb8ff8a12f0b341865069848a095c3364f6f810e3dba831c08100fa16527b7c0830b293c46218843f214d3bbe12a92dc9dcf3c448349063040e425a76dd2f91ef606447734a2595ba2b8456f8acd15e9262e4c58a251db63bbc7b74991893235c43808991104537669718da71bb236840c78da4a313087c8c4541b83b641fa77cc19f1df13c1e78381991ff12c865848b4b07362c6a588cb6716420e6c58854199c2e38da4f8c9f113d9504eb1b9208a3bf118c8ef540795c613445755401841a46ee0ad91baa7d700ac0ef52a1a6c253e495053e5a1820cba9f1c09b01794f5e12282570df54f4e37086f304cd4026bd880bc9f573eac0c7900899e71b946794b478dbe2d1a7b4d3d31ed23e329e9d879033e06747734f69b0ee3c1a686c6890d0234325b0c74116c13d9e7b48f6696c359645b0425b848e096a9e3c2e708094f1638e84a2a77703ecb85522f8dfe1e74ae295d8a40b0974bc0507f8dca633a31ec7ab0c7a59044a54d8790de5e12660c7012bc23f4224cccc10932361a7e8c7a70f6d3d060ad922e9e07013c02680491e813b8e01d803f00723b8a345d74329f241fa18ac3150f2e1bcc3454edd9e063b727b3cfd11ece05447c250659c021302788d06920c93c0e0708f109dbb3c4407280dd1e05361601d803d00723b7254dca9b18121a04602468b852a4812341c68b0d261a0c6c24a9b8d122a6a4bac6e712e94ed63eb8a2ea747046c6fc4ed581c23b5279ccf391da93da60aa8f689e73039479c50698416080c104832720d1428e04691b12c6a229a850d0a1214610bc85350a1887610d4850539d81a213fc7885065864e419283fc6350f2d0c9e193907ea0cb08141069064a183015410880889e5b03640718f2ca0eb41d48604a17a416285a6b8cd7117fd3f460ab8155029a3f42443ce791cee1e5a438c88710e25d229bdc0e32159462602891889547400c7898aa321494de642685f6a6d74dac884843521f54dae21f843122014d967a694d91e2540c6c128f4c9e2340c406d80e31e2140c677f80df20614d76700916a8e9f1d3c79b80d31dfd2b663e88ad89ed3056c0a78f689e93014407380889dab52aca538f489ae31a046b8406582aa01923a7c0db01aa3b523a6c95f0e9e1b1c3a6534f9ca20fda9a3d2f10f4652ba79cc0d71e714d1624796ec8887015c2218088a67305540d74ed381ae03747695323a9ae5c9a989c0c310ea5c6205fc04f017d4c460459634a61f03cc27f530b820a22d2982c70f33b14bee3d89152a5eb012c01d8857111a16442938982a5bf260ca3f94fca5a7111c2a592cf82ce165a964c53315254b0e0b89736a573223468d526b902e204c2fc926aa56b0f74127830aa53710dc94d52b3902a205c2fb4a5b886e0fb452d52ab8dc21bc42505287b04a557439a508981be215c43a9726a10b0424aa4507fa10a41fc10581fd211141fe842907f0402425a842c1ff041a0824842508ba11607f484c40c5835e4a1c062529f82ce33f294bc20d31c14a5629995072a5e107a0a1c3ed0285457e0a6915f1a3539561688e549b8714146e1528d8bb6682251dc5051475262e512819f13153c063ec85609db7065c0cc8eda944b3c0451243258a820c92944c191031e3baa942c431154149fe0a994d0a4fb4414793847921ed2c76102820920cd281e5038f1292cf2c744b35279889613fa93bd3390b865eea70dc6811b2d35666ac84fb09fa386c6f482bd07cd49d62c192c4a4e71c0c4af890708f666dc3a352698f5a51a292fc0070c621f6ca7d525b82de03dc5275259845e494631787170df5312622785590822312401680cea49b042ca3d4e7f80a239fa1f9c44d0fea) (ReplayFast.packedGroup 6 0x10ec82897492fa641320a1c7410b0e0e0c3e78a131b065494293886d01a2036c070874f09fe3bb477884b1091a041478781431e1921b61c187cf14261d042c38d832a4a21b2835c1af1fcf2294453888d25025c0409e4d83a10651cc6c180e126f5360e79c85272ad5284ea2d948c90db3f9c1c18527142641ac23a886d1b06053c85189e91e6a173425a8c9690db3f3ca7a886ca0d744e42e54a139dda360c77e486d90da284a827c3830a4e4644a3a8edd1baa5c3c9e394731c1e4164575956b20d5383e3e785ad0a7a5d343d795ae9bab4644293908f03223ce46c1c14f020a0a0e141813c9af315042a583f72b4d283e5138b4f141d339e9818c209187360c6738ca1118635e21c1cec50705191e2a18ea887070e0c84e864708aa5d7a323d09d070643dc3238dd52e0a601ca7081732382413a6eac527070642746ea8e0ea09f4f841f34dd58706427482798068c8f151429e90f7213a11541c187411baa454c6f395b52e0a623ca70864707465ec42da8188a2a71d0484e845521ee37541c185271c1f601c0b681732b4937562a38527261e12d489e84630966537496c8e231c7a383ca608dd4a1ef43dc84e8383300e05b40b983e722a644f49f051538a4e569287bd09d070643dc89e980702da4ccc88999192b8d43de1c1909d096a151cc03816d28c542ae07798eca0f741ec1738fc6a13b44541c184510b3205c4827c17307ce05b4999913d0ace0ed426690f6890f2204446898288d3149c8a9944916c23b447f6905f204a5584a608f6487070e0c23485470a9642743fe83e7090e16240dd8d1781d2130a234c383213a1ff41f387f7090e16243e785870a4e06ec76380ef01d22014a918d170a1a11a4827927d2155345e3e78487070642743fe83e70b1206ec07780e90a4e3b1c40295230fee56bc29e853f1a2d548ea9194e90fe1548e23a90aba1563c9ca918f60a1573f144c18feaa13b121c88a4383879e121c3e7909d102e143440291150fee55ccab68383215656d4a7f99fd28c542aea2c914d0fe142761e783cb13d2121c3e78527213a1fdc82d8ec7218a42ac88290b1100a0c94a7a82091f8a3fac01d804b1306224c4469231114a13540d955b99cbe0cca3eac7d5102a0c92ad9cbff04f22f32aa9c79b29892af60718abc99db1c8c6764a838f2a2a0aa65c7852995285e0aa8a16a68f1c149a342f18f5a0bc2a9dc14d2aa552c6077953aa827045ca584e8da8263b9a73ec16931b12c0637a8b0088cb1194cb54db58b063a32584c7871b692b4635a8b088c83014473e446b88d62b42055c64101550b7e22882dea4a708bccbe4009807a002288ec16d234d34de3cf8d3690a7039442941d5840a0752730c72124a5144e3ec8e6088d3205c28984692b65121e76285890b0e159c89e9333090e014cadc80ed1bd2133488e55b9890e152c2a3913d26661624ac58dbd099a159c88eccb3265e0f9c1da90f7a23a4f84a2c4487a66644f426687cf0b12161c2b3932f090e014407684b5096237a42b283e70f1a36d41da95612b71121e3e785870a4e121a1c2c38507cd121e3a08ec71fd620147e29579130658949878487112643dc96c88fd095e1cd487f55c795d22bdc2ec8aeaab8b0eb4a4655b9b23244726dec3171b79063604b818d289a1434adac79729fe52c2ad9d4ff283a0612827d04f310e5074bd155afa83a0622ad5cbb9178e17645dd55a780a61504737511d95d22bac57b85d915d6447457b48fba0a223ec82655a5a8b2416c7e29021222a42aca778101300e06bc0b388a5332e3faaaccc04f246542ae07080e321550ece1d9948cab2f204c402558b8dd61bd4265558990461e94cbd557f8f621ad4400450fad161564287856490fb1134bc642a184e6031e06b80c710fa0a82abccf271f8a3d847f586a71305518e3a7991928c6416aa57cfd929aa3e8a0c6c81307560632773c6f10dd2131a0c6d4af03190c9e1938ee6a83b2064a0e5577aa46260aab5c983111a229499c5523911e52ae9409926a93f43e4a5590a482ff024c0bf544181c23d02a19d87b2a461b8ca194f4184123d02942d441293e06ba88bcf3b29b23c2a788cf111159436e40994ff012e0eac0c647f388aa1fcc2ca48b59f8a43148588feb204241e408082e7116921c606f8870a0b3441c88b90b2a0171cfccb697ee9a2f44147e28f6121fe42c47f5911301ae4a1231fd58b0c7d34366868d169ff35a6cb8f846328493f6e31986310de21ba4d004d1d9a3a5c7a7d6c6df0dce0a4257ecb4b0e022bf27c6d0db203e064c82c4f7b9f5a3f6c7c681931ef53f6e7d6819d1ff13eb67d6903d031e402a7e1c15b029e3f6a758d01f1f86063c82c4b4d9d3a3da258dd1651d612c260ed893c948700ec5214afd969a2bf45a58b1b136e2c22ab3c02b039644c2758c4632a463ac4253555d81da4df2a9fd05b1e4e06448104d179a2e3442a9dd6512a9154be22a96170d7554b61b083e8aa5750dc81955198f020cd2a83c0d901ca3d32144c2890141535e06e80df2159278e4f19040a78f535c8c852dba5b63f9e9448fe71f013db686290791f8a424c0ab93c69da73bb40cd8f6c8e9f3b4c3a754fd833e06747755463a8c63faaa7ac155029e3db2a78c43b086a43c2a77c15502b63ea2a74d0211f8a065479354dd8e3a467c0c448bb91765c0c26254d7a8ea))) (q (q (ReplayFast.packedGroup 6 0x11547078de71cda53fc03680fb019206140c3838713f9026e2a387d5109d00361c1809b0e821144006970509fe123423a859902ce05cca2497612d1e5494144882b0a7a11a66f3848d092211d423194492e9a11a432a98c10ef202d4257825a90571d0404d84510706549400697612d1e5c142cc8173051213fc2468475289244e42e6853da6b611a654d886d20bd0a2622884ff092212dc1d98de705110ece25b849122721734409828985120f9a0a1c74f250a445a059c88d114a4e0a04dc00d2e0a050c1c183b30a82151cc7680b329c2172c04d80bc816700341d98cb328e600ec2a3905925a6464476e93c702aa4644ad985ff215a02cc88443b3801a050c234853d21560e0c006814308d214f4b82825929c215141d990831b7a475ca03446987065c1441594e10b9602f4286809b813616fa0a1c469196651cc0a190ab2322055401d800d02ce6494969854708ea149c2cc842d2b66464482c926b0bfe5584856910921e643ec76a820b0839050e234800d25a6151c659905908ea5c14c76852702864642234c383141a360c8558545001a11a41d9c805076649b2234c49b092e36f441485c521b6420c2344dbd8bde17326c3c195211d360e506853d870651d42a2853d001a5c14c768edd1baa16b4ba688292b5d283679c8a0d0706125c23a800d0a4e42acad990592322053c025926b0bfe5584856910921e63b54105843b007e107491890fb1126111c4c1968f28e52836006882a93975c9c7a6486b9fce4e0a415d4751e72149cb8298ed23223b746ea970f28e64f1cab5418db36a307205ac5650a1a1732006c589001a4cbc1c19443001a42ac415800d016a11d43e78a1328e651d40c690b51e9a152c8548e7929ae5c9c43c92131b7a42620c6c18d2e4e52ac43b482b801a20ac855947490570034415936b1e7202d43e78a1328e6149ca6b886b21523d34486c9831496224a435d4d7001a20ac486936b0f9e284ca398f39029a012c05a84750076149c0c689cb221244046e28863053a21acc9349cba9ae0e0c3e78a1328e6053401d8745041643eca8a886f2e92383c847490d8f9e15943bf88fb87b22002415cf390706003405a87cf142651cc2c485870a4e015c0a6804b007620ac85690b51e9a541c21f8983112621ec918972703f25b84a3a482b829a012c23a803b031a035cabb898328ea224c6c18ef122110636a438f5c816b1624c0b400d8b121f3c2c383830e82149c00685410a8e152c0c69191121a284c3a091912a4a11d424680b50e9e41145068f0b1f26417c8199051209a3cec105841d11f6106c0908d86816b464473f81f9208a28347858f9320be40cc828904d11f6037420d882b10de048405a490da8ae03b4ac585d30f5e53ac993441d809e217c03488f312061072415c04f1bbd06363a08383031a00342a585470f9e20aca2b80ed2b1636f499385d290db3cac7e499c11ec920ae3a0858707060634a9287cf142612347718475001a152c2c4882b1f463c4c85490a5214205540cd80db009e4d9473f81f9139520ae3e78a13091a3b8c2a5858910563cac7e4910121f205540cd804f085e66740fc829d1cfe195c7b2482b81c212343e78a131dc611d42a5852729e2082c436882b121a013c42b885f11f223cc20e8b439e3e066c7dd441d87da547420e490d9f7a066c790486d8a820554a778df510d920ae10580e12b32152c2a087df1d5620ac436c7fb29d520ae0708f412179063600685470a960e0c3e78a130b12161c293818d0b96174c40b8dbd264d02ce9b580b2831b4daca3981550076416423a8143092e527c0c690ad216a42a407185ff0836625a0c6c47520b203840c69109220217fc5a1418da6d6082c3a290fb009e272a0a1d36b28e6055401d94751dba4f1c0a180b3215a17fc7884143a21244042ff890c8167082c3a2959921f500361c187cf1426161c3a08527028600348c88fd72a4a20ac2468a0d00963c2c7c9905f206641340a6898304160374968400d831a0e0c3a081431056124424692fb0b0e54943e78a130b12149c436800d029e012c7d18f13216a42944c180db033610ec44994af138e4bd416d906704020c4c843400d8b0e1f3c50985890a4e03840a784750e8254940068f2b1f92066c835400d81c2053c02587412a4a1234771847504163b447698eeb1f7610ec42f88572502223409e800d01653b4e0a7804b1306066c449977d1e3d20ae3e785cb0ba617bc40b850d0f5e20ac2b294ff283a12bccc64ed181c2053c3a0952508ea1234768906b1dd53b4610580e1029e260c97a888d087622948d88f1e90db284ca7a8eed1fb2036c5098fed1da6082c43688ab236121b601c887b017e3f9425897271e6506363e78a1328e63ce40a7804b0a4e260c449818d209e42b485a80e3087e271c12c9066831b3ce429383830f9e284ca398983111a2294449803b029e050c070886d1e72012c3e78d831da2442477885d30f5e0632778c49721f25de4101825920f9360e1058745017e48c487d843b293e125cb9c486d829e51d49e391b082870e0c3e78a130b12161c29381431fae1d048c8952510da3bfc7f78f831306223c449928110f623f46c1874f273a1234258902d0e6a40ba6c1d74908ea515c07694a91e6d21b67ff8f0b01ba28347858f9320be260c0a6820b111e224c97a80bf2502) (ReplayFast.packedGroup 6 0x1812461c8c318c5191e1d1864691471fdc45147b38ec64cbc3d94647875a24e44f487cf0c0a0b3c40285890b0e0e5c4cd86470ba628a44eb8a891427424473849d78ace284c4eb4a298e2227f2509c67b0d5a1ff45148ab114f6284c64495bf1955284e0928a131f412ac63888965265e4b3253dcc472b7e31b2509ca13076a09cc8b98f2e94531ab435c867b1ce22b04adf8a7a93af330c64184d7024a265448c851f07f2100465446478b0e162430289390e222ecc4eb8763255e13e49978647173a2e145098ad12e29284ec1487051819275e30285891452284a4cdc7110b121f3c2c38b3d13ae2c8c58a899b1662284c3b192af09f24cbc5828de90112191cabf98290e0a2d5a509c7110d5a39c427c80bb3092554437796c904c9266e4cd89fd8e621d724cdc67b0d5a56fc5ab493993d23082451c7cf2f361504a474605874618123d9c3572c1518161d686048d6b176466f4605801a0e5c2b3948d12721ecc5e989e903522e5c5fe93e71332216c45086050baa2bc409281a31f8a05dc35a47b3801a2f4c0068b972596159c1cb800d13d2228c49c8bad076a2ff43d282c3194626849f38841132a263c48c91690f660dec1fd876f02ee17542908c97024a2d1249cc00d13d23062451c00d1835227e16181a3113e228c8b4899b187522be2ec8bf08d0733842ec893919c1191e1da92ca883b36b46d28da11b5222bc6d540c9acda2ac2006c00d0192093431786310e820f5c1ed93db31d21a0c4fe8005007e18bc31887410a4e394c7428e3b31d23ad4103815b000235c426885ff083a191c76549fd8e824f6c228859902ce09f20a1c1431f5103261d880c881d7014407549919ec23fac81094c120b51fc6211803487671c8c1ff428994263c8a13dc70108ed0326006933307b60ecc06482530ba644f47638f2704f6151440299190fe109ee2e9905b2662444cae395ab19ce2f345f581911b11032600683db0766032413d85cd20b63b1cab0943313fa55142538f270a8e11345998feb23e6315c810427b87ae0f348b98463102e17bc89c97e5013a0ab439f827b09821c542a48cfd051216243dd40c988c600341ed83b30a4e03247b0905b16c2151c2a18feb098a53044c8902096c3094ca1940c988c603242e68c2f0bde130c2a58549001a0f341eb82b3145d284e2ff8fc703363ca2506c5cd28b127f637686df0b9a128a4c8c6ed0dbe094cba684a291f71c048f289d290d71c0491444698f9e162416f43ff8e02478c4e943b38e820034228952907660ffc1d284690bde0622234cd7b03110ffe1ff800d0766094c3a0845107b654a423a852711f6020c0a5816d0b1211a4c8c8feb1f8a3c9c82d80db10d511a612987412a52118c24885cd102e30bc3618469096e5f1a47dc00d08a20ffc1e683d701f24f921ffc00d02ce114407c859902ce4304029854d079a0f5c1ff850f8f020cc21d9c3b3058e0ecc00683db05360e5c47d816d0a1d23ee006845111f603e4860800d07ae0f34197450fa2724ccc266856728b2571c2878af491f732cc00683b307b651642a391392666571c889450f8e02208c4cb899912be216c3a586030e46300a1c1c7230e423052006c00d289a0e0c006878513fa658c2288a0d0e825494a0780050c5e18c43be83970ace143c5098ecf1b8204b421d8b61132223ec71d4b619c1a012c6f98013000a00fca7a819b2465284e37486f10a8e52dc32084ca941b284cb474a078c5e18c43a08b6131d127f63a08383001a4f7c3be86e10c6254bc7b18455283e451c31786e923425884a1e89e90ba6272475c8df888cb0b9c833409f9eae09bc1398f44801b0e0c04f800d02e2601c23287cf0fee27a42e985cd0a1a119ca0e98ed051261fc38e89c929ce32d2436d0991fb2457c7d14465801a027c0b88465300d213e7db8f1d032a404a242ca071f45027e242800d013e601c0b983e70e82115404186c3185e4f82415c42922c91d3e5ff827919f512161c183b3a2720ec42e6438781262af2192c0ed28ad050e0cd8f1681f752d47d140b58bfe06c2053c5bf08e6395a04fc09f28860e0a04fc74101f6003422a8589016a027c35f920f09ce451a04fc3830f9e00343fb80fb09221ff404f8e0f1bce0a24bea84af014e0c941f340a7842a1f3ca1a8564813f0e0c07d848d0e82003403f87cf0fee20ac242849108aa549423a87fd22721734409809f07661d3c0a1409f8a96151c6bc809f2fc2029a04fd6df013e35e207dc00d0fee16243e7845501f60e1c232450f870644e42e640fb8f9e00343fb821b01f6272414440fb8a1e151c2a080fb0705143e00687cf0fee143c23280970511143e1c187cf001a1fdc41587fd016a11d4427886d1c1e0a2428780a52aa2131a436cedd02873d9c62a8142909f1f3c00687f708ca0274144482ba23a565c93643878512025c1c340b5801a1fdc05a87150706125c12c86588d6b325c2e644658faa0e0a064d7ef0a862b3a05ac00d0d6a1fdc2c48455070602d402985410a96022423284e7019103ee4f480168193162402980890a8e15043e7838701f6005c40980c92b4d0e1e144809d27750a266f394ff030e06141c38370816b003435a858908aa0e0c1448e7f09ce37ac04497770e9e1f3c4d98c551c1e27a405a4289801a1ad41c182890fab44e429ec9e90b990a263fb85890f9e)) (q (ReplayFast.packedGroup 6 0x314459082c9061a042c74e8b1a96432c846004c51a07a3f7c7a880d516aa06ca590cb21073a0e7c63f4c4b8552311e1e083e4988b201c40187b12b3d09ee1ce827a963725a4575449f893e2c6a615c39d08ed040e04b8e9d30fe042c0814b498fa25e6a57ecafd16912dae8868feb0a6643fa5b2d4df228101ae582806b0bed1fbe299890c8b770edc960438b85721c444bd826718a61fba035c38b00d62d947bd9329102e11b42de85bb0efe1e1cb848cd70e3a12cc7054b65a65201ac2668ae715e22bdc8cd8ae487170b1c1c5932896c743744b4d05b033e3c9a1c5d5d1071625a486e98751623416c0ce8fc492d301ac1c5896907ca0aa4b5c90e692d32c1425984ad06ae2c142ea84cd21ba0ed41a5831909f22c4457094a115ea0e6c5868701162a1a044b44b1f8ef25e821c5c2c70715148eab0809d0a463da21c5c38b07c52b6e67b8c83073a32e21c5c38b2651290639f925889f332045878b6307362c7a1c5c81709f21c7458283e909660e2c07c82b309c2044408581752e1913e60358cd709f20fa4725880692d32b6c65e472581e6538227cc06b08da335c26683b5102e2c141f485d509660a6c07c8a4105520904a768f69061213e48cf8add0dfa2d94392874b12d2448465e8c4496cb2d8c5b28c2b182d2d9e04099ce96c31f445174b5f9192306a5aec00729f52d56a9388a4967703549894b2f8f4a1e8c3d38c8e95535f2c607406b928e01aa33ac34b195901ae035932886bf4ae4452406b89ca01aa0edd3ff0f124522035c06b1875040e1a5909680d701ac27894e109d61cc440b987f0e220ae46eb897b2faa042c0ec909706be5c32035c4eb09e25384b1488170e220ae46eb897b155204442ea84ad00d6076c5b0970c80d71c4415c84f129c2375c08c802f0e625f544bd96291ed213acc9681df0626020c629821b0cea39241f187bb076a2a543de806b1456668ca0b810316be442a035cb3b165e2dac5aa8b6700d62d72622c103221930ee398846d0e22382a61cd9130fb61eec3cb4c3386aa0d4c0444c2b8f36514a5b0c35502e92c0e581993b187120464088c7096af1c8c1624b4b97422ea42008b9e8207040c693856f0ad235025a2c46d0b79273e384977286cb3f0c4e78fd486c70d941b1469b840e1a6a599c23100692c1682d910d0bfa444a560c20b24612ac640b92229553205c23698e50e6216dc08c998c954f53447af4a898e224862542c6e50dda1d8253ed65331d129ee3ae88df228d275e39884e513ae28d2512cfc71e52066c82e44f9ad72289204dc0bb09f2026a514ca291f1e3c240ca8ffa806f1cc401b4a778416080c0fe906094db3cc41388f9c945328a47be81911dd128a60cd818f1df5284e39689fd8af231d24b3c6e90dc2650c3ad48d98bb214144b348a388aa11443af46478e62132a2bcc45508a21d8a1b3c005087610bc75342a583d60cba083c7a10f3e324a04dc70f0c8d00664f481070f9e026c3be82a5100250b437486f10f261b842c4836705721d8493d83350032151cc9a88a286cf026c2e68ec4854b1ff4afc41078746041c04d86e9239a041c89e81070bde161c04d94670ba60eb40838a6906ce325c318800d181e287c3be87cf10020a94a0f98ec86cf0d9c6f480bb1c810a96a3387910de61b843be87cf10020f9c33d97f3076a09944a68565082e47b2083c09b0c5e00341cb8567020e34b46be8d731ac21e94382850525de265448c85211a5a2d2409283ad193d041e04d86e9001a0eb4a3385cd291a39cc6f681070af23b049a880050c5e18c450f8c0f0f8a0a922bcc005007e151c2a180131c0e592c751814d1f2d0a9669585790bb235b428c8d67193a0b0c628409b8b0e162415288d9013600345fe49d7af8e13124a0d2452f7124e60288057098511a60f9803481370e8c04d8469054a16242c388d987ae0f348a88e0488d327a415285890b0e00344a088d9072e003423485d51832306c9f3898f224245a45d688c907f511a61cb800d0b0e162415283db079a24e45348c1918364f9c4c7912108d223265d683b716fd11a6464921108d24ef460749399272250650a8e429273306460d93e7131e44845d68bf116fe0edc42048d994fa38c2464d0e9208617fc87148a38a1a609a421c8231e8620823d9c80d0f8a4e0491c46b58dda11cc83f96850ec11a0e38799368c8f55443b0436386c60222302cceb128115e667286b519e90a96152809b8f9e026c1ab83c3255a57a43c0988c81371f3c3fb87fd01360f0c2bc42a58c0a0a942c487b311460a961d689390c8e1f3c30282cf100a0e5c1528683301a162451489e90ba619ec3fe8ab11f8a431446488d9184a210c62548d9876e11dc56687091909232663d8cc910870b9ccea468393d216245428a1314510a96302871113fa18144f489390ba6191c3e782cf100a16242c3800d072e2ac434182a521221ab435c867b1ce22aa4adf8a6c854b1ff43ef83970ace4f9c8588fc5218a26640ab820910b60d1c46c88c9054a561407286088d071ab4c8189e90ba61f3c16788050d062d2c6848ca1186635d2341c9e93056159c2e9867b0d5a1a0cc8187cf059e201426689d7108631146158c3318d5210e2c485670ba61ab434183b7212244f47388aa7108629da4ebcb2f16262d5458183b706f11a0e89e8682933744cc23f4939946a) (ReplayFast.packedGroup 6 0x1804cc8901c818f3cec063902881833cec0609028917f37d4711818f1c791e363bf878d0f0e1e4445f4fcb813e427c84382751e993dae3e797c10ac11b9e37392c690db1cc498c876088cb21b42328fa29ddb3dac0c78fca83233f3c0c88eec9f8710cc21c90f09f5740740c88f249ee7204ca268ef381e23eaa76fcedf033206847b94edf9dbe065c7794fbd902603c4a268d189f5f00fc01e90729f573d94c3541cb839663e27d2c66b2ae13e86448852493ef1f9c4fb4f9d8fce5cb27c2cf85033a3fc27cbccf309413e3e4bd933b2e9e01d279fc26f1e7d3de63ee8a2e854701241514ef78c0210dc21890ec9c8f2064c8b42a384e60a8a65ac6f119693476125825f0df51fc649c87f1098523ae2ae80571c8d129e25398651a3a61c245ec8bd11d531fe63f866b146d3b9677b8ee503223de277bc19b031e3bda7c1cf831fdd36a66d48f8e9f173e2c8298439208d3e2e21e84372091285e50b920b206e055c0ad8f8a88df18c42374f918b12161c04449f18d5227c27c7cfab20753e3670b8e2c83930724a1f4f859ee6064c7c24f3f84e63cfa7c1c1971f053e260e2956683930724c184f778c02485a6d4cda9032606747bb4da99fea065c7c44d879b52361a7bfc43d10c93df68028fa5031e40d236cc137026a523436c457f887a15fa7a3d0811e8d3d96122954e9e2f3ea480381951e2d3d5e7ab90109ebb05a4b7f4f57a92e3ec27a8c1730b213d1682b965f1e713d0e675914e9e83020405e4f39a21a443c7e08f250b5a3cde0ca901c9a5758a409a8515229925061db8941336531e63df879b03a109c6138850b18f1308e80e999120ad2c0e675926690bb2c0c1cf839d184509c6695885c818f09c4063446588ca426231fc6ff0c7d2d1638e8b4504cd3cce2ca86269e5f00cc2154f23876a64c2790d0ef20c911a63ed8e892df2109423447778f36472a03dce4f00f51b264cc87a727161b243bb4f1f81be617a6aad62929c2355278ac689245d1ece31687b29e231efc5644f0fa0823c6c0c890109aab663c6aa89e29dff001c77f4d9d99664b6a67acf2721ba06847e244998e623464b8f8cf4882b12646ce43f187e21052786c79b0fd13c269e8934d2b7d3bfe1b188029df70eb4718952c999b1e943cd8ccc9de31efc7704eeb8cf613346604ee983c2544a771c7bf32653b760448e0514a13b562818dde9da71f44a32880526c1234e4d0885928dd14ee8af83410a76234c1f6965c9da3268442c8c2c9d830e644cd42dd929e1e8437f868905ba299275cc39713a53aae9cb942e9d4f38c41f34c7d873e0e7463e48e791ce628a240d2ef131e48840bd85a30b421b6c3ba84809cdb1cdcc30437d876e0df24d4d245135264ca3c4c7891005395e06c912929513926c2c83389c3b11cc23882990069383e86c8fe10a62437a703c73133de51341d88c912992324c5584e038e4e3f8a352c72d0fb61a94bf384452f2d0ff61fe898e9bf31c043cd87230f6e57cc4cb899512ba253c340897d0a5a1fa2330c7270cc2140ca814ddf8f4e474a6ebc80b0f4a140c9f999649bab540c4c94dc5802e16e26dec7cd0f6256726d6c723198136ae50987609b5336a40c981971f2136a67bf819d1ff9361e8078faf207d360e94492e09afb0a6c1ff4d55834235526bcce1d1c6d35d6b3f8e2c9ae71ccc15598469ae33ec4820818f202135b6a4694589acf05ec4b7499b876e266c4c24d2da5fe40ca413c39d0e02209a695c6c7104511fe23f91330b7534268a2902299f70494a39437db26644cc1be4b119622437267bc5cd1ef51b9637286ed0eb533d637a84c699cf1e244004ce5996a16f2670cf151f4a06548024cd7841a457a664d2d928d132f6a398d8728e932e67f590c521624c2c8104cb5902e1b94376846730d532a6298852d1fa532868a895b8993f034ca684365a0ae0d9480e4c9983fe08248434c93838e3452648c2b92b05322e5fa8ba507362e3a642c9d319074f9c5e94c7f88925b648a34c7b800a0fe49554c75999a15bc6624809901215cc2b48c989013322c2b78c90894b00141fc84a48d6320243584c71a4b208bc9fe4809a0ea2022358d07520ad1abe35886af01111d5e22597d88ea712ac3ab87532f8d31ae7ff85fd2045318e351957098ab1304bfc84c298a70b4cafb4c51968e6122625c4e50e625c94b174c3b8fa22d725a6c7d12a32200a5a2d26b2a9d2c6e15897e4956703e43ac8d9291332d1cbf34809a0ba17ec82a467182022264338417f81a605fcafe94a886cb3fa462b8f24859b205c23690a71511040e046932280d73b14ae88365020601acc7290e480d701ac08183651f1a2baa081c1030311077629684330afd040e58d83652d7a01acad98b4506c2040c0ee846d0b6e1e5428a957d156645240c291df29da027466b99c51eb5077655d936903ba1a7c35982cd00f220225a2c06b06ca11b42db85152c522d3258dc06b2b660ae4a3d4afd8d12338a1b2c06b06ca148e4f495b286cb17dc1b28afd0a4601ac40b95611df22baa57ece030bed148e1b2806b0bee2d149598c3b0efe1e5429181652e36312c7bd830d15f9148e6288b1a86cb0d9403595d11bce148c575436580d60d92628cc0115d60e745d34365aba20d94088971b169b2d345754365aba20d9458d834b16412c6e86b903d02ba31421b2d5d106ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3abc5228df510be415c7c9904d0992414267bc1bf102e1cc467284e509e23464703879114e13396398984698733d2c5d04c258e221ccc63892529553220c9234a7181e6614c91b8ce4941b28347c18193033a3dc2522cef71f1528368158f9f031e4002118d629037e08c42ea948d0bde29547d58f448fc7305c60d87bf20691586318881708da51f22acd3292b6508c60df878d132208c408e85ef0ba629546cc4231837e08c473e83e904be092c8b88817017602e46958135026e5234b9f8493005e04340428083233a0fa412f825907ce1b0c32a83c12b66158485f8a550fc64442118c78d1cfa0fa412583e7132208c41e0884922e2205caa592228463156409b8083046126461d8914b026a62d409b484980fe020cb24478d82163a722acc631102e34ac09a85a90926043461c4231902e119c05c8d2b026a04dcb428031010a17bc341842b11165584cd641bf831208c42ac83dd07ae35b4118855907ae0f741e881bf0f1a2124a268c249093062467b47b98d76361c54d900e8f1b45c49b9802f021a1ee20dfc5f7046203c42ac821d07ae0f740c482a9048a095c15c96271ef61e3418f81bf0a8e155c90785cd22fa3dcc50686bb0966125c22b478d83121e34409917d141a467435d8d8715362aa23c6d69b031226422acc2310f1a29149f480f51b5e524c2fb8849046229141ed8a7101ea63b46d78cf50ab21732538ca45046203d46d793e914e21e34a49442388462eba612c73b0bea411a538ca45046203d4c768daf07b621240c485f704ae3094419944f1ee612ec5384a459092062496d878d07c6094c11849d781ea2342424c2310f1a0aa4159917113ad1e360c48231079a0f543c68f7b148a34a415482b3049e095c7838f0f102a21246538ef29e1f095c0c48f7b1efa17348be8f73288e1cdc3f18d869e0f062452283cd07aa3c3c40a88491e0e3d1a787c189148a095c12282b301e20f341ea8f7b0bee1734409917d289e3dcc506919d0efe29d425d84b3092e1aec8178457028a02223c6c231079a0f540c4878d1ad915662ac8ed98e3628323c6c231079a0f5415482570f1a212476c8f0784ae3dcc4194ed983121734783478dad3645c40c485f713221e34a46827d102620cc506902f1ec934a615c8230948b0f541e6898a93af29143c68f79291a40da235d54308c64a3c4eb4231831208c42358ed9200e3b641188d289dfb2d1c4264d298312262c9f490051a513b66b13846a8f730d4c52287dd06731ee419c4d6d9dfa3c3a2b0c1f70fba0cd22acc719105e45f43bc877f0ac212b42ac990c941b172c419449584c25634133446b846211ac244c3b1200a4fa41f4446b88d608c40c485cd29d111ae235807d026d11ae118846b076223440c485cd2a7d11aeb2f83e8884705ec5f942318462108c1d882c70b9602ec23591b3290911ae118842307621222211c423092a0f642358189141912562118231092a4fa407783cf1b5e524a24ac42308d608c440a818907ce212424a85cf28b11256125825f04b20624a2c84932a9e1d846534423892a108c501c0ef23651256118848987860f82235ce7d08d60ec4a278ed907d111ae8b8823108d612241e59373249200bc086917f30b21f5c19c448988d6097c73e823103120f9c42484890b9e35b42e78e7d102a0624762902130d645dc07993288913092c12c85cd1cfa2054762948d0912125482d90b11f5e43148868a03220911ae73e8423a90a08c623580ef1b5e63b473e85f7031241244098ff9289e513416387790efe1e042e58561205e046c24984230461412623580ef1b5e46cc73e8189209209642e688b4a09311ac73e8d2983123092235c46b03120ec4506846b1a52589c1f34d29876217dc8b88189209e264629385cd132120ae014813488d717dc824917d1ff2204c1f283b507d20cec0c4944f289a0b1c3cc8a751db2172c59280bb092e124c235882b1a5230cc35d82310842361c84184570e3e305c60785672f961fb46c65049831233dc1f29049209f0f04b4d504987d24dcc01480230bee1e348b881891e0e173ca46848b2d0a02ec81784c5084230ca822d091146a02f27a3cf7b208a3d1a823c25701e24accc35846327ad280e21e860114062ae2822c5cd1af140fe0a4802f0226572281ec25f25663474231986aa0775c14c764edf968e33cc2624ce19dbe338281bc4291e012aa65548c06846302e4231954f098a08c402b80348fc72a6c60b87e3206b306c5bf8b971dc22eb2817c4bb2f593d1e7b285ce99632b6c8f68bab073a0e646584f3f9e7e3d1a816d73b013247c27c2cf8521a91fb63df95b10fd940a6a26871b2fb65bca7c2cf852135403e6408d709ed30f2c7b44fcf9f9e440a803c3d925b540168be88e49f133e240fb4f858e8a43827becf851ef92d0e5a1904c9fff00ec01f8fba9ffb1f3c3d789790032200a7fdd629224d3fd68648fc905ce41f277ecefd32723ffa77ec193033e3bf27d4c7dd2b71050e7d4814304a642da0a1c14320713ea681c819d1f513fc651a971e9fdf4bf481c4fedafba3f924c6c98d1bd6201a653d8e92862329a7f3d3d9032e3ffa7f2c9e31fbf53f478581a11f253f560cd8fc09fa7064c7c04c258b9a3b924f6c9ed327e41e47e290c505ce30927e7c74522213b967e29021032e4372557c151155d28067728a009beb) (q (ReplayFast.packedGroup 6 0x16b4588400f801206fc129800f25b5002600480a11406589c0454099b0921d8c3968300811706fc04585f1021a158c52a8c228117022c063800906aa043405081bf102e0f941d8945901320bac125908316be0c7418f949b28550c76b899561051d092ec03824a85d7410c7db818f2025092ea2c8099202e17bcad98df50183295482b40998b5229c2045c5d5037e0024050810d018e092c672835506a603ccb428493005600840458099012a5c2c5279255085a111422586a530b23c0c3a083e519220e5c12c83b10e3e528ca95809f14ee0bacb2680c085d72ffc61e88c3139e3192125cf7b04961222063c1bf021a00241e58f7b0b5602841e0969b0632283418e83c3076a205c19383391b52031c8a5917d05d62d9c84187e2818f35c43f1885d053a29b49ec80c685d7283419d80bd00560264175917d0e36382413142eb9ae21f8ccc78adb16421d142688bc317120bac56343399ef603ccb4284931b2600ac04c84b32df2494470482630e361ee2193cce506aa0d4c079968509d65c2a086c1bf0b5a2c4400480a1037e3a74011810d04be3a7401185ad0b6a17bc19380bb093a30cc2268558864f538414b8558821b03cc39284e1186502860048495014245c49b9802f021a12941e983530fae0ce2050c4950012028496d83d30cc902860df8495001216b405083270ccb0f643eb8efc892b002424a84a527d246cc1e983d901d2589c80286459eae213c327855595b60a86150885c894b0024b1392db092b00240df91950b5a12541ec8cf4892b00248ca8327801e06fa050c3d31ed100260df8009014217c49f483c32492605439e8847276a091e0b1903e84631d8ca9987608143471c004406b885e10e4750400f8b5a6462004c06b0baa06fc11880a10012003c123921d22965f4481d93e9035245f436283272e7640b438d802b1b9d0c9e67084951e89091e0078009014201ac90e93e9035208c40df88170baa0f8477283b50b56091c19380ef1b5e63b4a4d84a532861b0c8ab866918fe199436284650e2e481404c9741066a1e0432c44a593da51cc84781971f09119636186c522ae199492843279dca48749f48f5704c2320465e86c50c8a53cc7cb85d2848f3b9426695251eae2b6c5908a2d1901003e1d8823100d602840048247243a4fa40d481bf0baa40ec00780ef04b2092c12f8daf116a174c24b95b3094a0c9cc6285610d850c9e3dd86c5064e11947e785ef14a9129660b8bd318364ee460c400f837e08c403580a100120f3c123903b243a4fa440b85d5219e3c5c242884f1c82039410484a508ea119c38e84a11e7210f40af84950d861b14a7999a50c6e361413286ef31f6016c465886310c209cc43788b71dae003c79e44a5801208c42e994e8892b32f460b87e71e5640940ca8fc8848f48749f481bf0baa5f442368e4d265e12cc2f7806f02e2205ca5382468013028403593e9046206fc40b85b50b5a16cc25280ef012e3a746d798ed00460024b4495610aaa4024163921d27d243748828fc5221a431444c8b21087a541c17286c329e63db424a880893db305c64099549133437488a8c808aab06fc40b84a500d64fa474e802300125a2407798ed0b5a16d411884b30bde481416390dd1f8a44348628b2120da2022004c06b094a63640a580ef31da06fc2d685b5014208c440b83cf04b2329cab08d1d096644148738fc51ec244348589079218a10f4a83827305ce0022252c06b037e08c405084a50b6a16b4c3f8817113215542f7992e91334f1490e80e92c2263b40dd8a41081a624493e9115327e33fa2aac5b50b5a4f14c3f921d0aaa103493e993f1769155690e951f0a4e55e2252c1bf0b5a0284035921d27d208c4be88e4d09661294aa088170e3a663408b8cf5094a15549f483cf065e586c0fb44c9873e0e745c344958cd63c02050c1bf09920284035982b01de06ec03793e9102e125444c96850e2200ac01480991cce098c31781de9133205c91b873109ca346224ac3b10496614c244d2371561028624480a0848f295479c40a18142132403593e9037e33cc3888b4704c24cec0e381df048e2264c898f8f0ba61a64705424780d64fa40508b470e2233cc264921d046206fc726932f00de382c2d4824707c10a861db83df073e2e1a123d3e904c24cec0e381df046a2d1c3888cf3076a324434e97890cf6125401a83f7082e32c47ab40a1899201ac9f48231037e0f3c72089ed048e205c2d58c2527d2390438882650dde1b9c07b80a11e2e121458e884f05423b5c79881951e6927b64f68247848e2ac24f6c71120fe099437786e71c1601bc99744c98992025c82246c18ec21d8c39686c0899333940df85ad046233d403598f1037e16d42d985ad04620ec41e7921d27d2205c72098332c221c44c3f873132222ac412d998d081a132434e91a313d913263dd959113d901ae03581bf099216b4118991880d706fc11884c9148a3a7401185ad08da17bc40b806b04b2329c68e84b30ac61562522ccf70e6211b440b8d1d148933de2d6800507f24c14a7087252e3e0204b579208948b3a7401185ad0bde01ae2b1806a899308c496d81bf0bde08c467b84c9096603cc1f48259194e40f2264ccf7037e11b42f78231102e0fa412c83b128b23fbca959017194e2c740728d1d2ac212ec02d85630ba656cc50b8475092e) (ReplayFast.packedGroup 6 0x2d42461cc67166d0baecb182ea914752541458e8713212076b39868a880b055494c428b85163b12175c0050c5e2cdc5a88401165500662c1801885171e143be835705d60a2c3c2877d06ae2004bf9899105d627a430b86f30dc2614c13242eb86ae1e143be880113220d5c22a82eb000a0fe437886e104a6128420289e9000a0fe437886e104a62072202d3db1322039c002862f0b1a101470242eb9322115437486e10ec23d8c17589910b06182c7ed468b8de61b8413245878b0e602472d43bd96162c341de8b1285f300141fc87850f221e2c317877d04320be434546c38002001401f83f91c2a01ac42f9201110636cc6d095391b4919960008e2901ba369a319c0011c6603947144405938626f420089ba80d701ac00243199ca61014732431586320c522c4d89313d9161e02780491b910d8e002843708723ab2153c7850f160154c04831f1c71080eb50968281cf230c4c880e702e24cbc4c880e702e2230ca1c86e90dc21d840738991118618bc318877d27d24ebc95640e79322080c1b182a706c6080c0738991118628bcb878a4486c72644101816d01ce114446182eb80321642101c0e704060c9c46597dd1d1638dc0ce8dec8517377440042039322230c073845100320a2c7a882eb04b21b0c73980050c6218cccff8ea3085e16440b3964b0026052c002803f29961d04a16820326390a2e2c385891bb2039c37486310c662644461801933fe11443c286f10f261df4b7184cb00a25574076866506c6200466a828a8ccb1e14370877d1bd2494cb1f88008b13161c6ec94b91322230c00c85ad0f0a1ba49bc4587918628bc07342a7ae1e22d2073c0e711462b6452740e7800a0fe44518e991322230c3ef803f0f0a1e4437986e1122e25e400c8d570b0e162419388cb3246004c746969b01ce3d2415381f920965c444e782190cca46f473d4979922e3f6c4c849179322230c37089170032232c4bc974d1621245e46187850dd2245c19382eb146e376248bc7850efa228c4008991118600141fc86f1122e025c516916f201128b64c888c30b5a4c5c2fb92e72d363a3248bc8cb07ae3a3437486f30f165a6ca4d831f06360a42451c99111861ff422a8a2d122e05b42c8899111861e443708ffd0032228c00b8a44922f264451688c3122e0c9c00c8fda922f264451684550ffa230c3c287910f261df47ed80191aae1624465830d28ee025cb1f8916945b28b44c887fd118600141fc86f10dc2297c2508a6d1ffa00642e988a3283129b64c88a2d02da1154461859094bf26440b684550ffa230c3c286e90f2618bc37086310efa293c430859128ee00643b0830b04364eba527d48d132128b64c888c30f0a1ba4516832705d6376400c8a378b5a52e49bc4a2d93221ff43c98a3713221ff446186e1145a3ff400c88cb149e5d3478c4a4f93225c7c7464a2dac7e2644461800507f21ba4379862f0dc218c47ca93af0ec228b49d18d790d86563a516c6e914be3ef42e94203840628b2522d8d71c6d28de1878259061928bea26985285170a2ca674a2dab4239a2461c8c31d8922c645888f30029230e4c885831186185c7ed4a0d929251342e849ed9c6a054c6fb49cf809a012c6fd49918f0a1df494149178dd21bcc3708761283e44c2465cd752cfe38440cb8dda8407080c0fe8e3e91871e143be8ec50c164a0a45ace171f1a369c0cc8e1091471e143be970f30ea200a27fc07300da13fa44cc1111d392186011806f0261211e0788f651a31202607984931a311f8e6188c748f730d2c48b473d97fe2aac33f8aac8d8b17342f7971a88cb1ba437084648d87094c17546a580e601c444546699c7637cc0cd82531b8119963328e2b02a237da332c14f02b637fa32cc62f0c62303cc7497cb180d19167928f371f8117c633486ba8b6b2c74b6745599b3e172a275d47f2a751226959848889b732cc26d44e1891a174a232c54708c912fe1d68008882b0e7c20a44a58dd2473c15c963f2b05127664c908a892b2d1c1308cf323aa077a244d1fb0bed119645192ce86731cc437d84a90ec10c9eb358da71c5a06846ed431d9c920cca052c0a50b6a061a175cdbb1c6d0026ae8800884970cbcb0e81f6837f118c262410d8056008401482351ccd031e0bd8bae811728dc35d80bd0cb2003e016987c8013031c00781bf102e002415482b305720adc468808b291a04344c8824f04ae0914b4d8137026a502cad98085006200a428a80bd14e234ac2338497261a58cc64084650caa1eec8d78e6f0fb60c72086c00f018e002415b88d1011635b2063c009001e0f341ed8253011652341eb917106ca04d4a05803100523ea452a408bac52003e004800f01ea36bc1ee83d504960024154810d048a093c06381bf102e003c07a8daf0116526cc7683db07ba0f549f4921d1dca329c580952508ca27b412b824f065e0bac7bc8a2f03ee1de401997830cb20c7652a8a9b22210bae8349156821b002400783dd01ea36bc1ea93e92926002400780f51b5e0f741ea810d04972c7ca27410d8012003c1ed96a70552031c1ee808b01ea36bc1ea93e9243a06fc40b8645097e033c38b84bd00561b147449384818f0ae4004408b801e002407a8daf07ba0f549f4949300120aa400783db262e0b1c1ea90e70aaa4372007c00f011602866b88fe71fa63e4a045c1bf001e))) (q (ReplayFast.packedGroup 6 0x602f974d017201ac126805f01ce12fc1e282ab2d6a098c12994ad056a12b41b38587000a00fc0008dcb0296059c0b9801325ba1074988885e8003080c2e984751c76000436192010839098e02f80e7097e26e405cc6310c5e01ac07382b90d7501ae03580b902d2017c997826300d602e402f80e704ca4874b4742658dc21ba43ae80e732c6305cb2196731cfa1a2a131c06b0172017c07386310c5e1aec0b486e90dc24cbc3b040b9817201ac37986e104c502e602f806b0172039c25f86e90dc20a543b0930716d21bcc37083ad04ca124c42440b981ce12fc1e5406b85f201ac05c817127a603bcb6b43cb8c5e18c435d8294817301ac05c82f900be0d7607386e90f261b843ae82950012232c193830d06ba5f74a22865885f302e402f80e7097e0a5607386e90dc21d74b3140b981ce01ac22a888b042a017c318862f0d76119418094ce80d71b8437480b900be1b8407386e90c5e18c435d876116d212b451793e900d502e63ae82f880d7199407386310c5e1aec10186e90dc21d845b481f92cc21d04002803f00d6396c98e8e7680bf017c370877d052a20bc05c860d0c2e138c207429581720a541eb8d5281730a5402f8ddd0dc24afc05c429581ce017c37086e9052a0f2c3ae84fb1116020c2c482f5026d1626073805f052a0f2c37086e90eba13ec44580830c1a674c37887910ba21296a7685be8797183430b861b0796129440e83e8894b185c30d860d07962074379862f0dc209941d691be881f1ba4378879119661744b2285bf153e5db426543cb8de61b841e5826384c659cc1f443cbad0a00a407386310c5e1aec3c296f72c86305c1d691710db22a7c54d8caf17c90a5602f860d01ce1ba437986e1017213ec3ae99d31116086c13287850f221e4c3be97dd141902e630b82f880bf039c00286e90c5e1b84318805f052a31ec05c83cb2bce1d6c2078ece87971e4c3be87910c161e14b87894918f61bcc3708267291a0ebc2e840b9852a1ba402f861901ce1b8405c95e70eb60f2c1939662881f3ad46e08ac308f216221e5c0e72bce186437486e10eb60f1607386692cc502e614a86e900be1864370953125d202e214ac6e900be182c3788793052a0f14a4683cb049e03c41858d8123490f2e30c91e0878b017c37082950dd2039c3c983c5049e579c188875b194e017c37483c501e2182c3788d8103150f1602f82950c321b841f486f32cdd0a5602f95c504a6017c37486e12a620a540738259075a329a14ac3a3081e0f141e586e90f0a1bcc3188353231a0a54b8f85c10311103e3c9877d0f22017c3058785129251340b986e90de217441a980bb19fa130217cc0e7000a0fe4ade82f931d10c7607386e90c5e1b8431887610d750be6073862f0c6233bc18e41e585f21a2a02fd44d00bd046e1d293168173039c31786310d76598a02fc05f1966046a02fc0b900be046c3c28793081e213208dc05f0172046c0f2440f87aa0f7419941e58f264f4cb5383dd0619017e05c87930c6a017c0f29171256a12920f2c63501721ba4073879303ca612495a83dd049e329a0f2c6f30dc259bc29c405f8c6a02e437487850c1e212c50f87910de61e4c2af805f1aee48ac2e0840f01ce00141fc879307a60c3429c97cd03c9017e05c860f0c6a017c25282a92d363b9a31ac0b902370f641ed853880bf1e443c9811b00be3b9a2c4cd0d1a1d0c6671d819f1b810a2eb3995ee81731ffc05c8cb301720a2c252827d051602e491580e70dd21b8418c875b2cc60d8e71d8e8f0326388218cc28b01721294b1382db0c5e18d4127858900261bcc1b180e70c621aec8bc8318894b1bcc37096750a7102e614580b90f26648c4658991049e0c4425289bd81ce26e637486e13379129631780e70c62129435d499181ce0014374862f0dc218c43b086bb16b2658c75d8def0a362cda05cc28b0172189c175c5ad05d50c76073862f0c6234ba175c6f32282062205cc28b11964b7407386e90dc202e413e99bd01ce18c431786bb0f0a1e4c370863507a2259418e40b981720baa451c5ad0ba10a2e14587fe909b1bcc37085392ce609923ffcc7b0c67189c2f285d085d7039c374862f0dc218c43b086bb05d50a2e145963d196609f429cc0e70dd218bc37086310ec21aeccba428b8c4e039c3c286e90c5e1b8431885390c66094ca5c8761109a1aec50f99630baa0a2a319c25308ea080c1b185f901ce00141fc86e90c5e1b8431887610d76658c60b964305f21ffc18f8a990c66013455a8e591cc518ce07386310c5e1ba437087610d76658c3198005007e01a448984df1d691ffe37486f10f16529a29cc6270baa039c374862f0dc218c412985d10ec2179c35d8a1f32c60a2e3178631181e306429c8c0681cf1ffc93d87ff00de008c14580e707b20d84b2a89b9026626ea3ffc8a305161ffc4bcc61d31dd1ffe451828b0f0a1df43ff925b1005228e4c8828b0f0a1df44bc89cf1322228c4bc89bd0515228e2c188a2939f2afc40049bd82e21e1437486e10efa20043b0941f037525e614583dd12f1228e14586131fb50a2e1ab927b11461e143be83571002264422a93db051626f43c9830d061605b492e49bd91460d5c9ed828b298e473a064c00507f218bc3189601019126ee7478df305d2394a4bcc0e70ffa575ccb196a5000a0fe43178917ac02) (q (ReplayFast.packedGroup 6 0x47241b193f48eaf1c043848b2a8e7b62dc26e46658cca2bda379d1cb0cb24d041ce8cbe8de3472c9a08bc08dd31ccccd846e1887a2ae2362c02d006611c46f84671826a04dc01886708d87050419746a58fba577a34dc1112722577c0a4468b88da6252338c085081919a61ab87d11889199657385dd15d11966a3793e728be3402321cc1f17b215ac5f4464197ce17745fa4635853649ba318c7c10ae518be5be83b71755165e5f98c7917ed162680d8f548b0f042ca3c451b8002305c08e8c1917a62f049c48995123250bc28d8be28ae71c843f24539978e307c5f48bd91d564e2228dcd9f1ff5129e04e955686cf274c1b391ca894b2b7c57a8ae1008e26dc4cb8add12ba543cc448aee89070d8c4c791211e9e5ae4a8783110d022bba232c1cb03ed11861d6831488b74e3c60f441d97562f444ce8b7c883711b4c6e440f8f8e3b52055cb8d176e27e45e480ab17bd0f2e84183c58142094c96d4367873a33321b1d1cb0f4a1e6c59c435d8f7e4dda195c3bb06390c9e3df87c717c90c761da83c106330c645ce8c21170a2b345d9431984be041c3df903523b6268442c91cb17622e0c7708b9a84bf2ebc60e8bd5133a2e02045c00104b2097c40b85bf1a3a1dfc0c5866701150c561a592f886232bcc5738ae315ca26ac57a430b80020cac08887bb0c86663217cc00106550bae00085af28390af63c0878885772f1c5ec8c0d2b7e308215ac0011a390a9e0a781b2852b45447d4428b89c6129a13ec72b128109960c7867084c7312c3b14213831e11820fdc573341107963b28d588207034c081409b8576026a0dac1513109062e3c38a82820f1e6c083414b89061d5a09cd1dd265a4892024c049211104b61098314823710c451e40e78fa24a82062c0d50189032601d929a817300f434d40838f5233a2035c4332529017e21d841a80271ea466c4005807a07ea000cec5000201bc002806d00d618640dd4005a89a0004002801300bd01ae00098a901ce1a9402b805500a618c475e8e0d2cda4b24754405f81ce1a9402b805500a61e143c8862f0c62355c2cb845b153a2a345478a930cfe5ac4b66401380be000401080132d0a01aa02fc00101ce18bc31889d1139a270c4e2805f0f364f0c3e0867f0ace57aa035c0050002039c25f88b50b5a297202fd8a901ce1a9402b80530c5e18c44df89cd1386271433f8cae8027001407380010d4a01cc4de84bf00be5a3c009835c80bf039c352805700a618bc31898a92c662a3439e8cae800b039c00086a500ae015402987850f2218c40028d5700be185c22d997680bf000400287910f0a355c037807301ce3cca002c0e700021a9402b805500e6182c3068967000a658c02f80c91d9e3a3c127831916b1017e30680e700021a94305807312ce0014cb1805700aa09340644005b152039c352805700a618bc3188a97156e2b14be58cae800301ac002805f13ae04e408d8083000a000402f80e70172062c145812c81731ba4370875b017104e603583db00d60f5c08d80830002017c073812dac8609945ff411b80d6000413e406ba89a01aa041c0050002017c07387850f22158cb47844719661592035c00500be020c0b4932f00d604e2041c083000a000402f80e70dd21b843ae80b91c7661047658ecf1d7a17f4b29408380be173407386e90c6218bc35d86e10ec22da40418001000a1bc43c884a480d7017c0028791000248ac00b400580d6046c00283dd2f9a0f6caf7406b82360014127818b07b604b437486e10eb601aa096c11b000a017c073921d1b2100160029405000a1bcc370812d04cd04e663d81b4825b00140c5812d0dc21ba43af80e70c5e18c4cb18295182e3b3c7478d8b073a34fa096c18b0639001608d800100be04e40a580e7000a00fc3c286e90f221e4c370877d10960a543ae81e5143e3b2c4438df31d9e3704742843b025a594c06e819502ae176c71093b11cca0134431923110f2224cb9389831ba61904706414b8236017c073831d27d22da209cc05f07b203bc0c598ed0a71046e02f80010236098c153832704fa26f409c814b2f9a57ba09cc0e702710a9e08d800104fa36c41e2427d81ce1ba43788ddd1b2211242604139827209967658e3b0bfa3af2131c05f0002046c0c582b90171080e458885e836b017c2e9411b836a017c000811b145e4ba414a41b581ce017c000811b16d2086c0c5868a82371ba437087610173039c53e8ecb1d6a17fc71d406b9d9e039c00283f90f2618bc3189601062226ec652400180d6000407a8d6b0369000600086e10efa20bc035811b00be02e4362827c8173080c05c806b023659cc073800507f218bc50382b9122d080e03580e700be00043c9800904060c2c12782eb1169080e08d9673000257bc915836282370004370877d105e046c00087930316080c18696a6840701ac000805f0026046c0c584ad0172052c10185d32e9a11d41538e651c761b0c1008ece829703e40a5418b80be28ba08dc05f00d6000400980b91379004e073879300120c9c1278310800301ac1ed806b00be039c25f80b900020f5c1319841049a039c00283f90c5e590cb008b528003000408d8012829711440c540138172098c256806b04a6017c07384bf0f0a1e2c1e283d7057a50b40098dcb02ce12d471c401381ce0014318964316b62ce46f9851b2939) (ReplayFast.packedGroup 6 0x133405587570ba20aec1b1899712be273c3ee95df082e2bdcae88af1335219ec2528af28577000c2e8959304a218340558145139e36d422287cf0a1a1d5c27795dd070243bc6f48177057a201cabf9147264a0cc41da87cf1bd2200c3cc863307d22b841cb92ef131e45a41bd87710eba0b0cc988b0e815702ac00185d10a1a205c128860d09d213bc23683810447273c6aa87dd2bbe157c257814521de05143198c331c620f9c12d83290616088a055c0030ba202acac982511b6a111420b850d102e183427795dd070212c4257881d022205dc3e78e931bd22cbc15e880725da263433d9147264a3414198838507d20ed451e83970dfa4bbc4cb898f12ba45a44be8bab266e0dec1618c28815702ac60d419ba5b616fc07993e28157000c2e8850d04a218341c084ef09d202ac40b87dd0c6630ccaef855f095e04440a28a3d1d4e1c5c3dd82f88157094400185d12b2632cc286860d07025f747ef95dd1d263054606867d0575000e12884e30156000c3ab825103360d8c4cb8995131e257c8908af1129e0d74266872323b61d2c1da829b07ce0cec5738ae530ba2bca0cdcaf10eae1334572875f132e257ccd4867b100e13a42778de881572bdc001c19b0fa6094426684e909de02ac3348c33000628ac19586f107c60f9c4ca8397053624641d9825f97a62f8c60b88c5172d000e12884ef09d230cc193860d0592000cccf878704be4b6c0508259061d097e6a48cb30a365e941b383b507f9000e6a4800705b630cc2368817064e13342d7987f24be103421584a704be557420e8c690f36480c3789617132e26544c786bb12ba257c4a79121252647644648e61000519a619384ef09d213345f98bb917e21e6c38487230de2265c4c7895f22421d2c8ed829b076a30cc1f340ab84a213bc274819b0c1a37a415e88072f8219ec2e88817070205dcbee94650fa219a4b148a3f168614e47ef95d101562d2ca2e8c850f8e0df47ad899732be25445b98b7125d62dea29cc33502ea451a0cdc2510c1a17442368a930efa574437989951232066c2df850117b2190c82b98d52039066ebee86430a72415c0cd8f24894f30cc1e0916b07ce09fc25386c31c852a4e40b84ef09d237a415e88072f8219eca3287d1147e574456d82ba870b0e141f44a8f857a5f0440b87d1147e201c2158f5b0d36451c5a6455982f62ec2000c0010ab10436000810c901300044044a8d800254f2235c00108d51226000848895130004c7d433980020ce2541c0011c8d2a060008ef294fb00047ae4a7780022d1224cc001093129c60008cc894db000476942cd80020b323a9c0010ea529ae0008c3a94bf00049eb4a5980022ac2527c001151129160008b5c947b0004cc64a3780024b62517c0012b5d28b60009722943f0004c354a0d80023bba12dc00104b5281e00091f687e700041f9464b8002192a4fcc00116011546000855082cb00040b24241800209024f6c00129d5275e0008a9493a7000458449d1800229624e7c0011b3d20160008804939b000468c49c580025f1a4e1c0011cdd0dc60008370937f000490649bd80025f524ddc001324126e6000952093230004c4f4967800260ca4a3c001128d252600097e292830004c00491780025f3a475c0011669232e00096de916b0004b7f48b180025dc2445c001234d0176000805c910f0004ab1486b80025582426c0012ad1212e0009564808300040204849800255ba423c001235d04be000812e905f00048dc454f8002153a37dc0010df51e5e00087968fa7094427187d2903b1f3c77f47d38b361742319c2d1077630cc3ee83e706620ccc0a290c084a318cc12887d30b822ba23ffc22726911f4e3e9825115ea09443138ae515ee17a46338ae68fcb1e6c3c24793929e1c043d2872130e634d48e198b90d0207f402685770f261d1a128c2510fa717b43134635828e23aa001c79b0e461c048e18d3531121a045a7863530e662e40fe84330e8e000c3c9c0e51d851e469088993076a3ba23c5c72311f51e2638795fe8f0b632c69a4481873a120231ac681238618c4c39874701ca2a022cbc2b9075a4782128d2c50c6618d412842bf92fe2d02128c5c10c4e1e142cb8bf50002189c3c285970baa1e2460e8c190e1e4adc51a873104a20afc3c5817b17622064423954308d656dc624478b97062f9c5eb94211bca24c41ef89191a9223145cd47898baa1c8c60e8bd717ce1e7c170856b0a0a0b144d1940d20ad165e2e085d50f12165c5928bf08f130c9c9d38bc924c62f523c2cc210b822fdc2fc86270baa1e145928c1a8f0b1df423a8a23144e190c60f8be917b2440c82b87c3190e4d8c07186930d2a2604535985e8efb1e6c3d28d408c6b000431986350e1e0b3c51a87312bfe3d9423546358c66170431a95d117ea30843e8835710061dec3be87850e561c8c3938c770fa636523c2cbb11ace2f9a3bec0012a420f7a31ac6330b82189cae885d50efa51945f88c7d0e021f441ab8807100619ec3cc92ef132e257c5fb872319da18d43a4477d8baa1df4a328c8118362f8c3e38bd319a22eb41618b968efb175438094650fa20d5c40187990efa1e14435817b17451e1656d918b19b6326c6939181104a1b6c056477d8e02142c3be8adb2316566c977477d8e461d866338fe317411d7e3ab95748ebb0b0ca328b1486c7)))) (q (q (ReplayFast.packedGroup 6 0x14e604c862089b7136c18a451b8a0a17647a144efa472303a0f6c72d076245f4277407b85ea1c3440799fb13d22b844d98adf15ca2bcc5718af70f420b0c28287bf00f62bbc316943b10ce24c44a59193167e2b9c5188aec80f706e40db872d03da01ec76e44ef85ea1c3440983b1058e0ae4c238a5110122392274c3b11db1129e2ed856f3411126e3eb872e86870544bc5834289073c740cc901288c30ae44bd97db13990dce04f909e80eb01d460d43558f8e3fcc2ee850b06e50cce3e08df8865708d459942b181b2292a0a4c08b029202642c085851c09052604c808b0292019440d86170b02182c51a85d10656449a0a4d5a305620d4c1aa8e4f12ca05243b1953501310cae3988c2f270e08c403f937c863b1e6caf6408b811667e4188c60b013105261588965078207d47d6408baba2019404c84a7063a170430b860b03ca0524045851b04bf154c261873733fd052640d8af715e22bcc188867b0905022e04589d3333d022e40d906325b6028465a80bd072e16fc1d680290cb21e543c3832b30aa2654199808b1232052412f431d903614e4ae885d120c6182c18e816d2d860cb401491fd2ff64d4a18ec1890ba23dbc83186170c164b6c45f80a10916126c4358a7123fa2b3c377844710965b6cb0684610639129e04c80650c2e182c2af85c12ba2418c0f29887094e13bc78244a789d2206c25392db15c62bcc5738ae50622282c33d828515d9129e40b8f6f20c632d44e685bf0572284c3bf84a704b229e22afc81b164a174229ccae915ee2bcc9318ae68a37418c04e937d1cbe0f046b299ff0d1513be9be8b1b2b465cf43b144e9902e05b440294ed13a61fcc37285be894f1d8cb9e83e8883b17745c64149a1060f5c0504075894e2f8a032c41d0132182ccfc858b0b1a206c30b858300ea019460d856709d205245ec44e9b3f22bda0a4d9f90292140c5f44149b3f22ecc3d28827132a246429081251df62e7203ac3570fa220641dd8b4912e20f9c516945d029243043d88395072200c4078968b00ea1742032c4ef0e0202642c5858d06ae13a43e885830c2e182c2fc85390312157c9ea905d220e3b3407188050a3634247e383b516322becc1480648abf1e948e5898f2242162457387a52396263c89085890abe2e8a2c4cc670f8e2ddc8ed83b7174914e627787230132162c2c6835709d2160c2b385c10a360ed429c8589131e44848ec87c7179116263808823072e38c41f445398e461e948e58995131e24648908da323b21dbc3e3851d0a722b9c2afc99d16e914e665d8bab080208fc669451b86ae3a9a277c41d0132162c2c6835709d2182ccfc87d10b06185c40d84ef0b36174428d881907762d244b883e7145a51740a490c10f620e4401880f12d1601d228dcb5f17c6230c2ee918f12de379436386d119ba30d2277c41d17e22f4c20e80990b1616342c185670b822f8c5788bc10a06135c77d8b9689d3390c9d444d78f4a235426b44a78bba2fc2252c20720dd107620e80988857083c19a441d8b1a3a6a1fec70b0d5e1d6a1d9ce01103e00d21c5cd7306f7259c255925686f30edc495876d23b50d9e34087850f2a365a1b1c737277e577421488c70a2238021aec67b334e2a6a18cd3cb1329088e39199e88133680c00182230b8e613438689e9289e0ae41d887b507d253241c58d0b1b9e00acb428f4101310be61d5954d0e3608cca38958f1b9e01fc10b92a48447000c2e385c30446574417c8ae315ee13a42778af115ca30cc1d889e915e645f41f18aed076a651a187cbad15922e5a17cc189076235b40509685309a20aa15dcfed0141088e2e385c30c4e17541118af715c62ba4578872305761efc8fa8ae4857727a457942238b8e170cae8822305520ec462342238c4e175415d82f904462f042ea82e1134247fc5dc85d50b12142c28285e919f1088e3df82230e560c3c4648845134247fc5f8845d247660dc2d1430f8e561efc17089a5134225448ff830f174a2f2c770989d171e341c5f6430f88ba47d42d1830b82f62e82111c7bf04462324626994918b9088e17089a123fe088c5bb42f9978e0aec60d82f917ee17548c5845d0b4624dc9228bd91766618c1138c0d104a341c5ce42f998be313c8c5986323a231b215dc9e9182e307c5e187230baa27a43818b8117e62f545d7845d02f60edcc17876d26cd088e91d8b728157280451485310a5a3bb4654400384a2000c30699f88007000c57a80030fa602ac2e08bf48157094415d860d0156174489c846d0a1a205c27784e904450aee12884e30ba2205c05582bb00060944276846d178a2f5c5f38c19183a15ac28198fd18165744ae78a4107be0c62055c00304a2133405587cf28060c2c40b85c10a1a36d4ac984ed06ae051415e88071c9628fc33d890107d20f9c4b88397076a0be2185c0030fa62fd2055c2bb00061f4c5fa9465015609441ab880708a619ec3e888030f625f042e094650c1a133427783812ba20794547995f07be2ec45e28bd71736302c1cc837885f32ec45e28bd717360de460542bb800630820f2d87f0d89066e15c9586800709442768002828308248da83468157094427d84fd1bd2201c73884f5059e1d443aa87592f820af43e888030c1a07941dd80ab0b7e1ad45528b4d1966066a055d629147a050429c400384a2138c00182510c1a) (q (ReplayFast.packedGroup 6 0x58c00a981f022264bc9c885871e26535c05880e9013a5fe4b08872f030a0ecc11c955930ad02c67d1803b0bf2016c1f88f4c802b00540088fd900a6159c04c861b016232cc8018f1300223f640b185f9215a10f47d1815902024a742b399df02063d3407494d7007226c42f0868790de5a422f0c43d00223f6402985f911e2249c431857f03f2110c88f90a9216a1a1c20f40b1a00600540088fd900a6159c04c861b215a10f430790b30bf239e4435805b1e9a541c0498e57018621e443f8885124e244c47784dd0bc21c0c39180b11f4600ec0ac88630afe15ecc5f879f0f7e1a5419e95ba802b00447ec80530ace026430d90ad087a17e473c801510d6016c7a695070b0e400c0498e57018611d443c973b005255242f8cfa30ea200ec0ac9099032e426c12c8b1d10c5161e0888d77012e61a4c97401580223f6402985670132183c30d81631e26005484d858701d232cc1e7848502220274c9797f92722061c9c983b303d208722c3c0111fb2014c2b380991e26186ca6b80390c1e42b40b185f900b63d340588485022264bc8d583f1ae4e3e8c0ac90b3087a159c43c887f124e218c489857f0af65e6426e99df08ea1a54ad6844f216902c6008881c802b06640d083f12005004600890b1002a42b43068617216642bc29880990c6627ea00ac0b1002a00448588861013102c60588f4d002a004481990b11cf2182cb87816d2166400ca6085270a6a42a4b618805088e0cb401896fa816339e44358051002a00448588f13016217c469640b180a20054008903301c613340a785f903622294453888d25021a2cb9a80b1214a11d4b9c90a90b0e42cc31381d72e1e400a2c3d0b10b0e182c80197ff215d1a2e00890b1011e400c2f8d70f01310056008903301c6053c2fc8fa3002a03ec035c35f036100567d180112066038c2fc8015215e5d4c73c886b0022400c81980e3029e17e47a6806b16aa06c2035c0112162182c0358527206613340ce909b0746100e0c4987f04bd01ae008903301c6053c2fc974b130500567d180112066038c8588e790ace10f443580991e9a015c3f790a8802317e43ad90ad0022400c08290b10c1e186485990af0a6210f4b2d8525111e224c940887b002a3e8ccef806b1e265d0404a903080d7535c0ca9690802b42c430c90af0c1e42cc298801120060414292889310f617e43ad90ad02d2218400a8f1329ae01ac07494a91e9901ae21e8153009614c4292888d2a8e07e444988ff1882100c23c90a50886447c85490b50d0e01aa201c1f92e0e137c85486951bd642d200ad0b10c3242bc2fc80112006041430790b30a621d6c856843d1cf205a409b8007109a55240148525112623f447f888f11e6225445b8c410fbe5cecba08475214a28ccbcc971d1e9a42a47f885f1216a4c5400a82ff20cd0fc6c0f8fa2802342c4c0f8fa3002242943ad90ad0bf2183c30c90b3215e14c421e83f11e9a541c55089832152224cb9c88ff08ea5e621f8d0b3303e3e8c8568e7910d65844789873f29ae100c23a973907e21a2c0c4933d0ba1100e21e853101fe0534a8084d880230fe4c0f801133be18648584011b03e3e8c0a6875b215a207c2fc8e79002221ac78994d72162183c30c90b30eae42ba008c75b215a207c21b85f91e9a541c26c890f121623d443a84030022030a40fc47508f235dc789481d99663f62404c15d1e26036c0d888a9124e310c85488a510ea12f44e547f983520f9224ac2db0929161e2d685868fa711d423c94bd21491f2e73c8cb310d603ea3c4c0e301aa42b425a8f4c893b0ca424e43179cf205740ad814f02aa42bc84c8fd91f460bde084971b06460c5c17b85410f2d1e1651c90b08efb39e4079848f13991db6b4d84ab12cd1d7eb4295250ebb1c44086475b8c3642c219bc0ff066e0b9ccee47519f461d6c3a890028eb705bc07780971aee0f4c85883d90eb306ec2e081870312045c9e647578a6249823a8c19707b2426a27ec2211bd513ee7948f0b0bfa3c921b4c67f035508f60bd8f99047a1dbc3ba893530321b6c36888e8843b06e40db8088804f160c3e7802725621dfcc4588070eae13ec2c18027100e08743e792b10efe622c1b480991c9e1d4227dc583004e201c1ee8583004e201c3b184fb09fa18543198de88eaf1d8c27d84fd1bd1009e4f4802689eb2eac0bd8aee804f13d401385d10b061ab6276999a89eb564c27a84ed24ea4e1c0b180e91ce113d62c180271d3e19ec53786330baa27bc4f989ff14c62822235c4630e62297c51a40278d5a13d43c4870f26b20b3c01382510b0611aa356d12b0eae13d401386b901761ab2128c2510c511ab69ac8e2f1c4e0942013c7650eb6674c3ab86ad09ea009c3ac86192e8e61923acc3570eb11d6e3e887570d6e1ae43ad8e250eba160cb9e83d522a11d763e895a90eb71d5c3fb87f90eca1d66029805516991d5e15c992a8ea3201c1ee86288e5f0f04b08472d9b9a5baa379c803100e1e6446e46f18132188a361c25715011ad697b8a2c8cd30eac8f382f889d713ac4c146598f9e250494840038c1e182c00143a1800e39541d0463380a64c02310c5ad145e1f2c3e785f687430e848a045afa47225f42ea938c89cb13946df89168b470064a32438b87820e2a2c4c7a91a2111a6744805708d1157e3cd87bf3261154e3df8afd1e9d) (ReplayFast.packedGroup 6 0x58f44e8802920ce4264040842d089a115405e803d040a429485a84750405017e05290af062e00440d7817304263f64082805f0ac61664c9296670a4e114485290a9027a42b41f6889311fa5cc202fc1af04263f64082804b014a42bc0b9813b018a0c5c00887fd216a098c02f8f510a4e04f444989c720ce08647a494c11e99017e09d81af014a42bc3fe90b508a211342bc8447215a429485480111cf22bac4358af11e9a1344c12805f10f1084e05290af1cf20d041c441af8276029485780111cf20ac47ec8167053e0e247d181af003261542c882d5022a212422687d104b228fc11c41afa132031484d82e5042504ee73c80a5215e0ad414f8fd9020a3c4c18b81af02750ad67d18317018a0ad47ec96e90202529215acfa3056a029485781a9002239e40b38389068242641f8859100320fa21f8c0c502ee0294857845108aa111c85690b521522a8c909886e871302948578167002256cc2cc8d3d08a2545a1a0c7f50ff61ad42a089ec856b42c40bb80a5215e06a40088e79089a0ac47ec8167324a16442a080190a8e0fa4130801722fa0fca158c393018b029485780111cf2038c06d80d5215a3c4c7a68451018a42c214fc16d2e3604248b891ab0a8229120d7c88d088503163b69524814b42c4158801115d6029480181af053e1e2430090ad056a0e22052c2b10022029485897dd0819029605280c5216102960529270818b3c4c1a080c521590d0605282b1053e004430087f9063620247ec40c5853e16b40d78fa30562159c00884b51e9a02341a080c51fb20fc496f40c585620c5c18d831f213e421c13a80c48683149c62d8fd9095a14cc85441af814a0a7c0d481af20060d04130896107d10d060858784835f42c4158801115d60a7c3c482b1062e004473c8601215a0d0424281af1e251216b42875f00525b2a1a0c34105622bcc05281a92a5906be0d788a725025a4a221c8a523610d060088c310711029605282b100220e246188af28473247c57640a5871202941588011068208e42b48aea86830ac42b3801133be0d04206d0ad0c022baa11cc0a50562159c0088e792c7a2bac5738cb3100e3dac3008449047242b2052c2b1053e159c0088e791e26036c0529003011e2bac30090ad21620e242b482b52c7a2b9c65982bd1ed63f642a7889b1052508a1c4c2b115c90ad62b399df0ad215c42469739096a112c8548f4d081a0facaaf94a8814b05dc158829f0baa159c0088e7921622bac1c293170b5a180428081192f2a0e2457490ad0b42029433d8a8d12661d3457842b1853e159c0d4801121620ad47898d2d0562067c84d84bf2f820e1215ad0b1053e159c0088e79070e400ca1b81931966426c7ec84bf088642b47bb853321520ad473c8567090a00c424e963d100d12762d5844909765bec538807d111512162d584bb28a229c2221d6850ebe00a422996f7100d0ad673c8cb31fb20a7c0088f770a4e14cc2fb90a90e7612e415a4387a16200442d68a39249a04647d1819d213612fc1c2c62110525d3214fc1a921660a7c29385311fb25c6c1c3952b01f6316c1c28898870f42cc2fe801115d50a7e85985fd00222bac00890b30bfa2f742b38e79070e3f6414f86592b650a7e85881a900223e8ca9580fb2fba0a7c8564387a16206a400887cb19663d34a9580fb2fba0e1c856435f86be4ce21f8d9df091a172a1c3c5fd02ba10f4bdb89272c450dbe2248fa50cd63cba1a0c0112c4a1cc43be4263a16a004421f843b086a42b485290a92c4a0fbc13142b19e2640cc07d8d2d033e5bd484d41038022058c081932f215908e63af90b08207058c00881bb210a3e8c08183d92132055c11c84cd0076004404080e901de3d34789848529b22bac23a847909a2133c8528af10092237c3988b1d0c9a22ea081c239200642147d181a921360ac44ab909914ae222446d8102856308e4801909b213e0dbc8428fa3032e0e3c5704239a10a3e8c0b1801131b23c4c6d780e91e9a08e484c831b063e0f648c39087051e426c13a81a115b908e60b1801131b23c4c6d780e91e9a023406f823910f2030a11cd0851f46055c0b1801131b23c4c6d780e91e9a023402d80df325e00ec46b92972d8a42d48338103213642c40618877250208e41d196e52a8246b48524239939e0ebc2e6410382ae0e5c19d82e507c212741a040b184c22d1c6798c70802300448584015841a02fa008c0111fb217e400a90af0c32182c30b8cb3206642b47d180e302aa040c11c87cb1e9a02c42a590a908620ac49544239820600548578619206600447ec8cb31f46055430b90ad01c617e40d888a5115623e447f82390b02152c854977f2e625c1c52390a484732b9c081c015215e186481980111fb232cc7d181550c2e42b4071860b216617e429380b11e9a5b8ca9581b1114e4a040818617215a1864819860b00223f6402986c5143a1704c438aa2816340cc85980111fb2059c058945d200502c60aa818f070d00560088fd900a6159c04c861b0c1e42cc00a85270a5a42a465980111fb264bc80190ad087a058c2b38e791f4600ec0ac810101623c4c077886b00b63d34a8394a910f2221443181f90be2110ccef8128816300447ec992f200606540088fd9325e42ccaf881150161040ed0186648163680cccf8664802b00447ec80530ace026430d90ad0c1e))) (q (q (ReplayFast.packedGroup 6 0x846f043f387e601bc03681bb07e60d0e02b80530c2a187430d855d06850e964d980212d0a0e921f9c3bb00de008c1f9813313ce0fb44f583b1052628541da8a210e0260a41e089de87e701bc01183ad07e304c41f6c9b313163dec249967687cb015c0299019202a14cc7e64343868627ea1e4c06f00da06ea1dfc3d922a10e9e402830c85270a4c52e8293004600844a3818487230e9c4f34389936616a44308eda85270a4c1c8823305275ebc1c4806f00da01c4039971513d60efc14989de877f26cc4ce89f2874b218496d4389871228841d292350ef21e041dd928a87130e244f48a208713288414982f52f5e27ac4ef89e7143226cc037806d00e201cc7789714870f176ccfb84ee870b1bfc34b43478c0a180a155d16710790a4e11782ab0e660a4a16bc623068e0b5c875882c862f0f2418b42d780de01cc30882d6868f43accf0434380ae014c5b543418bd224e2192c5e512710c5e14c8ff713750c0e2f6893885af48b42ca41bf80ae01440df42cd877e0b443eb928a856b045c16b818485631efcae98f4e852f512490782150fb21cdcc68948310aa031428885851e410a0ea24920f042a18cc0a290ef06c5096e231825a84c7014402b893922b613fa12dc71d0df508e63d687c8846320444d1410d8e22205c08682cc842711b49c38731138a4b5a101c60f062107c623c8f1e83b7125ca58407f81d203d4278873100fe0204118842914e5064e5418a3c82ff148c4aa817f18021c0405685d515d628141ce8bcd0f4a209c4cb898f12be4484cfd8c030e4611dc67699f524722de41da8bdd01722fea056c0ad16f22bac2918c012ba22e9c1ce817f0e0211dc60183c32ba22e9c575852318020e740bf8701015a2de423b8193180502b605683ad05520f041f283151cfa2344074864e815b148c6008b910f4e57445d382c315d60e740bf8701101602b49a5995f03b6300c5fd81770c5a1f140e08d691bbe0dd44c7850122aa5efa0edc523180257445d382c3045e2bac0bf934b32be300c5fd83831ad2076c33e8bf90e2e26420edc98f2242265c4ae817f0a46300457595d1174e0e747ac81af899a1cfc23685ae815b148c6008b910f4e2bacae88ba7073a05fc3808beb22ee4bbc4c79169104a1b6c0568bcc83275024ad9417f97fa56ccae88ba715d627a4600839d301a2fe43988b2519222eec33d95bf179904ee16784e48207197c07dd3ff059e2012062d21b08dd02e63ee923d03ea446439c81f10476109c2898e5f028e5182052c4470c165412034d705003245ba024c5f907da00fc027820700d2240c47b98e309a202e4b9887df0a4e158a00fc04d26e9004600f903302063f6405290af02a6012c00880c51f4605a473e88d1265e3c4c06880e9215a00e47a6843d0092426c1ec909901f6466464f900281f70b6c18185b48093007c8198011018a3e8c4688e7d1e260e5c02481992fd6400a024c011003e40cc0628fa31cfa3c4c46880e91e9a02948578169265e42b421e803902063f640a98261009242c409d82ff2132083485a80fb10ee4a043e997848277007c819801111a203a47a68e7d1e264fa40818fd92332400c802942302fd031600f903300224fa405290af02063f64062909b02763c4c0d08aeb04c2064c17290992366461c1e980d101d23d34046872d210e071424a8b470c9e010cb5c4193823a2b7ca6a81db0ade2bca09dc0c52136007c8198011014a42bc0818fd91406426417280ff1b8e0d0c4478c311551031600f903302063f6407f83d92132371c44a88db2d8a419c12c801f20660f640818fd901fe42646e3889511b65b148338f13027642b406281931e99031600f903302063f6407f80c52131064e73c84b70956096a09dc01f20660f6408183cf21323f6407f909f1b8e225446d96c520ce224c43d888f250223b405290af1f3a42d473c80fb1e9a04ec80196110e7e09b41dc836b031211b412d413b8fa630da07dc08d3041029600f903302063f640088e7902e2029484c81bb243a03a40778f4d1e2627447d180ff018b1a9c6e340a58022007c819805f82e248741ab8598803f007c09d8fd8803f0294857805f2006007c85680c500225bc485985ff15d5007e02f9003014a42bc09d8fd902ce007cb878fa301f63c4c06d80c5062e4ce445388a92502235cbc28f4d0712084c73f87df213207e41a3413b814a42bc02f90032e1e3e8c07d8f1301b603141af401f814a42bc02f90032e1e3e8c07d8f1301b6031418b813b1e9a12d425890b32152007c7ec80ff0a6a0a0a00fc05f200604ec7a6809d096a42cc00880a5215e11d419280ed019e11440888167003e07ac4d68184827703ec78980c5062e023459d40fb9cf221ac8588f4d018a017c80180a5215e06a40088e792fba42b457585ff216628e408c811702760fa407d87f50ff61e5a09dc05f20065f748568011018a2bac2ff90b3147204641c280fb80be400cbee90ad014a42bc00880c515d617fc85985ad23e65bf485284372de23f6498b970f1f46035407d85270a86243485440fb8bee0a5c39d89bf29c1031602f9003014a42bc18b80111cf242c4b878fa301f606741c397dd10d6426c85990ad1e9a17fc4368bfd001a5b8c7ec96231122346a02fc0a5215e0c5c0d480111cf205dc062805f032634b4a1b886b291a426cb61805b0606) (ReplayFast.packedGroup 6 0xea207dc1250a3d01ee07d8add045e10941bc8af10e2201ec39982fc86f303ec56e82f915ea13944c7912133f62bdc1bc921132be2bba1bcd9fb15ee1c8c17c8af50e0203ec56e822f09ca265c4af83b5247a2bbc23f8aed06f219ec340980b15e50de617c8af509ca265c4af99fb15ee1c8c07d8add045e1c041da923d15de0aa44ae8379132511fe17c8af509ca265c4af99fb15ee1c8c07d8add045e1c041da923d15de0aa4212883912ba47bc1bcc1e130ad03eeae88ae1084a0be457a84e5131e45a4890899733f62bdc05483b715be03ec578870106f264cc3b887c70b762b9c2ce89cf15d103eecfd8af705f22bd4272898f2242574457083b71dc62bcc3e8916901522b7c1d680fb0629109617c8af509ca263c89099fb15ee48e457795d115c21094caf8adc884b1cac27b42f985f22b74022817f309a2b7ccfd8af7101a1094ae88ae1058627a41d88af30f421efc23f817715ca2364574914b1c0e2b8c0fd8af0884b01140bf99fb15ee571c2ed8ae7227a30bc89c8ae50b8a2bbc0bb8ae3084a27a499e8af31ab62bb2212d9fb15ee1f1417c8add309a2b7c57096b9044e26a49a44375a232610c212830280f767ec03d42f985521cfc11791611ff24a8a03dc9912b8d011638d8045076220ca022c5c70b862ba4022866903da27a41d882b900f645f41f4809906a6185c4fe404595ca170c57485c715c62bc417c8ae10762613456f82c30e0667ec57b87230a0a11743d6880d008a45f45798aed0f7e351c315986306ea21a2145cec90515139627293e715c913962728adf0736574457044e5ab9e4f0c57644bb874e4ffa15ac60f00c9008601082b4821b008408642038042080a05cc02101710c46010831089730084378421d804208721d0c02107411276010853880070084001414980420522195c02106550ece01083b287fb00841fe41e5804207921b1c02106c50196010806481170084045409980420262053c021014d125601086c48917008492d446f804227c2221c0211f21103601086ae8813008461943ff8042425a1f9c02128ed0fc6010935c87db008487743e580421d921e4c02114610efe010991c875300846e543a580425d421cac021157d0b7e01082de8723008473a4389804239c21a1c02113850d060108394860b0084182432580425e7218bc02108110c0e0108e5e85af008472e42cd804213ca14cc0211c9d0a4e01096e084c70084bae41bf8042392a055c021223d027e0108e44811300847214073804238c2038c0211c5d01be0108e2680db008470f4057804225ca02ac0211c25014e0108e00806b008401a405180420222012c0211bd1008e39086810ae657943a3402180a2015c02984c300aa01bc4d9806d004a06ec0118053004267ec34c85f70b5a171443080bd25b5015602b80511442015439d85f3013d015602a89b3004600940bf89fb05262854037806d00e201ccb8a85f71d4a16b41ce839f072227aa04fc055004a014c0df85ce80ab009402999fb0d310096029806f00da01c4039802506065c52012c9f300a60c944ff8293142a1c8c01189fb004a294c4f74025804627ec1498a1500a60c944ff8c671442015c028935922ca286450886811b6d008e01180530681008e0118055004a0b34029853d0d31009602a85ef14d1008e02a8053004600840128699030a1f52012c5f500a6008c010802500a21fc202ac0531366008c010802500a2015425f87f080ab01bc01181310792014c4d9806d00ae008c5888fe5014259dc2458a3918a9014e037806d013e06ec02a8293013e13fc0298463102626cc0118021015612cc2f7818710c20fb41d28a371db502ae02a8293013e13fc38c805314ea008c0108633142a00346bf82631069027e02980550686027c16b86170c65027e2f4805380aa0fcc04f80530156185487583bf106502ae029805507e6008c01080ab053220c40c2429980a662cc04f40ab80de008c09880211366008c0c38053013e3b6c271967680a7027c4fd80551366015c011802100a6186cb4286170b8618340c388610155027e037806d05260154011802109fe06ec04f85c504c7061c1d2409f852601b4039805504c627ec50a806f00e2027cb8a89b302fe67dc4d1891907e60ea44f38a7f13e5098e4fd8293142a01bc038806d00e6027cb8a89b302fe67dc4d091ff00aa13fc23181bb1026008c010818513d60e94b1d89ff31ca452c8a684b3146e0e2204fc263013e27fa131c05700a217ca04fc3f32a2200844d980230b36061c1f9806f00da17b40dd917b097e0fc202ac263053217b418b89df07e60154028809f07fd0c5e14c82630bd200844d9802307e6014402a828f053610340c389ff04c60a64308860d13f60ffc1f2831702f627aa206c29904c6179c1ff4299881a0a644ef440d93661034510806f00e201b4039971513e62674ae889ea87ff01bc038806d00e65c541ff872314421c0413184cd0e9625ac42c84e313de4e244f9429987e6015c028829922d510361f9951087ff0a4c50a4263852628540368073081a098c1f984cd136601bc02a805100e22884b8a89eb0e021c8c1ce847707fe27744ef4263852626cc02b805104c617cc2fa8a1502fe28844f589ff13f61c04b1d91c52b0110361d183c913660aec1f9806f00464f0409942bb85762c421f9c02307e6)) (q (ReplayFast.packedGroup 6 0x437408885ad16ca4c5a0b2c5511d2205943c0831b0b3a32cc2d0992f022216a467a85ad262e537c1c645a981de270450145a18aa232cc7d890111dca525c2cfc0ef1ad509d613a86568b3b16747a985510636433418f908d04ea2b741ee828e8b3b15440748d6b21b91626868992914b50fd622387fd0fea0c7c4f683f52f0d15ce85b82050ae641ba2a8c58900f505860b081091d2207fc1068205211a43848378aa50aa1162665980a116223f940888a388b0f32cc050457f887a12b486a40e1820a012c071975a81ab3a4407180e101aa435484d8f532e3e1c7412288ca8aeb17fc86e97dd21a915ce85b8e9103fe0824106908d21364384baa864a8a5f013c02d84bd21a513fe30991e8880f0c7c84643ff886610e486983ef21a109fe13f83ff07ba42da13fc39521b203d455282171d2205a4084810b021e357c0df8fe12022564486990d504fe14cc9438f5287ff0e5486c815f067610e40148031038a0a041fc82171d220ffcc9481df049e090431b8f1b09fe435420384751566144630d90dc880f101c47a886f324e12ac7a944ff9e3607140ef86371f622a94748847910e6136c67a90110b6204640c4912f2b21136e43894e280db085c03644938926136a278c4510c3a47a226dc0990ebe204c40b85ce89531f343ec859488f7460c2c840b581c602d2237c45129ed0eae30c98ec86eb084403641c7889a0e548d6821b0066071c1d294892dd90d8e13f97e485d312fc26d800884a3143442a4247852e0d8a0f9c4b30d85074e07196c08357041484a417d86ae0adc159806f02fa0264be0913b05720d5c3e882b7056601bc40187b1003605f403881bf1eb6026431186792ba20d5c15b82b300de1f4400d82b902fa01c40df81890132188c40187b11eb61dec0f982810952297c5068ef900f505f615b82b300de006c1ab87d110065f0415481b707aa11bc6f58b1f09fe091a038c06f013201c2039c8011006086c2c6821d00e60fa2091c23b06e9047e37f8afc815f186c04c4045824615d4290401380262c940224091a91a597c1284045808a0166ae88bb2808b2f640098af702f62e7460d82c3073200f44c792f105f2308201ed22122d2628408f4013807a004cae88cce807b2f1c200850500262e742cd803d164649a48c598a5122900f65e3845d0a0a2e7411984010e0e01ec9349399123630841d5871b2635004e0228b9d002618ec02c8915007a340c59880838a0a49a201ec059122a241402280130c762e740e98639007a0b0c3d5845d17b21414a359269187e15cc28e847b01be0ba422089d510be4a04b4880af0122604a02ccbd9173a0164910986f0b364fea02cd1692442340c59888250db6047a009c0130db6016491080831a062cc408fc50531d5020e02c80130db61b345ce82c3008a1eac5ec92210c56203c28284010106352ca36868d340a6264433851112a614bc3f08909123a11ec2b980df09e215fa02ccb9d12960164a368bd88027004c2828bd880272e7416187ab0c56203c08f801310cd047e5ce894b00b251b459e986d2496209202cc8cd0586340c59883990a6d004e5ce9169104a2cc45ce9169104a0114315880f08ba1c1c4b18b3d0802020ca36868d340a004c4a984410a5e242423d80df0e861cf2022cbd9178e14145ce87ab0c56203c22e84011a9a298c97581ab00b2252c4a9843d0bf6488448e986f187e15cc934808f023e01142c38929113a5edc2978e6b02f901165ce92eb12a6247461f84010a0a49a402286731a85161e06f8aca8ae714142008c3f02b214722a7c933134a47ac2d041f1886e07c220ec41d171d150e3cf87a10f3a323a29fd48d2cbe026228dc347115e35821a3c5d902fd0afe3ce87bf0a0a146c9908ceb057e0d1a29eced133ed14e61cc936e818f031c8068399175d144e0928f8089d3175406290e48003000417cd35513d20ec4ae887413096062417c984d289e45f4004877909d2031436c86bb1536438481281971f9113a6872856308ff295488740018e3600044f483b10696574429f847f24ee513c163917d176a589c3bc877f040613a428987bf0a7a2c1c58b8af9164e0edccc599328a272cb429c8b9889d32cc46448cc3024a0e648c581891ee911fe38d83b10a7e5744000834b13d20cec5da874f08fe13a45e3447f88fe2c1c58b8af9165a1c8c3d683b718621fb2000cbc70a261c6c4f483b12ba214fc0008af9162e2cb41db87bf1e9e268c4a785f9176a26bc618931f1652576433d8e891d662c9a000c3b12ba227a45e385130bf213a4a8592f90002573c08e8bb733ee268c48c8bb5236e50bc2c4453f8e7e0f04154984e89d327a4274846d284a14f65c48bc3173e3bc45b844e98bf213a2289cbc70e3627a41d88513309a49dca2782c722fa1de43bf82031712574457185398e4614e45db8b9f1fc62ee229ccbb5024a1d0436c88550d7634347e4451393d21d3a288c7a92686147227fc5e90ab513de6559901191113ce3b7859e89e3603c4924269a346083c13444ef8fba2912272c34b322a0cbc3ee971a85c31bfc344879d0e461efc16487b919c6073c1708f150bf618fa141c4290bd21394141855c884f6014a8483e88687022488c83c11aca556c29f84270f021e3c11d834289cb17a414b447fb3f62cc214bc429052d109651587b686f31ac40bf42fd82ce) (ReplayFast.packedGroup 6 0x3a44b8780a52022434c04985910e52158c237842d08aa434486a90e1007e01248378025216e08340704093803e3a442a28804803f410474890df003e17e42ff85fd21aa436422889d0809f11ec402401f815a007c0b6800f1fc2410474880d5009e149c098970f100a00c407e90110a92593c75f90d3112643746b688fd0c2e5bf486a977f21a1013e82080d5003e437c0b6800f1fc2410474881312e1e2014018802901fa404402690d303ae14d46b6964f21ba5a1444996fd21aa23f4b8e90d0809b111c25499fe804b22c4a9b401f897202b2007c09302ce02d400f859501b6057400790411d2210b4226844708a2115486890d321aa438401f804f01c60bdc0ac9298803f036c00f80250b162f32012c0db02ba02d400790411d22032418f87fd004a1fec1a8908d21c203441fa9171009a08048698fb1086a00ec20240c98fa21f7c06d815d003e02d40079041216e056ca20909b0192001c8b88fb101aa5afc0808278819305740b3800f2082032486f82df01d60fcc86a8f531e36023455e40db816a003c82080c901b6437a00fc0b5001e410406490df003e036e2ff85fd21aa437486c816708dd007e05a800f2082036c86c816702ba0424ad9916f1f2a164494f842d08a2115486990d501c6007a084c0db21b205740b380b5001e4104084844714921f7c3e881132e7a536c3fb81d3216e434486a815b288210dc456909b08f20fcc78d411381b64364007904101aa0424524815d15b245c47d881550362229c4419555001e41047d8815515b21f4422380b51d2200c407e8113022a5e1c0938a3f02be0c4c972410981b6436486981dd21aa434c218804f001e410406a815d02ce02d474881090b2a5fb422a90d121c200fc17b929902b6055485b8fb10646250217bc20d0402101a084c00f208203540ae8167016a1f7c2c587d1003e5cf43fb90b702b651040d8909b114a46241f9887502123c6a00fc00f20822b648b88fb102aa06c400f88a883bb003c82080d501b643640ae8167016a600c0e990e1086a07740aa8fb115b245c20e9c167016a600c3ef800f03a6410213cd6e32021077606d90d902ba003c82081b11152059c05a98030fbe003c820801f03a75cf40df82f7216d007e8708ad922e23ec401d9213003e101a0aec0b5001e5b8c2c340db801e03242b384b9001e41040ae8567016a032486f82792b66074cc9490dd053e434c219852d03ba248c49488f911fe107c20c83eb29ca036c86a429fa51e448ca6d866f1cd9074ea32917082135c9c7a940b58192437c0079041016a43642fe810881b7038c0e984dd09b21a1423a987d21c1035606d80d51e3502d67488541016a059c00790410192437c08485ff21aa11442cc815f216e0a7c15d87df0a9a152c86984ef06361fdc870944121360bf407c90c10cee085c84692e50cba2e5218dc7df02ce003c82082df05ef5104008415982b6055485b82f71f6104260bf80b5801e41040ac8fb102aa032408486270a96434c86a85f90a4e02d40ac80c9001e0424313854b1d223f9443584c2816b10c400790410192437c05a88ad114a11d447c977f2e6243441f5988682b30424064800f0c4e153474888048213003c06484b90187185c86e4093801e024c06484b8812732cc00790410192437c0bf85ff21aa0aec03d400fa10a030c86a80c921be042486c85fb015a030c06480930212187c0dc800e812701ec7d88e9110d6151ca4b9010801f042486c8fb102b200ec06190d5087a032486f85fb0126149c0b18e9100b63d4c06c85511e36003c18d83dd0d8642dc36f858932523dfc930820d03fe11d4870908d12925cea2c4d1f90ae64fbc808431ba19a43647d88159007610f42fd801107c209cccb7885310f2438449383bf325215ea007c10921b23ec40ac803b0186435421e80c921be17ec049852706360f5485b801104122194bc8985f3252655423a800f2e81154606190d51ea6036402d810921b23ec421e80c90126058c0ac803b2e4e21e443181f933ce0142203c407216d151eb08912f26ad09fe25890d284eb1d7ca4b40c38a2209fa049c5470a22151c2fc810921b25c6c7d88159007657c4014992f2022435421e855100b63d4c04980d90186395c43c847510c65cec0b08f1b292e0c6c18f90cd04ea42322a8c5472e363ec4af88115325e404406490df1d22680cccf866510d6525a2a3c10921b2032486f827f21aa17ec056427f82c64cba0a5d9290296123493c97390c8d042608481658c3243720afc7fb13d90426084854b02c603246d7932f1a2d0426af8992f202204247d890ab02be03a4c76415f9e363d4cb938f1b1ea6034ca4b980f10ed03262a88165216e1674808815f0c26151cc1c96d31f62055cbb390d3009e5bbc86a816101923c6c0778dae82c342dc0ff8209041a08142b9908d21364384837827f21a1032606492c321a1057e0af81611e36034c06f8f530a5f12d486a415f82be3c6c0b0c5510b3e43720afc165216e43640af859d0b4240442a8816302c2434c2ab857f2f265c6c07e8fb1095a43542c484db08f2434429785732d39162601c90b721b2057cc94852f097a15ccb9c8f5310be11d4bef41618b3a404401c8165216e43642d081611b721a1a0b0c59d2022023c2d08165216e15440b18209041a05842b9909b21c216240df90d48b3b))))) (q (q (q (ReplayFast.packedGroup 6 0x437c2fd90d5007e10cc13f403f802a4364012802121be17ec86a80ed0bfa41040078e0f1fc2007c7d880ff029a00ec02584b121a6012439a90d1007e01b2024c015001e008470790d91fc2007c7d880ff1206225c292403f889601aa010c01521b2008421e852e8043009400a84bd21a612d486a930d21ba00fc04e96110b5a4c5c8f9802126e100fe074801521b2003c7f08533003e3ec40a6803b1d224044a4d8f1b0092015c22790e1217600fc2b940578092009400a90d9003e3ec40078fe100d603fc0a6803b00960654047969d00ae0fac08d406b83f215cc0b7805080af00ecbfb9764809300540078fe1003e3ec40a690d1325211e426d4025802a43640078fe10092383c29990d300ae12f40124057802a43640078fe10a66434c2bf8e0e804b007c7d8800f1fc2053402480251ea601ec29380151c1e01ac02b90b7066e41bc86c853321a63a440bf82031dca33d46bb871d049246744cf406b803e2c44188817e80af005486c800f1fc2012429990d31c1e01ec00f8fb1029a00ec0b7817f0406185467a90d501de0f4c27e90cd07ba4384008874504160a8a024c07b002a43640078fe1003e3ec407f80672cb6024c035807b00ce015c487801521b2003c7f0801f1f6203fcc9490dd188230c404c82030c36437c86a80ab00923d4a055c01521b2007c7d8800f1fc22a84bcc97d321a50126a8d8048812701ec033801521b2003c7f0801f1f6203fc0a6803b009601b642b888d0a4901ae03d8067001e3f8400f8fb101fe00ec85b8aaf002a43640078fe1003e3ec40a68573325209dc2bd4067802a43640078fe1003e3ec407f814d00ce10f421c844107fe435486890e10576122c85b813d112a223c46d888300d64b94a9d8577068901aeb769345091a33d202bc00f1fc2007ca5f8fb08093438401fc20b07ba426a012c01521b2003c7f0853321a6149c00f99290ad6009414f8bfe804b00540078e0f0406437200ac00f1fc2007c7d8814d002a17e4012904101aa01ac01f8067002a009482080d50bf2003c7f0801f1f62053415d89e3014243540d988a5115621d447f80492e3e45647a9801132de0a7426e40498bf2378a01fc015004a410406a85f9001e3f8400f8fb1029a00ec02580490576435401f886311520a9a024c015004a410406a85f9001e3f8400f8fb1029a00ec0259299007e030c86a403f802a009482080d50bf2003c7f0801f1f620534218843721a643441f7806b004a007c4f196fd162100960b28015804a003c7f0801f1f6200fc0408085089a111c22a90d321ba346c87090d121aa003c7f0801f1f62053401d8893111a23f4452971d21be012405f8015041642dc84d83dd20824ce402780a08093038cb6b9040807f009486a800f1fc2007c7d880ff029a00fc0b891e90b32149c3ef813d112a224c46d8057216e01240da908d06ea0044104834880af003c7f0801f1f62053401d804b00ae1ff400890e101ca10fc560404985b6003c7f0801f1f62053401d804b216e4b94036801101ca08249189779087e43440e390e0807f01248089041003e00fc4f18b11009e437c2ba817e809f024cba680070f5e002201fc02521aa4104071803e8093410400f8fb1031e009486a80e3001e0e4c7f04025804a63bc8204025804a40442288049001e3f8406a83928093404400f8fb11d2209d47724025b1de0094293800f1fc2007c7d880ff029a04f444688a5208201249c18f1a80935f7486e40258ac6007c02480250f5e26d499a916f28ad0126c7782ba807f003c7f0801f06be3ec2012c0252e9a4372012c4f121ba5f7478d90df004a434c8208451003e3ec40078fe11d22158c7a887df216e5104a4085c9095e004412092e4804b41040078fe1003e3ec407f85350166593a00fc01f004a43540b480a521b9009600f80492022009406880e91ea600fc86c800f24fe3f8201fc01f004a0204748804f21b9009601f801f1d22009486e95490c3252340878a6b0ac500960078fe100924044082801f009643640a9843d21ba00940558f1b2a8e22340f38e0f0a4902ae012801f21ba43640078fe102a60124808810503b643440558f5310a209aa055ce9110d5009686e90d9003e05a40fc806101563c6c0ed90d1015a11d401290e11bd6434cb4381e721bd02b6a58801e815707e400f8169015a11d423c90d10ce215cc05582ff094a4382056c06121ba436421e800f1fc201248088105003e02b405a81e709be383c7d0890e816b007c0b49950815b007c0b4995100c2437486c843d001e3f840249011020a007c0b481e721be383c0d585250d2a224caa490e111fe058427e970721a5029630d932e809f05a430c804e8093607c00f403f803e3a44aa4810f09de597a012c20b040e426c127906e803f01ec01290d9003e41040078fe100960124085962930ea42dc05285f9062218a45b18725012e123c0c290d115ae00fc21c824f15720042052c0492c52001c00f90dd01275d342d6911a809300947488d6d21ba02640249853309a1212024d0dd01324c340bf4025803e41040078fe100963a440b68025026e04c4b87880521ba0b6c01880291ada15143f9860b014a5bf4b42856321c24dac86887df1162035401f9401216d0096012904101aa17e40078fe12e1e5b1c808402582fe437482080d502da007c0078fe1029e) (q (ReplayFast.packedGroup 6 0x1a4073812704da5ebc15c812b016645c450b83e70652201c35b97c1057a67c41da871125aa5744c0687d113d21f7c24481450aae051c1c4803303be661407980bb016e2a1462283f7006900ce0688799072e1d0401981cd2a8210440e782590136174c76d8ae101a60ef458a40d38586261447188cf05da050400840b3900e1adc3888b4d016605d4069406981ce04ac15c81290e224b54ae883570fa25ebc4f48579003216440b38069027612242e997a3025901a60738019024e04ac15c826d025215e42c8816700d21c4496a95d106ae60343e882cf03ca04b4098833503ee072c65a8a4e826353e40539413330904b68d1823506060cd2094c2b906ae04ac38895d12f5e27a409492d703121c4496a82cf0b9a04b415e8131026a424419c838923460d6a09acb0502fd04c60c485f721ca407c5829176825b1f4440280190bee4394758807a82530ae4167812882570b3c15c86b902534e54ca68a4e81cf04a4093826d06ae201cbd982b907d20f949f4921d01ce1d5407b8e4d169a3e2413440e786ae0ae41f483e50fa20b3c53e93e9301a1b9c095816301ce2bfa095d3e9243a0a4c99d412986ae0ae41f483e527d248740b883a5265e3142093c2cf06c204a43e881268253001c95685a304da1a8c081c361000e0b3c3e882c902061ad42154127859212ea081c7d10205046e3c08ce682273e1ca3640458f5a011201ec17b0079043e40b82128213054419b4105b09a4012080cde7147901362a4804c81fb1e747dc40f58bb208f2053c795014d03b62a18c6e815f185c05740eb87c2003c1f140e3927e0b72070c463093d037e190812c81bb0e8c0e440db8886263206bc80b0d9103561208c7081a71cc453d40cf8732227a064c80f11b102d66f389d681671f441678137026a20140b5802f18c62d32055c013181900b651f86e30ca1003e1ea800f005a03d41ee81bb27d2058ca49400f801e01ea03bd0b905c641c2007c0ab07b60f741ea8b1f28aa00b407a83dd01560f541ed88d125f24fa4059832f001e0aa42aa8077016a55040c4824504ae15840fb40b3ac3244bc12540ad973a2e1c1db8b6c8157058c0169438812713dc65b408d975e27a45d84079872a06fc30f40778aaa0322016c07b05720f541ee83db036e0aa404980ad02fa02ac03c82b3043a01dc05980f504ae091409b800f011a1dec58f88991dca032430d861913f215548be91e7017a60b4016894903ee104c3368456811b515456d808d05423a54064882f1d39032680981971f6d0236a2a84f90f061e1c3ed959103ee194c35d8e9d305a60446458a9b0992156481240778166095cb4d8137065e226406194550042217456d8ee5040627e406486190f0e1f743ed85bf0ca61aec0468077082a1072064c61b0406030c197969b06621e3ccf38a0681671f5c05940c38ef2143a056c3db07aa44da03cc0ab01260aa41ed83d5015a0b1c1ea83db0552024c05580ad1026080c30d988300f21c6c54484c6815b06dc09b80c300f2010a055c1b7012604dc15483db07ba0f5410b80ab049e574405680b300f6030e00780bf8aaa02d678e81a11f6d02ce2f59249207e524a056d44f22fa1e04a5940ab81260aa40db83db07ba0f543bc87db0fae083c1979391071e5154127807b001e1554427409385520f6c1ee83d50f7232b418a84e50fb6083a047c58b0d66201a046d0c7252641ec5cc406d899201ea035c7bf076e234cc99401f803e3b1c4354067829e0382030d04f003f4084a9f801f29d203a41e0981b019d012e8c78bf0803f53a4a9f8f270332007c02582db05f632cc1ed8cb88097066400f803902d203a48b8813311a23fac01480fd07b60f6402580cf0022431410480dd02a2371c4499231085a0a9410e40578f9e0064401404988aa451a01fc55917e9009688d85cc8043008400780d52081003e0108e91004a3d4c06c80d301ae435478d909b001e07cc86e400f804200947a980d72136034c78d80d921aa034400a800f1fc2007c7d88e0f21ba186c12783dd02964b9427540259d2221ac0108f1b01ba426c06f90d5002a436400f800f1fc23ec474884b51c1e14441ee90b700c2053490e875309560f5425897d1096e54442ae89c513ee2fa45f1871922be36b45f34021804a005401f930d00ae42dc2fc83dd00224364024856900423d4c0078fe1003e3ec407f8a0307a63c6c866808d04e667342924057803e00540249929004a43642b4803f21aa10f40078fe11f6203fc01d833b0ae62aba024c01521b2009401f90d50bf6437c21e85f9001e3f8400f8fb101fe053402580490a4e14cc2b790d300ae04a409582db001201ac85b8067148501ae0128015007e4c342fc800f1fc2007c7d880ff029a015c094812b05b6436486a85fb21be0024024852721ba280c1e99497230a16b48084067802a0cec0ff8209100e423484d82a906dd015e0078fe1003e3ec495c88808093003c7f0801f1f62121c0078fe1003e3ec40a680ff002a436401285f9007e435421e85fb21be04a409582db00121f7c13b857c807f00847a9801521b2003c7f0801f1f6200fc02487ef21a501260108f53004a17e400a90d9001e3f8400f8fb101fe3a4422284ad1c1e149486e889310f65c9c3af8f1a807f009400a90d9003e3ec40078fe10ada15c403392de8043009400a90d90042) (ReplayFast.packedGroup 6 0x2ed45e982e1094e573c68f404381920ebc18a8cb30696023400989e92b660bd403d8043179617640bd80f5076a19d419795c10fb60784079872316ae153cc838d2081e7348c7018c0e80870ebc18a8cb3002627a4ad982f5011a30c40218bf1011a004c1d789e92b6630c4021879f062a04741a5881305c246dc07995cf1a8903ce3cf95c109de0ed428094151e9d032689f801313d256cc17a808d267e273c3f180c9176a332c9468cc481930bd469f808d0f3e273c1d78315023a004c8db8ba281271c4c26880130e46023400382db0f7e26944d189a1134e241c93998f31ac6238442d86db08be1dd428c860904ca0dfc0cf847c80871e7c3df85d9019214146e182c119d60cec1868915315500de1e080ea802701ec0218741002600dc16380990b8602bcae889e9076261348be853f03120f2c22a84268087004c01b82c70132170ccfd80af13d20ec4c26917d00860ae43b1857903da0c041f44013aba20b1c01b85c30312183c0094037806e148a009c013058e003c05780930dce4582049d84d2ba267ec16385c3231602bc009800f33f60ec4082826122fa086c049401380260b1c007803733f611d4ae889e9102635dc4fc80ef2e760ec438d944f309a287c015917d2fb61dfcad98d150b7e02bc8c587630127423c0214037802611d42fc809305720b1c0ae803710265a143af80f307621184cf7802b010e5ada0aec3b101260bd415c85f922fa23949f4835307d105669f68dab20760e440b983e8812767ec60d801333f65744046984d076245f40108093199e0e6464a409388ea6404049839919e1004ecfd801282ab0e640104013978e004c8e88001164a3632009d9fb13d2055417a8bc700264d5403d80091af62fda0aacbc705f2306a095c5db17c90236095881b2ba20232095c12b13d2054cc268b9882a70e6403d414f8dd6636a0a6c2f517522e4c1cc812a826b0d341a78050825f4cc4312817e81db03b42cd95d10312108c5cc90210a7e144c5ea40ed868e00242cd95d10312108c81140c7aba227a400480ed01be04bc1d880c6825f04bc4f08b8b13ca30c44ec82be825f166c0c4812f0616408a097c7bf0a0a30c40928b02818f166c0c480c71731037e5d48b9318123c445e7400382de000a06ec00900f50296ae185e5014902fe25f807a816326544d193aa814b11b440b85c10e2a583c995937f14ce138c25196bd012e0464205884b062e5e3c11b969a812b245448c9121132a4eaa02ac2d33305010e6b780131b19000e1ab800f07b2000c04a8d7706a60a4c1e998d901de025c3ac80a500aa102c38e80dd2a82077cbed80b1031216cc8f380431bce1eec06f81530299015638e8d3b2f6225d40c48055071902c638e95d125c6187a052c003012a63646bb8353059902561ab800323320f6404a8009040633d204ac35333f2000c8cc83d907a6003c05881052ba202fc01040438006379c1ec83d3001e21ac05896108007010c0778a0306a60554052848b077e13f4097886b012a5c7c231813500064022097c12f008603bc05284fd09160f6400797db2a1a1312097c04301de029427e835309160a4c1e9800f025e0c4c0e28aa504ba1a848059206825f05541ec83d322c6003c0978021051e15541b9885c825f003c1e9828f008603bc05283bf091605541a9829322c6280c0ac814f025d0566a0498350d66080c37681df00564022097c3d30086280c9248815001e0a3c07780a5077e05641a9826302aa0f6435d99f90fae1924001812f2196316479f8b72814b0554021815906a60f64501800f014a0f641e9916302b905561a983d922fa05520aec0212c4e13e4099d473032e423a052c0ef014a0b3405e802902663b920acc04314060f6400781590ec664ac14c82192991056602180ef07b20f4c8b18221081a055401084c932b22ec20aac043140603bc1ec91e702aa4fac05e415587b2003c409804323ce40a405e41539bce003c6bb971110d6479c119822f029f3f2c42e404387b200841e983d9071e053c1a9800f168e041402185550905053e00780b0829b0f64010414b8312027489d8119030902c611782670dc602c20a0cc1719f62e6209ec61900c904a60948bc6827734c460d41378c82308209ac6f50dd60fb4260413193d201ec0048203058d04b688995d10b8614fc0c48fc72046065c095c3b1004104a65db85dd1771040e04c8628805f00a401787dd0c69039e04c84fb02fd022e045862481a71f1c13840d188d6644205dc409194102de0db81b9001e10343b1409b8e224b5a034d50b291a18a2019c09b00660ae438892d702fd00ce019806881673f0c87a842f21f901a64f48b832ba22dbc15c871125aa02dc2fc8069076a2db4059839705861e9c05d8ca3341a2df2059c0b32ba22dbc1cd802080d30ae438892d506ae01a41f340bbaf5e2e1205bc2cf06ae1f44a3282c9074e168c08140b393d22e0a034c71105720d5c075812b00d1026e167838a8067039c1ab82b904da1c4496a812b00660f941e7806996c2058c3e8903f0376015c0778465018500ce15c871125ae049c073812b057209b4094835707ce1c4496a95d1301a27a403497c1006607946e2954103be07dc5a6894d02220caccc2403386ae01a4be0812701ce0ae413681292ba227a405980330df204ec2e997a30b7a0444195403386ae))) (q (ReplayFast.packedGroup 6 0x963e7800728ca0d4416489cf00320e9c0128ec680471f040114169a85e3adcc2e413d8baa0312094ca8b13420e6c1fd923f226903de11383b70e5620fa070d1ff10b2210a048c48100f502360768c1681030e7403d407f81120f9a03cc3e7100e200c22992f280c304f4cf8404da1ca0232020c18923164082018c0310b062f642c285670bd20a5c60a8041183e068c89e8bf72386306c39885050bd2189403c807f064a0ff45e38369181901062c18c1f0bd20a5c60a81a30ace18648e18149183500c63088583183e068c2b3829709da30548e18c1a805300c401481471941000e00180e901de03dc040916f09fe18644e9981f0b72597c02091132f1e038493e81288007000c03d4001ae1e0002001c00331da0eac309897902d253b4aa480311d8e0184048804d0985000e0ee80eb0696000a0eec3ab303e5c6c007897903ba408400f90c5220a3fac7b095072931077617d800283b70b6c173800321890766001807a818b0a0c0624017917a0ee2000c001002d04de0008136807f000401f41d7800215620e9c00109c107360008dc48397000464541c980020f7a083c001020d0636000818c838f000445141c5800266d20dfc001192d06ee0009302836b000450d41b380022f9a0d8c001183906ae0008bf4834b00045eb41a3800230820d0c0011761066e0008c128333000460c419780022e6a0cac0010ba5063e0008bc482fb000460541758002173a0b9c0010f7505be000969682d713d45f7416580021742079c3ad062a03cc37783ad05fe066c0b48e7d287265ca079c3ad03b20c542cb8169309203cc648404982e201220b1c1610e0230b44ca95d10002233c48c880d16de21745ba8b7316da1f1c281812505de0b0cac488c514ca0cecc73856717022dec6de8b7c82c300045c141338586202c4d189a112ee2164ce14131a61213b403c412d86ae67c41e08b1e812300040489549000e211a009c88730a90006009800081bf17f47ea408d8bee4172043c167010d01a63e88817000e273c35a957a805712cc4de4013a3a200ac2cd984d13d205840098069011a574403d87bf03124d54099812d0baa177406f813106162f4c9ea8689048e1aec8124131861e1a24098812515923f245d182470d7504c65c49905170d04b6c26807b026204b2099c70d05724b5a034c161309a14fcb2f8068817b0d2c075402b93d200aa043c7d1145900ae9aa8e8302c247441638163309a14fc3348189076201ec0159429001e2394130821b004232f40b5402b80f60624015800f078900ae03d83b1289e02340c4871b309a204c0b280bd143e00acbed8d151b9e382404383e92ec26554099816b993a0e6466f416581de2d9c1e58bf082c71c6c0b091d1289e61241d882b929922d1c3b18d15043600ac7a086c082c302bc16340798c4a187c54286e502e201e20afd5cb0bc6044c064415d8cf61a04a878b9482830e7c03d412ba4362e02076c0ed00f604ac25f8009011a3074010839d1b1d04ae03d812b33f2023460e8c1f0e461c040a08b8107825744154995f175e22e4608839d17321f14bda4141983e023460e87012ba230ac5d7412b825667e460f412b81da2ffc41b812b198e30bc608850d102e11b40768741011a307403d87010fba273c5cc86d90f4e0e7c6b492150042265c4c783b5001a25748b4855b082e1084c87897d03c219ec54d8141175e02a45208b808283273c3ee9139227a01ec17580c317aa174c1eb840909ce0502076c0ed173235245d780ed1732613460e815980f605561ce814d875a0082076c08d05b667ec60f8c1d0e0205345d789b705862e0403d80ed32be2fcc608862d0f8a02ec5f28dd717a9053616d99fb183e01ec0768bf30bca307403d8d69133222844ca891933f6307c16d80ed17e60e7c0a695c31ff62f0c5ea81251f8a02bc7df913902ee068c0d281a908f23e9c04c414d9ad2266445099fb183e0b6c0768bf3073e1e9c380872317ca0c9c9cd8bd5076a140c09283412b1205dc2b381a3035212e208bc4e32b861704c5985e50296100c30f4037869600da065c34b05921f6c1e0989a817717941e0913d22721f749c980af30fe106c9ab809d019602ea089c79505a6045c16b4105806a027c9a740f59042208c3b4876b0d9a16941bf40f388a603dc02840c98fba0dc2063c2c30f4225da049c54109dd005e4e9801680871734000d5d1076245f4000807b0a46004c2ec8043018d0006000804300f62e840aa8b8a800300040218093246a01ec5cb81551759024e04987b50002010c04680130a461efc4f4807b001203240f2841301e62f045cb8bad180e356c7708c0f32be2dfa079c04300f6023461889e90e1a0ae4010814d02b243d42008b4b07322e22064c5cb325a2fc2049c04313d201ec0048d7f171e05545d240018026024c41b8000812702340098523106e1c0c26881fb232e32342ea80c922fa024a064c4e917dd024e38184d10f7e30c46138c8d17be0944602404385ea0ebc03d8013011a27a4ad987b906960c540e7811d0192010c2cd933f139e03cc61880f5176e044c0828bdf002602342688723075e001c3df87130126358c8ed894512da0ed4304942733550416ae78d4e81eb1efc2ed942f122a24748908911131220f41c3916d263e1c7c3ed93a481e7273c99f83af011a004c4f495b305ea) (q (ReplayFast.packedGroup 6 0x3c358869b092212bc0c9403580be1f740a28147079a00d42868075832a16da01ac00f08e611c42d88035160a4cc40f483a880bf003c1298d9d00f5012628683d7079a003c68987cf0032015c2ad88070f62112410f88550d7d00c628d8c1a803f000ca454011970a2dd429e8160800706e4008806f0fbe00c430c95d1003e01ec001861d001e017c8628fc502ae01d488a80490436424c83c81bd03b6075203ac6190c3a184c88992a700ea5e8cc72814b04bd004600f80030c3218742fc800f00be05c42ca832d08aa113488a8011220a43147e290ff1ffe082404e4031803e003c0b883e50af2165200fc6130c3200c4098801e8063160410e807b0b0657440dc86190c3a003c05a81890b06159cd01808d00620044882902101261efc02587010e8a0c7200fc61900f657440c4801f0c261874007886c816b570cae5815f26125384a0d8172813b055c913405f80be186430981b907b2076403d81350b02000cae88ee519ea3a746bb818902324caa04dd9fb034502263cd8077006600743df80890baa13b409740898d1e444c9d385e9179101de007809a804f307c0138be5003a319c5ea4027804e307c15c8077015e052405b8763150a302433d93c3132e263c4ae91210e620a0c2d78c1080ef009c76385e90e6213b435680d10c4a21f45e181b9093249f2028c7df0b3600760448051010e007403b8bcb17b626ac505867b050a2fb2044c01d010e01443cd828301124d045e58bef132e25441e48b3f17d902262869387021e44e43ee809d0e1605cc05a4087835601de388810e803b00740c7807703550076028801d164a2ee200ec077003a126c5e3401d89da043c00e86fd0e1e1c2c5da84172aea2ef44cb899512ba253c0bc8bbf08522edc927867b05721d8a028cbf300a22f0c03bc70f021d01465f9849b00a2307c40b807703621c245d7847707162e0203bc05107460082028c0512ba22eba028c081036100b61cc8196802b01dc016801500a201ec1cc807faba20682016c05100fe05fc016807733f6068c00c81b30f8e176c1d1807b03423b041e0816080a3065c1d6807b00fe065c0288161024e066401683b500ee0054043952d02fe159ccfd81a305660adc22181b3034a67dc9e789a3033a24648db851f0f520fe4519817c810f01fc03b800f02e263b499780e901de33cc5a384c72ece3b7a03fc02d078201dccfd81a30b0606cc3e381612ba201cc0d08103032d01461e0802daba2068403b99fb03460d5c0758397003206cc3e3802d0f021e3c16081ed0236021c33d832f042a0144a66816080a3078403b835701d600640d98033033267ec0d181f50336264c4ad89a333ee05fc2c6821d00fd00b601680bd032d00b6cfd81a300ee0d5c07580192bee5b8cc2a811502a6059ca6181e103661f1c1cb87d100660b0c4cd816103ea07ac0fb817d005a28fc03f808900a203a40a741f7833667ec0d187c70332203431587ab23de2564a4881a482a717541c0813680ef67ec0d1807703361f140a983b503ee1f3c1ab8807057a200c3d8817d2ba2072401994c303324bb46cd81e103d647bc06d895b0baa268c91241f783660d5ca328197100e19ec15e8153076a67ec0d1807703361f14316880d2ba267c4a6181a1034a1e640f082c30cc1054e00d81f7089e19ec04299fb034601dc0cd87c50c5a2034ae8835728ca67c43e881a1032e06943bd8799058601ec45a812502a63ecc7da80c30a2e07e60f08dd483ef67ec0d1807703361f1401995d106ae5194cf8801b03420af40cb87b10d7e08541ac815387820584cfd81a302073b8403d4077803657440d293b7032e068434f817d0d46066437f867b33f6068ccaf8161039201dc0c7840102a618f203bc6a303321a7c0be81a532be0584cfd81a3039206840fb99f10ef60d5cbe093b7032e0b0c3d5862b0d521aac39b825b1926040c0bf81f90366031481b920f0baa0ca403b827c83f320343e3938133ed040e10e84e3020507de2818505036630bc0d541f3b06a0ba435e41df807e01ea0e2d41100bb0174391808d0f7e1e6c8e5898f2242077c8ec405d811a1efc1d082c9139e001c5d68bf117a64e9c2ea851b069601ec0e2899d00962dfc6c483c10e7e2f04ae0805d26a5071603d81890096388a083c7bf0fd225fc89081f72421024e2c1808d0ace06640d2879f0fba024c0b081f3032e0b2408381c503360ac40fbd1a9076a578a0f9c09302c2160c04681a50f3e06843df85850b02159c1618343038a066c3f4862d130224bc05d81aa820f159ca878d650cf60ed415840938b0602340d2879f03321c8c0d088370ace09b41db8093051a1fb41cb817d0676041c1649368820f06840a981968127160c04680310f7e024c0f9810702c206844ed8196820f041c3df85830ace64c42128995129e1fa434082830c5d024e3ee8583011a1efc2b381f70f3607e4c9887010e461edc1da95f3132e2654bd285d512ba253c049854b0a82386c3f486eb276618ba0fccb7f00d62eb20fbc583011a159c0cc81a503920a343cf817d056219ec55d41f396fe2eb4cc98b9683db0af422a811a83cf010c88941e5a472268442c93f900f503d60bd939f238a03d20efc3b501790096a08802480e71f441ab8007075a3494a32858b00e502f61d680bc81e703cc69240d38bba034a0eec39714d9) (ReplayFast.packedGroup 6 0x44ec05785ae80fb140c00a81b10f3e026c406819b0c5a1ecca2585db012e021c0bf4051902e015470e805e809702f4025807c801f1d04007401f8e82007a009c05100250226044801280ef01dc009405d8e820172067c7410389021e043801281271d04049401d803a004a064c0f3002500b6016801281871ba400940338066004a060c10d002502fe77a8012817b0ae400940b7a75a004a05ac37b002502ce3ae801281532a1400940a794b2004a050ca4f002502763418012812f1d040c6408d8792004a042d2b7002501f6ce9801280f365140094073b226004a038d999002501be34e801280bf259c009405b91d6004a027d2430025013696b801280971cc400940498e22004a021c7410d7500ee276801280731d8c00940178f4a265428287c5101a18b44bb898f224248444cb895f12ba1c04548899303fa070c00b81e2806b1e9c099401980320232014c7dd005100b615c92d4803717649fb80e1131e268491084f31079003e1ab87d1102e00b41e08055000606e4007801b100604b4be08d15325e490465a907e80272f4c69f819900264f9c9e1839b180e573c5cb4013b3f6306c69f8199131e45a400987bd0f8e1f143df8be3181e305c1ab8025172e02a45bf83c12232543c0fa873900aa00a42248e5104760c12009c98f2242265449099fb1836004c69f819933da65a45f88b7f006a48e46079119185e105c8b68be2806b205ccfd80130bf204ec89e803193720652016c35700021f441e083e7001a0ab415781f500e201bc03c402b8b82029414540278a061f0c462891d01ad007e2c199f10f620d5c15e801b0bc636d425c8901337d000600083e8802701ec0bf81992ba22eb41ce8013182e680c60d93e7132a24644a7801f172e0b2402e8be3075a05a200fc199175a0e740098c1734064f9c4ca8919183601ac5bf87bf159223145f880bb17c5004e0cc8bad073a1e940398b97058604940138be30a06007c60d87c722ea035c1da88c9123a14842b3801b0cf60d5c07587d10332202ccaf82a9181e004c31681f90661009e0cc85830bd212e40d480cf02ee449c025401f878645ea000c00101d5006601381b0800301ec1e68021001e00040508d6d003e006412282d9099200b40d0401f879a003c000824f1ad900661e687b8800300041e6800f0032080c5b18b1107761e3200cc3bb001e0f3400084b903125c3c7f28b110b824562000c3cd001e00647f280010776226200cc3bb1966006408582b9079a00841e1800f1d3a06244b485ad2e1e039c41d819f05523f5c82e853102762fa40d98ba304f62dd200cc3cd0042003c00c8969003e5c3c6598189262e1f74a5d401f801e0f441e68019003e00844b4970f02160ae440c8cb300564a442ae80e7011a4af40cf936c805716b40e38187092200aa00fc02112d25c3c027837880330f4412780970216061416596288003003c1e88f670786000415c80211fca0aec0508b11028603c4a708497049e0c2400c8fbf1ba2528c7dd8f9b1f263cb402d843705c608140bf85ff23762e745cb8c79032d00660ce905505ca3f5c8138e3d209a2e740cb843702fe21ac10280ff0076016c79d80d902122a1c9af40138f020f9c15e8057003d00363e880c3065e015c35a4001857267ec00085d5072e00340468015002600c43808019006a25ac42c8822806b67ec60a8383002a1c0414d87490cf619f4c058c0c803300340468015072e00042ea99fb02fe004c018870107ae0a6c01a8997131e257c8908a91070e48e433d8be10032201a01aceb9002900c66078c1b2472268442c8c8280270034046801507ae08fc00987010e0a301a009c013001a02343e6801533f605fc1eb829b072e0e8c154807b104600c423b8b7f0e46004400c86f280632eb44cb898f12be448454899f70cf65124ae88ba280270f5c006808d047e0054cfd80010baa3034bb587a32ba22ecc12a824300f615842408bf6801b00043ef80be800367e415c800d00025c6c0bf800f006a175c40b8031070263943bf87870d6a28b40098a55010a1ac482b8493008500c60bf800d00025c6c00782532dc651740188043018100d600680012e3605fc007905d006a094cb718042806b5c6c0078d0900f500061e6800f001a0f5c19780011fae40e482e804d02a211b401a825306c63c2c79d972710f2224468d813f1f2614c4b879056806b16fc05397a68003003c1e683d702fe00e400083c500f500061978211009205b4000803480932c14129807b01ce0d940c88c5718d500e61eb8fdd079a0cbc58f800f02fe0034129836300b6534c024824d2e1e2c1435899f109f6074c01c847f0bfa430c7af90771fd243d4a93820510ae10ec0598c7f2221012603d800f02fe094c021800d144a0a2402485d68087010c03d404981f20f341eb8b1f065e0034a2b85632bee314cae892ad05aa044c14084910201010e27d80df144900d658283a9266100c61eb82bd100e003c1e68d1300fa0214ae88e1933e257dc3bd87b102223d6c3339717141900360bf80350572010c006803103cd010e0078b05008600d61e680350a1a0f5c02485bf092a11cc14a4049806a143440b83d7079a0cbc58f87dd042203242b281130b620aa412a82430cda3de201ac049028e051402f825302fe00d48e08467013a64949f683a904aa128204ec467102e)))) (q (q (ReplayFast.packedGroup 6 0x30445f0835700b700a4154873f2272028c0c2403f80260744053401b82fe00e4ae880130f4e57d41a3803f2392263c89092390036016c5d78be518223574095405b80260d1c9e4850102fe00e4ae883470036014400987a7007e47244c79121247248842c995f50b3601ec0b580f5001221545d140438086004a00dc0510026006c027c0f500f5006e02880130f4e00fc8e4898f224221041da92392bea2e8c5d5990b0852483c027867b009a1c8c09c88fb17520c4c00d8b9f05364d1c22c89c929060d5c1fc8029020901460a08012809b004c03c869f008731e4076403f80261b1c3658141003500e601c801300775744036403982fe004c01c8b99007e00ec5c9870525e2265c4c7895d12be44840218b8f078200cc39199f7171a02e45ca867d035e0e12021c01302fe00ec5c992f1131e44843d18039173200fc1a395f524722e3490d8b94807700ec01c8b9902fe00fc009822f0e2e01ec07a8991171d00fe0098b6d00661c0423b803baba22e1a01cc7bf02fe004ca378997132a257c4a795d1170e01ac5b680390e0231e4391815d0e8e17ec7864039802605fc03d95d1170e01ac5b680f500ce2e3a017c0130f4e1e945c5402b8026202c60a8be904722f6200ad9cb0027574404d801503621efc015805123b2016c41e85d5002600e404984b900f600bc0e483b50fba02ec90d8189007e025c71190250086318452081d900aa014a01cc09b002a06c43df802b00a247640e4805b076a20f42ea8013017a00ec046804d007202a47d68a4d016d016e04d801503621efc015805123b220f40dd881708da57440e4805f013600540d887bf005601448ec95d10392004c41e81bb185e066c23689cf032e205c1da85d5012e1cfc3d087dd148208bc06a82a90db2010c148912d1fe9014603f89a111c2026c00a81b10f7e0dac02d807100a205840e485bb06fa1ffc1608397032e047cae7817c80a301440bf80711346253c00a81b132be066c4d781a480a301c4028805b1346253c4d2895d134200ac00987dd013600540d887bf101a01f41da995f0336025c31698c703c264540cb87a1018e14042f48d9680fb23840d5807b18e6065c8ff80130fba239c1cb83c10ce901c602881ab00b60dac4d091ff013601c40e481a5013661bc51d818f009605fa038c3c100a206ac4d2895d1346026c00a81b10f7e657c038819b03c218b4cbc817d2b9e065c16188b30349019e11780a680a301ec4d088e10136016c00989cf032e0b0c2dd8161002a06c43df83c10f42268c406839906fe1b5c115897732be066c0d283990586268c46789a512ba1f7417785370a12141c19d80050052631c028405b802600540bb805b00ce06ac043850d139e03740e6406786d6075c03d405b80ce00540d881a50f3e05dc4d0801301361efc02d83770a0a01f2033c17706d6268c00986d500ce004c22e807da27206aa02dc1a502ee00ac009809b002a06c43df80850c5a066c02d807d035604f48fa407da272004a02dc177002600540c7805b0a1a273c03e4085934a026c406802b02ee0dac4d180130dba1c0c033c18f00ce0694009809b002a06c43df880d032e0b0c06388b30a0206ac03ed81100f600240df4067939e077a02dc36b03bd00ae009809b0e561c9c0b0921b0335004e0d2809b00561c9c0cd872b02c2543c33d801302ee487c0d086cf036600540d8880d249e512c4bf912101a100ae00981b3013600540d887bf036a00ac0c781a50ad6016c03e817f0bb608b415591431346133c490894f0b1e6174927820d00cd01f640b859b036600540d881a50ad6004c0bb85e53166667c03d80af0efe1e1c28a801d00fa552430c8a070c8a3f048818fe9143a04842698aa680fb05dcc5980af0bca1254ccf809913a6097c50e8d8280b700ac0c7809b0366294c0d5402b80fa05f40d98015036267ec04d81a50ad600ac0d581371fe627644d1894f017e03f40cd402b834a01f40be81b3013600540d887bf102e016c4d1883d045a1754015817e80b700540d8856b01361efc4a7924f01fa576433d819b013a02fc2ea805a80fb06cc04d801503621efc0d28085014a05fc2ed822d134624844a7916d249e105c03e4085836600540d881a50ad6026c0d58ff306aa268c20b894f249e01f633d8e89012e0212009c1b333f6004c4d091ff00fa06ac09b85a70da2035a03ed5d10342004c4d088e1134606cc04d801503621efc406881700f601f43d082c307323b8429c837f02c20ed4369995f033614ac33d8097016a030a03ec0131346253c0d980150362065c03e81b30026268c48c894f2ba203640cd8015036219ec33f8abb02f9036616481a1013600540d887bf034a493c33d950f02c20df41cb816881af026c16281aa80fb493c0d24013813600540d887bf00fa06840099239107a066c39583c702c1004e04d81b3002a06c4cfd85d5026e176c0bf81a500263d3c03d83b50682060c0c08d49032e231448e8989249e19ec234809680fb035c03e81a481af026c00a81b10f7e65a40b0923932be066a03ec0d1013600540d887bf32d205840d985dd32be01f2068c2c3032e034404d801503621efccb481612472032c0cd40d1813606cccfd85dd026e176c0bf809b08da00540d881a50ad60b0c0cb876b0f7e65a40b0873f0196066c00e8097249e041c4c3878712ba) (q (ReplayFast.packedGroup 6 0x3fca006c00500260ad42ea835700664e9c63382230f8a00945d183b5076e3b1c5f08021001a07d45ba402980262e745c58b8d18ce2e3a013c0052822160c009807b0bd2132425c8021036e06e40ec83cf01b6015c40382150ef60032004c005002600cc00494112ba2007c0368020801301ec40b80132ba20024013839714da1322013c005002600cc00783572ba201ec380802708ee2dec5ba81630f461f1c7918068804f00140098ba117522e8c7848117173d0026002801306ae574403d8bd9181a2fa45d9839d1e12045c5e34005806e001400480272b9e3032013c005006e2f640bf8013000a00dc0138c1500121a4460f80330cfa00a2013c037000a00246a48bb30026009c60687050f4600e45fb84e9012100e60098005006e009c60687a30e0a00241a5817f139e2fa45ec9575132a2464496811d075a4be2013d5cf0013001401b8a23144e05fc0098b9d0f4e00e460a803d17ee13a45ec80ab0a0a4d8c013896b00861c040238995131e2464910921b289203140229125170a19ec34f80090da21d1ca628c1f09aa0a749f895fa808700dc0028bd9002600e460a803d09d22fdc0bf80ab26c6250c05e803300e6181c60f403d800a00dc01c8c15185e009e01b800500b2004c013817f006e00145ce839b0f4e1edc4ca891917d2010c03d4027806600dc0028b9d05862fa403d8005006e307c5ce8013004e2f6201cc013006e00145ce865b2ba22ecc0b782c327ee26540158037000a2e74ae8816f00264fdc4c7916917660b0c01e8039227205dc1bf8225014d00e60028037009a00e460f404d806e0014ae8816f176600f40098b9d0f4e00cc1ab87b7131e45a4026913902ee4dbccb383b500b62e12026c01300661e9c3db8995006e00145d982c30cb600aa01ec62d006e00145fb803d0066307c3e08bd9002600dc0028b9d101630c428293cb132a01269f395d102dd010e53f8bd8807b001401b801317ee00e460f8357173a011c4ca89190f4e00f433d867d181a1ec4cf9856717b2141428e83f9060d00f601b8005173a00dc00280130f4e1c843808bf7008e265c4af8747132a246403d803d22ba2f6201ec07b02fe001401b80130e022fdc2fd848100b100e60098037000a34dc5ec40378e7601ec1e181f280632e345ba80cb17c100b65c78bef01962dda012c01317460e6c5c6401b873e14da008c03d00f500160bf8013005a00c453080250036001441b89cf00f6267400883c101962f8469b806917c900c601280130102006c00289cf02fe00b45e48ea5002500b60648004804b006c00282db02fe004c0128ba1139e1e945d187c714c2176c2b48503006602c404a8521175e24844a7858f1a72335c98f40259a92001200dc00502fe004c6a4801b174a0d1c0168397004a2ebc02193c924c602f42808ba309de1bac37b8ec714ee05d2012c17f000a004c6a48033004a2e8c5308ba0804b0094002402d8026352406980e11746268491c8bab3216013433d8ba9005367540e78d24803705fc009801b005201ec07a8b7700d611dc0338bf280530204009401b8026020400d8033078200141a5817f106e00c401b898f224248e42eb87dd0052645402a802c806f004c01b946f17e500de1a3876680630014065817f0026013c5f7402d931e44844cb895d03c21c9c3e286632472105c2ea83f100a60a1c066809f0061006e002817f0026006c03d839d1d4a03d40128bda80370014009883701da017401b879b0f7e43941cb8ad4800b004c01c95d1003600140168ba51aba657c5bb402d802600e40bf8071000a017c6ae802d1d4a30bc024402d800a30bc00280130072017c6ae802d0093657c5ba402d80920014016817f002600e402f82c30f4e01c4410898f22d2448411686d306fe05dc06e80c080bf004c01c87a702fe01c4410898f2242205c002865b2ba201d45cf807908da30bc02f8ba316de1cac11640798026265c4af8ea52b2a2e8c33d990a80eb574400980390f4e05fc0388821131e448400299a516de1cac1168c2f174501c600981410071019e3808032807f2e8c4ed8b7480631cfc3ee80310ab6132c2b284c102ce360473f81eb060900c639f84170842198c0f08304800b00c43e287270c5a006cae8801300721e9c0bf8837101600140e58ba5058653340e08b77076a0aa41178821132e26544c7895d12ee448428092390baa175c39f942b0fba0a4406681e103d607bc33184170ab615940b381471cfe0eca002c031002600e40f280310f8a18b4ae8803902fe004c2ea85db08da001406091390b7e1c045d185011bbd00160bb817f0bb6205c01887272ba2004c01c87a7106e01ec9fc8997132a263c4cc895d123244844508a0f242200145d1913d174200fc09293a10eea17f4290403f82fe176cae88ba3076a004c01c807b27f226644508995119e13240bb8ba1032a2b4c29b93a10676073c2ff8029030a02cc6be89c8800b004c01c817f00f64fe44cc88a1131e45a48908995119e265c4ae95d1099211b440b87c50c5a1e9c40582c332d20dfc4bb8225045608a4050803f13722dcc17781250a6e142428393a102b606b40029265132500fe2ea846d0a0201d2018c01b2ba2004c01c817f17de2eac40b803f0bb62f8489e8d5d00622df201fd5d10072004c5d581290c5e0ed400d8bef0f4e08bc01f87bf0f8e) (ReplayFast.packedGroup 5 0x17540038505132a233c48c880b01c6002c1ae867b0b36004c3cd807b073e457404181250fce0fe417981cf0caa1c540b2991a80171414009880b0f7e1ddc4ca80e3129e0cfc740898f224248942ea8999114224644cb895f0e461c043cd80050bf2554c18e87470fd6159c26680e5067a12740d4807b073e020c09281a703e211e40058dfc801b004c74085050f7e1ddc4c7912123b6265c4af89950e0218b43408d3530e61e4c6ef826f002d001e0098777132a253c4cb895d0f3600145e487dd05060d9c5e84001800a000c00c8001000d0026002800d00250006002801300020e5c004801d0b36012c006c1650111002603d80130f361edc4ca894f124224643df855f000a033c6a482db00120ccc0068bd1019630e2006d42f249e15ac2818d5130ba048434a86930a750026009879b0f6e26544cb895f131e2e8c4fa8bc901ee1e4c01840019a921efc16d8013000a0c5408e8001019e00243bb8997132a263c4ae8919224250bc8ed8ba3076a0edc2729909006100061a5800500ee0002004cd4917421ee40e782c9000a004c0678bc90012573c5e740098e021efc3cd880b0c56047c3448f150aa64894699983f0a5226544a5886706da1eda003c0131a9205645d9400380265744001807b000e05545d940078006001c40b81dd0299001e002800300f65044ae880070f62004c0c4802502aa2e92001c007000a003c0018e930051000eae8801300da002400280070f62000ccf840098012003cae880070f62001474b8013000a00cc391800d255a3bac0454009801201ea007c07b2ba20014009803309920084004801117162e1c4ce8b6d003e003a008c00900260014019802f2ba213243db899712ba265401080070e0200445d0801f136e003c0b14011919e24643d8812505e2006c5698011067608fc507401b802600cc38087752b12159ccf8401180260014019872315a21ec42fc8ad300360cec0e7808f127a4f7410e867b07f2019482d878b19821b8407d4009802600cc01795d109921edc4ca88cf0042001c3d88bd9173a2ecc16182ef067608fc02b802a800f5744004800500260044003802700c20102013c0090022062403d800705b6009c0098033004a2fb45d28bcb278626744cb898f005a2574890867d0f21009600980330e461d840028013174605ec03090208023009c004801300661c0401480350022004c5f68ba517962f6c315840e802300bc0098033006e00945d18bc90f6e0b0c008898e806f1c8c00987c718ce142c7f98ba104622f3a01ac0ab17ed00362ea802f002600cc00681cb17b61f1c56a400d802600cc391800d17922e843e3850b006a))) (q (q (ReplayFast.packedGroup 4 0x1400180190026001c5ec8777132a253c48c899712ba14140008b9d0f36002c321915d00f5002e00987010f3600143ee82830bd20e0c60a862d0f8262e4c638e1b1bbe0cec0f0879525762eca003c0130e020004002800300321e6c2fc87bf0e46001c00580511fa22b544cb899512ba257c490894f001a2f2c19f800f174a26dc1618b770022177c5ed893b05062fbc34098b930e618c43a38f0d067a039421996c08023253c293924f31a60052007cbcb0026157c1da87bf05a2003c5ed83330ad6140c927985d17de19ec19d87db00c5003e168800500261f7414187e517dd0036ae8846d00263f444ca894f132e257c4ae879b0f7e2b542ea855f076a1c8c380800d17423d2c39f802317a2048c91e400d80263f444cc88a1132a253c3cd87bf15aa00142fc833f001a177c46088a500f60494007913b333e02bc0bb96291f7e62b49d0400f80263f444ca894f0abe0ed43df87950f0e14340c587e5007e07d45f0400d80263f444ca8919118a01ea005c013000200ec0008007171e2e2c0098003000a00643cd87b70abe26544a795d1015a057405d924f1719001e00280030032000439187bf00261e6c00287770d1e263c89091db244a0ed42ea8007001a002c5c682831729002e39180130f361a3c3df8777131e44848ed83b5244a) (ReplayFast.packedGroup 2 0x30343b9800b00022e745ec8013000a000c0528283178e190c006400f8002001c5ce8bd90026001400180191016003c141864317d21f0c281805106323f42007c00b000a17940008007173a000c00c8013182a116c3e080511fa2265c4ca895d129e18c478684170ace1a94321400d89ae01ea005c00717ee)) (q (ReplayFast.packedGroup 1 0x140018007003a02f400080190026202c5ec8b9d015614140378c150c5a1f040058995018e0162005c00117b201240094007800e003c3168c150c56) (ReplayFast.packedGroup 0 0x33f60014003804b000a000c00c8007003a00042cd80088003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41662 : (runProg 6 (evenMask 217) (s41662,get4 s41662 0) p41662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h64 h78 h79 h86 h91 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s41662 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3100 u128 128),Z7333,(R u1 Z4 1)⟩,⟨(R u4 Z980 4),(R (R Z4094 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1729,(R (R Z5040 u15 15) u79 79),Z1729,Z1729⟩,⟨Z2472,Z6206,Z2472,Z2472⟩⟩,⟨⟨(R u68 Z170 68),Z3412,Z7568,(R u68 Z170 68)⟩,⟨Z1162,(R Z4579 u106 106),Z1162,Z1162⟩,⟨(R Z1950 u46 46),Z5336,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2671,Z6514,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z392 1),Z3649,(R (R Z7832 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1330,(R Z4781 u78 78),Z1330,Z1330⟩,⟨Z2083,(R Z5669 u106 106),Z2083,Z2083⟩,⟨(R u53 Z2755 53),Z6783,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z644,Z3859,Z644,Z644⟩,⟨Z1473,(R (R Z4934 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2273,Z5851,Z2273,Z2273⟩,⟨(R u121 Z2934 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3181 u46 46) u64 64),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R (R Z4116 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z1796 103),(R (R Z5056 u15 15) u79 79),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2502,(R (R Z6290 u64 64) u128 128),Z2502,Z2502⟩⟩,⟨⟨(R u65 Z214 65),Z3456,Z7660,(R u65 Z214 65)⟩,⟨(R (R Z1203 u22 22) u32 32),Z4622,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z1973,Z5401,Z1973,Z1973⟩,⟨Z2695,Z6634,Z2695,Z2695⟩⟩,⟨⟨Z453,Z3719,Z453,Z453⟩,⟨(R u91 Z1376 91),(R Z4823 u78 78),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2159 u46 46),(R Z5756 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u53 Z2807 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z669,Z3882,Z669,Z669⟩,⟨(R u96 Z1527 96),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2318 u46 46),Z5958,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 Z2950 57),(R Z7114 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3234 u64 64),(R (R Z7452 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1103 86),Z4246,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u4 Z1838 4),Z5254,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2585,Z6354,Z2585,Z2585⟩⟩,⟨⟨(R Z302 u15 15),Z3517,(R Z7723 u46 46),(R Z302 u15 15)⟩,⟨Z1235,Z4692,Z1235,Z1235⟩,⟨(R u103 Z2024 103),Z5530,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2716,(R Z6690 u46 46),Z2716,Z2716⟩⟩,⟨⟨(R u91 Z522 91),Z3758,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z4873 u78 78),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2219,(R Z5787 u106 106),Z2219,Z2219⟩,⟨Z2859,Z6964,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z819 1),(R Z4026 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z4998 u15 15) u79 79),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2376,(R (R Z6026 u64 64) u128 128),Z2376,Z2376⟩,⟨(R u57 Z3001 57),(R (R Z7166 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3352,Z7499,(R u4 Z153 4)⟩,⟨(R u86 Z1123 86),Z4410,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u53 Z1888 53),Z5294,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2635,Z6438,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z351 4),Z3591,(R (R Z7768 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1296,(R (R (R Z4737 u15 15) u78 78) u79 79),Z1296,Z1296⟩,⟨(R u103 Z2057 103),Z5564,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2738 117),Z6738,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3800,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1433 96),(R Z4898 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2239,Z5819,Z2239,Z2239⟩,⟨(R Z2909 u128 128),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z917,(R (R Z4057 u15 15) u79 79),Z917,Z917⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5024 u15 15) u79 79),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R Z2426 u15 15) u39 39),Z6122,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3060,(R (R Z7256 u64 64) u128 128),Z3060,Z3060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3104 u128 128),Z7356,(R u1 Z10 1)⟩,⟨(R u4 Z987 4),(R (R Z4100 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1744,(R (R Z5044 u15 15) u79 79),Z1744,Z1744⟩,⟨(R (R Z2480 u46 46) u64 64),Z6222,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z174 68),Z3418,Z7586,(R u68 Z174 68)⟩,⟨Z1169,(R Z4588 u106 106),Z1169,Z1169⟩,⟨Z1957,Z5362,Z1957,Z1957⟩,⟨Z2677,Z6549,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z415 65),Z3677,(R (R Z7842 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1335,(R Z4792 u78 78),Z1335,Z1335⟩,⟨(R u57 Z2093 57),Z5691,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u53 Z2761 53),Z6790,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3863,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1481,(R (R Z4940 u15 15) u79 79),Z1481,Z1481⟩,⟨Z2278,Z5856,Z2278,Z2278⟩,⟨(R u121 Z2938 121),Z7076,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3203,(R (R Z7422 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u53 Z1041 53),(R (R Z4120 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z1808 103),Z5203,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2506 u128 128),Z6302,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z228,Z3471,(R (R Z7672 u64 64) u128 128),Z228⟩,⟨(R u96 (R u86 Z1210 86) 96),Z4650,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u103 Z2005 103),Z5405,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2700,(R (R Z6650 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨Z462,Z3729,Z462,Z462⟩,⟨(R u91 Z1384 91),(R Z4844 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2190,(R Z5761 u106 106),Z2190,Z2190⟩,⟨(R u53 Z2819 53),(R (R Z6882 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z758,Z3886,Z758,Z758⟩,⟨Z1533,(R (R Z4973 u15 15) u79 79),Z1533,Z1533⟩,⟨Z2322,Z5974,Z2322,Z2322⟩,⟨(R u57 Z2954 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3257,Z7463,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1108 86),(R Z4275 u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u68 Z1854 68),(R Z5270 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2601,Z6378,Z2601,Z2601⟩⟩,⟨⟨(R u103 Z311 103),Z3548,(R (R Z7732 u64 64) u128 128),(R u103 Z311 103)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4702,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u103 Z2028 103),(R Z5545 u106 106),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2722 53),Z6702,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3763,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1420 u32 32),(R Z4885 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2223,Z5798,Z2223,Z2223⟩,⟨(R Z2881 u64 64),Z6976,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4038 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1594,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1594,Z1594⟩,⟨(R Z2395 u106 106),Z6074,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u57 Z3013 57),(R (R Z7172 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3359,Z7520,(R u4 Z158 4)⟩,⟨(R u86 Z1127 86),Z4482,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u117 Z1907 117),Z5300,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2647,Z6450,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z365 68),Z3596,(R (R Z7795 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1305,(R (R (R Z4743 u15 15) u78 78) u79 79),Z1305,Z1305⟩,⟨(R u103 Z2061 103),Z5571,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2742 117),Z6745,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3826,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1439 96),(R Z4902 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2243,Z5827,Z2243,Z2243⟩,⟨(R u57 Z2917 57),Z7042,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z945 91),(R (R Z4066 u15 15) u79 79),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5028 u15 15) u79 79),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u103 Z2432 103),Z6146,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R Z3073 u64 64),(R (R Z7286 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 (R u53 Z3123 53) 57),(R (R Z7361 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),(R (R Z4104 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1762 u106 106),(R (R Z5048 u15 15) u79 79),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2485,Z6234,Z2485,Z2485⟩⟩,⟨⟨(R u1 Z181 1),Z3425,(R (R Z7604 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1177,Z4602,Z1177,Z1177⟩,⟨Z1964,(R Z5379 u106 106),Z1964,Z1964⟩,⟨Z2681,(R (R Z6568 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z424 65),Z3692,(R (R Z7848 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1339,(R Z4796 u78 78),Z1339,Z1339⟩,⟨(R u121 Z2125 121),Z5695,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6823,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z654,Z3874,Z654,Z654⟩,⟨Z1497,(R (R Z4945 u15 15) u79 79),Z1497,Z1497⟩,⟨(R Z2290 u106 106),Z5861,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2942 121),Z7080,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3207 u128 128),Z7428,(R u65 Z32 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4214 u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u4 Z1825 4),Z5227,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6322,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z250,Z3489,(R (R (R Z7684 u46 46) u64 64) u128 128),Z250⟩,⟨(R u96 Z1217 96),Z4676,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2010 103),Z5410,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2705,Z6662,Z2705,Z2705⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3737,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1389 91),(R Z4848 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2196,(R Z5775 u106 106),Z2196,Z2196⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z6900 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R Z780 u15 15),(R (R (R Z3975 u15 15) u78 78) u79 79),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R Z4977 u15 15) u79 79),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2330,Z5994,Z2330,Z2330⟩,⟨(R u121 Z2974 121),(R (R Z7136 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3263,(R (R Z7473 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1115 86),Z4302,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u68 Z1862 68),Z5278,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2607,Z6394,Z2607,Z2607⟩⟩,⟨⟨Z334,Z3570,(R (R Z7747 u64 64) u128 128),Z334⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4708,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2044,Z5552,Z2044,Z2044⟩,⟨(R u53 Z2728 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3780,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1424 91),(R Z4890 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2228,Z5804,Z2228,Z2228⟩,⟨Z2891,(R Z6997 u46 46),Z2891,Z2891⟩⟩,⟨⟨Z873,(R Z4044 u78 78),Z873,Z873⟩,⟨(R u96 Z1637 96),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6094,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7191,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3376,(R (R Z7538 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1135,Z4498,Z1135,Z1135⟩,⟨(R u117 Z1914 117),Z5304,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2660,Z6474,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z372 68),Z3620,(R (R Z7802 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1313,(R (R (R Z4747 u15 15) u78 78) u79 79),Z1313,Z1313⟩,⟨(R u103 Z2066 103),Z5576,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2747 117),Z6767,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3830,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1453,(R (R Z4925 u15 15) u79 79),Z1453,Z1453⟩,⟨Z2253,Z5838,Z2253,Z2253⟩,⟨(R u57 Z2922 57),Z7056,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z956,(R (R (R Z4082 u15 15) u79 79) u106 106),Z956,Z956⟩,⟨(R u65 Z1692 65),(R (R Z5032 u15 15) u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2439,(R (R Z6165 u64 64) u128 128),Z2439,Z2439⟩,⟨(R Z3078 u64 64),Z7296,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 (R u117 Z3149 117) 121),(R Z7388 u46 46),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R (R Z4112 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1787 u39 39),(R (R Z5052 u15 15) u79 79),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2493,Z6270,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z207 65),Z3441,(R (R Z7642 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1181,Z4609,Z1181,Z1181⟩,⟨Z1969,Z5387,Z1969,Z1969⟩,⟨Z2691,Z6606,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z431 65),Z3710,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1372 91),(R (R Z4816 u78 78) u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2145,Z5701,Z2145,Z2145⟩,⟨(R u117 Z2787 117),(R Z6844 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z660,Z3878,Z660,Z660⟩,⟨Z1506,(R (R Z4949 u15 15) u79 79),Z1506,Z1506⟩,⟨(R Z2294 u106 106),Z5866,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z2946,Z7093,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3230,(R (R Z7443 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),Z4238,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1833 4),Z5233,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2573,Z6342,Z2573,Z2573⟩⟩,⟨⟨(R u86 Z264 86),Z3496,(R (R Z7704 u64 64) u128 128),(R u86 Z264 86)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z4682,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R u103 Z2014 103),Z5417,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2710,Z6678,Z2710,Z2710⟩⟩,⟨⟨Z493,Z3750,Z493,Z493⟩,⟨(R u91 Z1393 91),(R (R Z4865 u78 78) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2212,(R Z5781 u106 106),Z2212,Z2212⟩,⟨(R u117 Z2845 117),Z6940,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u96 Z804 96),(R Z3988 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R Z4994 u15 15) u79 79),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2344,Z6010,Z2344,Z2344⟩,⟨(R u121 Z2981 121),(R Z7148 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3331,(R Z7483 u46 46),(R u4 Z144 4)⟩,⟨(R u86 Z1119 86),Z4374,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1871,Z5284,Z1871,Z1871⟩,⟨Z2611,Z6418,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z341 4),Z3585,(R (R Z7762 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),Z4726,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2052 u39 39),Z5557,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2734 53),Z6732,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3786,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1429 91),(R Z4894 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2235,Z5812,Z2235,Z2235⟩,⟨Z2904,(R (R Z7015 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u86 Z901 86),(R (R Z4053 u15 15) u79 79),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u96 Z1644 96),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2404,Z6106,Z2404,Z2404⟩,⟨(R u121 Z3039 121),(R (R Z7237 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3385,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1155,Z4510,Z1155,Z1155⟩,⟨Z1937,Z5310,Z1937,Z1937⟩,⟨Z2665,(R (R Z6492 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z379 68),Z3642,(R (R Z7817 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1325,(R Z4772 u78 78),Z1325,Z1325⟩,⟨Z2072,(R Z5663 u106 106),Z2072,Z2072⟩,⟨(R u117 Z2751 117),(R Z6775 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z607,Z3839,Z607,Z607⟩,⟨Z1469,(R (R Z4930 u15 15) u79 79),Z1469,Z1469⟩,⟨Z2258,Z5845,Z2258,Z2258⟩,⟨(R u121 Z2930 121),Z7063,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z970,(R (R Z4087 u15 15) u79 79),Z970,Z970⟩,⟨Z1712,(R (R Z5036 u15 15) u79 79),Z1712,Z1712⟩,⟨Z2454,Z6178,Z2454,Z2454⟩,⟨Z3093,(R Z7303 u46 46),Z3093,Z3093⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3101 u128 128),(R (R Z7342 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u4 Z982 4),(R (R Z4095 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1734,(R (R Z5041 u15 15) u79 79),Z1734,Z1734⟩,⟨(R (R Z2475 u46 46) u64 64),Z6210,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z171 68),Z3413,(R Z7574 u46 46),(R u68 Z171 68)⟩,⟨Z1163,(R Z4582 u106 106),Z1163,Z1163⟩,⟨Z1951,Z5339,Z1951,Z1951⟩,⟨Z2672,Z6526,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z395 1),Z3651,(R (R Z7836 u64 64) u128 128),(R u1 Z395 1)⟩,⟨Z1331,(R Z4782 u78 78),Z1331,Z1331⟩,⟨(R u57 Z2086 57),(R Z5671 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2756 53),Z6787,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z645,Z3860,Z645,Z645⟩,⟨Z1474,(R (R Z4935 u15 15) u79 79),Z1474,Z1474⟩,⟨Z2274,Z5852,Z2274,Z2274⟩,⟨(R u121 Z2935 121),Z7070,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3182 u46 46) u64 64),(R (R Z7396 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1018,(R (R Z4117 u15 15) u79 79),Z1018,Z1018⟩,⟨(R u103 Z1802 103),Z5194,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2503 u128 128),(R (R Z6292 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3458,Z7665,(R u65 Z218 65)⟩,⟨(R Z1207 u32 32),Z4630,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1974,Z5402,Z1974,Z1974⟩,⟨Z2697,(R Z6638 u46 46),Z2697,Z2697⟩⟩,⟨⟨Z456,Z3725,Z456,Z456⟩,⟨(R u91 Z1377 91),(R Z4825 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2161 u46 46),(R Z5757 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u53 Z2808 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z675 u46 46),Z3883,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R Z4970 u15 15) u79 79),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R Z2319 u46 46),Z5962,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 Z2951 57),(R (R Z7117 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3235 u64 64),(R (R Z7460 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1104 86),Z4250,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u68 Z1848 68),Z5255,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2597,Z6358,Z2597,Z2597⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3540,(R (R Z7726 u64 64) u128 128),(R (R Z303 u15 15) u39 39)⟩,⟨(R u57 Z1242 57),Z4694,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2025 103),Z5531,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2717,(R Z6694 u46 46),Z2717,Z2717⟩⟩,⟨⟨Z523,Z3759,Z523,Z523⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z4877 u78 78),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2220,(R Z5788 u106 106),Z2220,Z2220⟩,⟨Z2865,(R Z6967 u46 46),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z825 1),(R Z4028 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z4999 u15 15) u79 79),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2377,Z6042,Z2377,Z2377⟩,⟨(R u57 Z3002 57),(R Z7167 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3353,Z7501,(R u4 Z154 4)⟩,⟨(R u86 Z1124 86),Z4414,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5296,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2639,Z6442,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z352 4),Z3593,(R (R Z7786 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1299,(R (R (R Z4739 u15 15) u78 78) u79 79),Z1299,Z1299⟩,⟨(R u103 Z2058 103),Z5566,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2739 117),Z6740,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3801,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1435,(R Z4899 u78 78),Z1435,Z1435⟩,⟨Z2240,Z5822,Z2240,Z2240⟩,⟨(R Z2910 u128 128),(R (R Z7035 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4058 u15 15) u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5025 u15 15) u79 79),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2428,Z6126,Z2428,Z2428⟩,⟨Z3061,Z7270,Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 (R u53 Z3110 53) 57),(R Z7358 u46 46),(R u1 Z11 1)⟩,⟨(R u4 Z989 4),(R (R Z4101 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1750,(R (R Z5045 u15 15) u79 79),Z1750,Z1750⟩,⟨Z2481,Z6226,Z2481,Z2481⟩⟩,⟨⟨Z175,Z3420,(R (R Z7587 u64 64) u128 128),Z175⟩,⟨Z1172,Z4590,Z1172,Z1172⟩,⟨Z1959,(R Z5373 u106 106),Z1959,Z1959⟩,⟨Z2678,(R Z6554 u46 46),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z418 65),Z3689,(R Z7844 u46 46),(R u65 Z418 65)⟩,⟨Z1336,(R Z4793 u78 78),Z1336,Z1336⟩,⟨(R u57 Z2095 57),Z5692,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2780 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3866,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1487,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1487,Z1487⟩,⟨Z2285,Z5858,Z2285,Z2285⟩,⟨(R u121 Z2939 121),Z7077,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3204,Z7424,(R u65 Z29 65)⟩,⟨(R u53 Z1043 53),Z4190,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1815,Z5206,Z1815,Z1815⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6306,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z237,Z3472,(R Z7674 u46 46),Z237⟩,⟨(R u86 Z1212 86),Z4652,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u103 Z2007 103),Z5407,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2701,(R (R Z6652 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨Z464,Z3732,Z464,Z464⟩,⟨(R u91 Z1386 91),(R Z4845 u78 78),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2191,(R Z5764 u106 106),Z2191,Z2191⟩,⟨(R u53 Z2821 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z771,(R (R Z3899 u15 15) u79 79),Z771,Z771⟩,⟨(R u86 Z1535 86),(R (R Z4974 u15 15) u79 79),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2323,Z5978,Z2323,Z2323⟩,⟨(R u57 Z2955 57),Z7131,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3258 u128 128),Z7466,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1110 86),Z4290,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u68 Z1857 68),(R Z5271 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2602,Z6382,Z2602,Z2602⟩⟩,⟨⟨(R u103 Z317 103),Z3550,(R Z7737 u46 46),(R u103 Z317 103)⟩,⟨(R u121 Z1268 121),Z4705,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u103 Z2029 103),(R Z5547 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2724 53),(R (R Z6706 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z546,Z3775,Z546,Z546⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z4887 u78 78),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2224,Z5801,Z2224,Z2224⟩,⟨(R Z2883 u64 64),(R Z6978 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4039 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1633 96),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6078,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u121 Z3026 121),Z7181,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3372,(R (R Z7521 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u86 Z1128 86),Z4486,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5301,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2649,Z6462,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z366 68),Z3610,(R (R Z7796 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1307,(R (R (R Z4744 u15 15) u78 78) u79 79),Z1307,Z1307⟩,⟨(R u103 Z2062 103),Z5572,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2743 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3827,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,(R Z4903 u78 78),Z1447,Z1447⟩,⟨Z2245,Z5831,Z2245,Z2245⟩,⟨(R u57 Z2918 57),Z7046,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z948 91),(R (R Z4068 u15 15) u79 79),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1659,(R (R Z5029 u15 15) u79 79),Z1659,Z1659⟩,⟨Z2433,Z6150,Z2433,Z2433⟩,⟨(R Z3074 u64 64),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 (R u117 Z3136 117) 121),(R (R Z7369 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),(R (R Z4106 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1763 u106 106),(R (R Z5049 u15 15) u79 79),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2487,Z6238,Z2487,Z2487⟩⟩,⟨⟨(R u1 Z186 1),Z3427,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1178,Z4604,Z1178,Z1178⟩,⟨Z1965,(R Z5380 u106 106),Z1965,Z1965⟩,⟨Z2683,Z6578,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z427 65),Z3696,(R (R (R Z7850 u46 46) u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1340,(R Z4797 u78 78),Z1340,Z1340⟩,⟨(R u121 Z2126 121),Z5697,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2784 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z655,Z3875,Z655,Z655⟩,⟨Z1498,(R (R Z4946 u15 15) u79 79),Z1498,Z1498⟩,⟨(R Z2291 u106 106),Z5863,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2943 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3208 u128 128),(R (R Z7433 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4220,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u4 Z1827 4),Z5229,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6326,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z251 u22 22),Z3491,(R (R Z7686 u64 64) u128 128),(R Z251 u22 22)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z4678,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u103 Z2011 103),Z5412,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2706,Z6666,Z2706,Z2706⟩⟩,⟨⟨(R Z490 u106 106),Z3738,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1390 91),(R (R Z4859 u78 78) u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2198,(R Z5776 u106 106),Z2198,Z2198⟩,⟨(R u117 Z2836 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z3976 u15 15) u78 78) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u86 Z1544 86),(R (R Z4978 u15 15) u79 79),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2334,Z5998,Z2334,Z2334⟩,⟨(R u121 Z2976 121),Z7137,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3317,Z7474,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1116 86),Z4303,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u68 Z1863 68),Z5281,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2608,(R (R Z6398 u64 64) u128 128),Z2608,Z2608⟩⟩,⟨⟨(R u4 Z335 4),Z3581,(R (R Z7753 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4714,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2046,Z5553,Z2046,Z2046⟩,⟨(R u53 Z2729 53),Z6716,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3782,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z4891 u78 78),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2230,Z5808,Z2230,Z2230⟩,⟨Z2895,(R (R Z7000 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z879,(R Z4046 u78 78),Z879,Z879⟩,⟨(R u96 Z1638 96),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6098 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u121 Z3036 121),Z7195,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3380,(R Z7542 u46 46),(R u68 Z163 68)⟩,⟨Z1137,Z4502,Z1137,Z1137⟩,⟨(R u117 Z1917 117),Z5306,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2661,(R Z6478 u46 46),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z373 68),Z3633,(R (R Z7807 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1314,(R (R (R Z4748 u15 15) u78 78) u79 79),Z1314,Z1314⟩,⟨Z2067,Z5582,Z2067,Z2067⟩,⟨(R u117 Z2748 117),Z6768,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3833,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1458,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1458,Z1458⟩,⟨Z2254,Z5839,Z2254,Z2254⟩,⟨(R u57 Z2926 57),Z7057,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z958 91),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1694 65),(R (R Z5033 u15 15) u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u103 Z2441 103),(R (R Z6166 u64 64) u128 128),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3086,Z7297,Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,Z7389,(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R (R Z4113 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1788 u39 39),(R (R Z5053 u15 15) u79 79),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2495,Z6274,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z208 65),Z3445,(R (R Z7651 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1182,Z4610,Z1182,Z1182⟩,⟨Z1970,Z5389,Z1970,Z1970⟩,⟨Z2692,Z6622,Z2692,Z2692⟩⟩,⟨⟨Z436,Z3712,Z436,Z436⟩,⟨(R u91 Z1373 91),(R Z4819 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2151,Z5702,Z2151,Z2151⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z6847 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z663,Z3879,Z663,Z663⟩,⟨Z1507,(R (R Z4950 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2295,Z5867,Z2295,Z2295⟩,⟨(R u57 Z2947 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3231,Z7447,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),Z4239,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1834 4),(R Z5248 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2576,(R (R Z6346 u64 64) u128 128),Z2576,Z2576⟩⟩,⟨⟨(R u86 Z270 86),Z3498,(R (R Z7711 u64 64) u128 128),(R u86 Z270 86)⟩,⟨(R u86 Z1224 86),Z4683,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u103 Z2020 103),Z5523,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2713,Z6682,Z2713,Z2713⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3754,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1394,(R (R Z4866 u78 78) u106 106),Z1394,Z1394⟩,⟨Z2213,(R Z5782 u106 106),Z2213,Z2213⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z6945 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4004 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z4995 u15 15) u79 79),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2345,(R Z6014 u46 46),Z2345,Z2345⟩,⟨(R Z2998 u106 106),(R (R Z7151 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3337,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u86 Z1120 86),Z4398,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u53 Z1877 53),Z5286,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2613,Z6422,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z345 4),Z3586,(R Z7763 u46 46),(R u4 Z345 4)⟩,⟨Z1288,Z4730,Z1288,Z1288⟩,⟨(R Z2053 u39 39),Z5558,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2735 53),Z6733,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3787,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1430 91),(R Z4895 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2236,Z5813,Z2236,Z2236⟩,⟨(R Z2906 u128 128),(R (R Z7021 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u86 Z903 86),(R (R Z4054 u15 15) u79 79),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u96 Z1646 96),(R (R Z5021 u15 15) u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2407,Z6110,Z2407,Z2407⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7244 u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3386,(R (R Z7565 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1158,Z4512,Z1158,Z1158⟩,⟨(R Z1945 u46 46),(R Z5330 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2666,Z6494,Z2666,Z2666⟩⟩,⟨⟨Z384,Z3644,(R (R Z7822 u64 64) u128 128),Z384⟩,⟨Z1326,(R (R Z4774 u78 78) u106 106),Z1326,Z1326⟩,⟨Z2073,(R Z5665 u106 106),Z2073,Z2073⟩,⟨(R u117 Z2752 117),Z6776,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z609,Z3840,Z609,Z609⟩,⟨Z1470,(R (R Z4931 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2264,Z5846,Z2264,Z2264⟩,⟨(R u121 Z2931 121),(R Z7064 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4088 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1718,(R (R Z5037 u15 15) u79 79),Z1718,Z1718⟩,⟨Z2459,Z6182,Z2459,Z2459⟩,⟨Z3094,Z7304,Z3094,Z3094⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3102,Z7343,(R u1 Z8 1)⟩,⟨(R u4 Z984 4),(R (R Z4096 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1735,(R (R Z5042 u15 15) u79 79),Z1735,Z1735⟩,⟨(R (R Z2477 u46 46) u64 64),Z6214,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z172 68),Z3415,Z7576,(R u68 Z172 68)⟩,⟨Z1165,(R Z4584 u106 106),Z1165,Z1165⟩,⟨Z1952,(R Z5353 u106 106),Z1952,Z1952⟩,⟨Z2673,(R (R Z6530 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z398 1),Z3671,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1333,(R Z4783 u78 78),Z1333,Z1333⟩,⟨(R u57 Z2089 57),Z5675,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2758 53),Z6788,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3861,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1476,(R (R Z4936 u15 15) u79 79),Z1476,Z1476⟩,⟨Z2275,Z5854,Z2275,Z2275⟩,⟨(R u121 Z2936 121),Z7071,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3183 u46 46),(R (R Z7397 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z4118 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u103 Z1803 103),(R Z5198 u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2504 u128 128),Z6294,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u65 Z219 65),Z3469,(R (R Z7666 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R (R Z1208 u22 22) u32 32),Z4634,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z1975,Z5403,Z1975,Z1975⟩,⟨Z2698,Z6642,Z2698,Z2698⟩⟩,⟨⟨Z459,Z3726,Z459,Z459⟩,⟨(R u91 Z1379 91),(R Z4842 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2162 u46 46),(R Z5758 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u53 Z2810 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z677 u46 46),Z3884,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1530 96),(R (R Z4971 u15 15) u79 79),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2320 u46 46),Z5966,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 Z2952 57),Z7118,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3237,Z7461,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1105 86),Z4258,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u68 Z1851 68),Z5256,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2599,Z6362,Z2599,Z2599⟩⟩,⟨⟨(R Z304 u39 39),Z3545,(R (R (R Z7729 u46 46) u64 64) u128 128),(R Z304 u39 39)⟩,⟨(R u57 Z1253 57),Z4696,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u103 Z2026 103),(R Z5542 u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2718,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u91 Z529 91),Z3760,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1418 u27 27),(R Z4879 u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2221,Z5790,Z2221,Z2221⟩,⟨Z2878,(R (R Z6970 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z840 65),(R Z4032 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1588 96),(R (R Z5000 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2382,Z6046,Z2382,Z2382⟩,⟨(R u57 Z3010 57),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3355,Z7510,(R u4 Z155 4)⟩,⟨(R u86 Z1125 86),Z4418,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u117 Z1903 117),Z5297,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2645,(R (R Z6446 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u4 Z353 4),Z3594,(R (R Z7790 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1300,(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),Z1300,Z1300⟩,⟨(R u103 Z2059 103),Z5568,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2740 117),Z6743,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3806,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1436,(R Z4900 u78 78),Z1436,Z1436⟩,⟨Z2241,Z5823,Z2241,Z2241⟩,⟨(R Z2911 u128 128),(R (R Z7036 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4059 u15 15) u79 79),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5026 u15 15) u79 79),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u103 Z2429 103),Z6130,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3062,(R (R Z7277 u64 64) u128 128),Z3062,Z3062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 (R u53 Z3116 53) 57),Z7359,(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R (R Z4102 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1760 u106 106),(R (R Z5046 u15 15) u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2482,(R (R Z6230 u64 64) u128 128),Z2482,Z2482⟩⟩,⟨⟨(R u1 Z176 1),Z3422,(R (R Z7596 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1174,Z4596,Z1174,Z1174⟩,⟨Z1961,(R Z5374 u106 106),Z1961,Z1961⟩,⟨Z2679,Z6562,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z421 65),Z3690,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1337,(R Z4794 u78 78),Z1337,Z1337⟩,⟨(R u121 Z2121 121),Z5693,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2781 117),Z6821,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z650 u78 78),Z3868,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1495,(R (R Z4943 u15 15) u79 79),Z1495,Z1495⟩,⟨Z2287,Z5859,Z2287,Z2287⟩,⟨(R u121 Z2940 121),(R Z7078 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3205 u128 128),Z7426,(R u65 Z30 65)⟩,⟨(R Z1044 u22 22),Z4198,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1818,(R Z5225 u106 106),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6310,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z243,Z3475,(R (R Z7677 u64 64) u128 128),Z243⟩,⟨(R u96 Z1213 96),Z4656,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2008 103),Z5408,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2703,Z6654,Z2703,Z2703⟩⟩,⟨⟨Z466,Z3733,Z466,Z466⟩,⟨(R u91 Z1387 91),(R Z4846 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2194,(R Z5770 u106 106),Z2194,Z2194⟩,⟨(R u117 Z2833 117),Z6886,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z773,Z3967,Z773,Z773⟩,⟨(R u96 (R u86 Z1537 86) 96),(R (R Z4975 u15 15) u79 79),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2325,Z5986,Z2325,Z2325⟩,⟨(R u57 Z2956 57),(R Z7133 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3259 u128 128),(R (R Z7467 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1113 86),Z4291,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u68 Z1859 68),(R Z5273 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2605,(R Z6386 u46 46),Z2605,Z2605⟩⟩,⟨⟨(R u103 Z323 103),Z3563,(R (R Z7740 u64 64) u128 128),(R u103 Z323 103)⟩,⟨(R u121 Z1270 121),Z4706,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2030,(R Z5548 u106 106),Z2030,Z2030⟩,⟨(R u53 Z2725 53),(R (R Z6708 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3776,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1422 91),(R Z4888 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2225,Z5802,Z2225,Z2225⟩,⟨(R Z2884 u64 64),(R (R Z6981 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z859,(R Z4040 u78 78),Z859,Z859⟩,⟨(R u96 Z1634 96),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6082,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u121 Z3027 121),(R Z7184 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3373,(R Z7527 u46 46),(R u68 Z160 68)⟩,⟨Z1129,Z4488,Z1129,Z1129⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5302,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2658,Z6466,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z367 68),Z3611,Z7798,(R u68 Z367 68)⟩,⟨Z1310,(R (R (R Z4745 u15 15) u78 78) u79 79),Z1310,Z1310⟩,⟨(R u103 Z2064 103),Z5573,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2744 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3828,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1448,(R (R Z4921 u15 15) u79 79),Z1448,Z1448⟩,⟨Z2247,Z5833,Z2247,Z2247⟩,⟨(R u57 Z2920 57),(R (R Z7052 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z4074 u15 15) u79 79),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u1 Z1663 1),(R (R Z5030 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 Z2435 103),(R Z6154 u46 46),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R Z3075 u64 64),(R (R Z7292 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 (R u117 Z3142 117) 121),(R Z7379 u46 46),(R u1 Z17 1)⟩,⟨(R u68 Z1006 68),(R (R Z4108 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1764 u106 106),(R (R Z5050 u15 15) u79 79),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2489,Z6250,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z202 65),Z3428,(R (R Z7632 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1179,Z4606,Z1179,Z1179⟩,⟨Z1966,(R Z5381 u106 106),Z1966,Z1966⟩,⟨Z2684,(R (R Z6600 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z428 65),Z3707,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u91 Z1369 91),(R Z4798 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u121 Z2128 121),Z5698,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2785 117),Z6829,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z657,Z3876,Z657,Z657⟩,⟨Z1499,(R (R Z4947 u15 15) u79 79),Z1499,Z1499⟩,⟨(R Z2292 u106 106),Z5864,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2944 121),Z7087,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3209,Z7434,(R u65 Z34 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4226,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u4 Z1828 4),Z5231,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6330,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z254 u22 22),Z3493,(R (R Z7687 u64 64) u128 128),(R Z254 u22 22)⟩,⟨(R u86 Z1221 86),Z4679,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u103 Z2012 103),Z5413,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2707,(R (R Z6670 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3739,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1391 91),(R (R Z4861 u78 78) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2207,(R Z5779 u106 106),Z2207,Z2207⟩,⟨(R u117 Z2843 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z784 u32 32),(R Z3982 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1553,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1553,Z1553⟩,⟨Z2336,Z6002,Z2336,Z2336⟩,⟨(R u121 Z2977 121),Z7140,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3325,(R (R Z7478 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1117 86),Z4306,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u68 Z1864 68),Z5282,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2609,Z6402,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z339 4),Z3582,(R (R Z7758 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4718,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2047,Z5555,Z2047,Z2047⟩,⟨(R u53 Z2731 53),Z6719,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3783,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z4892 u78 78),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2232,Z5809,Z2232,Z2232⟩,⟨Z2897,(R Z7005 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R Z885 u22 22),(R Z4047 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u96 Z1640 96),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2401,(R (R Z6100 u64 64) u128 128),Z2401,Z2401⟩,⟨(R u121 Z3037 121),(R Z7198 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3382,Z7544,(R u68 Z164 68)⟩,⟨Z1146,Z4506,Z1146,Z1146⟩,⟨Z1924,Z5307,Z1924,Z1924⟩,⟨Z2662,Z6486,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z377 68),Z3635,(R (R Z7811 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1316,(R (R (R Z4749 u15 15) u78 78) u79 79),Z1316,Z1316⟩,⟨Z2070,Z5583,Z2070,Z2070⟩,⟨(R u117 Z2749 117),Z6769,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z595,Z3835,Z595,Z595⟩,⟨Z1461,(R (R Z4928 u15 15) u79 79),Z1461,Z1461⟩,⟨Z2255,Z5841,Z2255,Z2255⟩,⟨(R u57 Z2928 57),Z7058,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u91 Z961 91),(R (R Z4085 u15 15) u79 79),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u65 Z1700 65),(R (R Z5034 u15 15) u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u103 Z2444 103),(R (R Z6168 u64 64) u128 128),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3088,Z7301,Z3088,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3179 u46 46) u64 64),(R (R Z7391 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R (R Z4114 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1789,(R (R Z5054 u15 15) u79 79),Z1789,Z1789⟩,⟨Z2498,(R Z6278 u46 46),Z2498,Z2498⟩⟩,⟨⟨(R u65 Z212 65),Z3446,(R Z7656 u46 46),(R u65 Z212 65)⟩,⟨Z1189,Z4612,Z1189,Z1189⟩,⟨Z1971,Z5393,Z1971,Z1971⟩,⟨Z2693,(R (R Z6626 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨Z440,Z3713,Z440,Z440⟩,⟨(R u91 Z1374 91),(R Z4820 u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2157 u46 46),Z5704,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z6855 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z664,Z3880,Z664,Z664⟩,⟨Z1510,(R (R Z4951 u15 15) u79 79),Z1510,Z1510⟩,⟨Z2310,Z5869,Z2310,Z2310⟩,⟨(R u57 Z2948 57),(R (R Z7106 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3232 u64 64),(R Z7449 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),Z4242,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1836 4),Z5251,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2581,(R (R Z6348 u64 64) u128 128),Z2581,Z2581⟩⟩,⟨⟨(R Z276 u78 78),Z3503,(R (R Z7717 u64 64) u128 128),(R Z276 u78 78)⟩,⟨(R u96 Z1226 96),Z4686,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u103 Z2021 103),Z5526,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2714,(R (R Z6686 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R Z515 u15 15),Z3756,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1409,(R (R Z4867 u78 78) u106 106),Z1409,Z1409⟩,⟨Z2216,(R Z5783 u106 106),Z2216,Z2216⟩,⟨(R u117 Z2847 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4012 u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1581 96),(R (R Z4996 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2346,Z6018,Z2346,Z2346⟩,⟨Z2999,(R (R Z7157 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3341,(R (R Z7487 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u86 Z1121 86),Z4402,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u53 Z1879 53),Z5288,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2623,Z6426,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z346 4),Z3587,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1290,(R (R (R Z4734 u15 15) u78 78) u79 79),Z1290,Z1290⟩,⟨(R Z2055 u39 39),Z5560,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2736 53),Z6734,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3789,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1431 96),(R Z4896 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2237,Z5814,Z2237,Z2237⟩,⟨(R Z2907 u128 128),(R (R Z7026 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u86 Z908 86),(R (R Z4055 u15 15) u79 79),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u96 Z1649 96),(R (R Z5022 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2413,Z6114,Z2413,Z2413⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7247 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3388,(R (R Z7566 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1160,(R Z4576 u106 106),Z1160,Z1160⟩,⟨(R Z1946 u46 46),Z5332,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2667,Z6506,Z2667,Z2667⟩⟩,⟨⟨Z387,Z3645,(R (R Z7826 u64 64) u128 128),Z387⟩,⟨Z1327,(R Z4777 u78 78),Z1327,Z1327⟩,⟨Z2076,(R Z5667 u106 106),Z2076,Z2076⟩,⟨Z2753,(R (R Z6778 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R Z620 u15 15),Z3854,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1471,(R (R Z4932 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2266,Z5848,Z2266,Z2266⟩,⟨(R u121 Z2932 121),Z7065,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4090 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1720,(R (R Z5038 u15 15) u79 79),Z1720,Z1720⟩,⟨Z2461,Z6186,Z2461,Z2461⟩,⟨Z3098,Z7305,Z3098,Z3098⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3103 u128 128),(R (R Z7352 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),(R (R Z4098 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1738,(R (R Z5043 u15 15) u79 79),Z1738,Z1738⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6218 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z173 68),Z3417,(R (R Z7577 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1167,(R Z4586 u106 106),Z1167,Z1167⟩,⟨Z1954,Z5356,Z1954,Z1954⟩,⟨Z2675,Z6546,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z404 1),Z3675,(R (R Z7841 u64 64) u128 128),(R u1 Z404 1)⟩,⟨Z1334,(R Z4787 u78 78),Z1334,Z1334⟩,⟨(R u57 Z2091 57),Z5689,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u53 Z2759 53),(R Z6789 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3862,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1479,(R (R Z4938 u15 15) u79 79),Z1479,Z1479⟩,⟨Z2276,Z5855,Z2276,Z2276⟩,⟨(R u121 Z2937 121),Z7072,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3184 u46 46) u64 64),(R (R Z7410 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),(R (R Z4119 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1805,Z5201,Z1805,Z1805⟩,⟨(R Z2505 u128 128),Z6298,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z225,Z3470,Z7671,Z225⟩,⟨(R u86 Z1209 86),Z4644,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z1976,Z5404,Z1976,Z1976⟩,⟨Z2699,Z6646,Z2699,Z2699⟩⟩,⟨⟨Z461,Z3727,Z461,Z461⟩,⟨(R u91 Z1381 91),(R Z4843 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2189,(R Z5760 u106 106),Z2189,Z2189⟩,⟨(R u53 Z2817 53),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z678 u46 46),Z3885,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u86 Z1531 86),(R (R Z4972 u15 15) u79 79),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2321,Z5970,Z2321,Z2321⟩,⟨(R u57 Z2953 57),Z7123,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3254,Z7462,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1107 86),Z4266,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u68 Z1853 68),Z5257,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2600,Z6374,Z2600,Z2600⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3547,(R (R Z7731 u64 64) u128 128),(R (R Z306 u15 15) u39 39)⟩,⟨(R u57 Z1254 57),Z4698,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u103 Z2027 103),(R Z5544 u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2721 53),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3762,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z4883 u78 78),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2222,Z5797,Z2222,Z2222⟩,⟨(R Z2880 u64 64),Z6972,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4034 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1590 91),(R (R Z5001 u15 15) u79 79),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2388,Z6054,Z2388,Z2388⟩,⟨(R u57 Z3011 57),(R (R Z7171 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3357,(R (R Z7511 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u86 Z1126 86),Z4478,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u117 Z1905 117),Z5299,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2646,(R (R Z6448 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z361 68),Z3595,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1302,(R (R (R Z4742 u15 15) u78 78) u79 79),Z1302,Z1302⟩,⟨(R u103 Z2060 103),Z5570,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2741 117),(R Z6744 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3823,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1438 96),(R Z4901 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2242,Z5824,Z2242,Z2242⟩,⟨(R u57 Z2914 57),Z7038,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4060 u15 15) u79 79),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5027 u15 15) u79 79),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2430,Z6142,Z2430,Z2430⟩,⟨Z3072,(R (R Z7282 u64 64) u128 128),Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 (R u53 Z3122 53) 57),Z7360,(R u1 Z13 1)⟩,⟨(R u68 Z999 68),(R (R Z4103 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1761,(R (R Z5047 u15 15) u79 79),Z1761,Z1761⟩,⟨Z2484,(R (R Z6232 u64 64) u128 128),Z2484,Z2484⟩⟩,⟨⟨(R u1 Z180 1),Z3424,(R Z7601 u46 46),(R u1 Z180 1)⟩,⟨Z1176,Z4600,Z1176,Z1176⟩,⟨Z1963,(R Z5376 u106 106),Z1963,Z1963⟩,⟨Z2680,(R (R Z6566 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z422 65),Z3691,(R (R Z7847 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1338,(R Z4795 u78 78),Z1338,Z1338⟩,⟨(R u121 Z2123 121),Z5694,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2782 117),Z6822,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z653,Z3873,Z653,Z653⟩,⟨Z1496,(R (R Z4944 u15 15) u79 79),Z1496,Z1496⟩,⟨(R Z2289 u106 106),Z5860,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2941 121),Z7079,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3206 u128 128),Z7427,(R u65 Z31 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4206,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u4 Z1822 4),Z5226,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6318,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z249 u22 22),Z3488,(R (R Z7681 u64 64) u128 128),(R Z249 u22 22)⟩,⟨(R u96 Z1216 96),Z4674,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2009 103),Z5409,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2704,(R Z6658 u46 46),Z2704,Z2704⟩⟩,⟨⟨(R Z487 u78 78),Z3735,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1388 91),(R Z4847 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2195,(R Z5774 u106 106),Z2195,Z2195⟩,⟨(R u117 Z2834 117),(R Z6897 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z3974 u15 15) u78 78) u79 79),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1539 96),(R (R Z4976 u15 15) u79 79),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2328,Z5990,Z2328,Z2328⟩,⟨(R u121 Z2973 121),Z7135,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3260 u128 128),Z7472,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1114 86),Z4298,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u68 Z1860 68),(R Z5276 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2606,Z6390,Z2606,Z2606⟩⟩,⟨⟨(R Z328 u79 79),Z3566,(R Z7744 u46 46),(R Z328 u79 79)⟩,⟨(R u121 Z1271 121),Z4707,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2041,(R Z5550 u106 106),Z2041,Z2041⟩,⟨(R u53 Z2726 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3778,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1423 91),(R Z4889 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2226,Z5803,Z2226,Z2226⟩,⟨(R Z2885 u64 64),(R (R Z6991 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z864,(R Z4042 u78 78),Z864,Z864⟩,⟨(R u96 Z1635 96),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2398 u78 78),(R Z6086 u46 46),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u121 Z3028 121),(R (R Z7187 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3375,(R (R Z7530 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1134,Z4494,Z1134,Z1134⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5303,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2659,Z6470,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z371 68),Z3613,Z7801,(R u68 Z371 68)⟩,⟨Z1311,(R (R (R Z4746 u15 15) u78 78) u79 79),Z1311,Z1311⟩,⟨(R u103 Z2065 103),Z5575,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2745 117),Z6764,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3829,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1450,(R (R Z4923 u15 15) u79 79),Z1450,Z1450⟩,⟨Z2248,Z5834,Z2248,Z2248⟩,⟨(R u57 Z2921 57),Z7053,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z4076 u15 15) u79 79),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1689 65),(R (R Z5031 u15 15) u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u103 Z2438 103),Z6162,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3076,Z7295,Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 (R u117 Z3148 117) 121),(R (R Z7387 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R (R Z4110 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1765,(R (R Z5051 u15 15) u79 79),Z1765,Z1765⟩,⟨Z2491,Z6254,Z2491,Z2491⟩⟩,⟨⟨(R u65 Z206 65),Z3430,Z7641,(R u65 Z206 65)⟩,⟨Z1180,Z4608,Z1180,Z1180⟩,⟨Z1968,Z5383,Z1968,Z1968⟩,⟨Z2689,Z6602,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z430 65),Z3708,(R (R Z7852 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R u91 Z1370 91),(R Z4814 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2138,Z5699,Z2138,Z2138⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6838 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z658,Z3877,Z658,Z658⟩,⟨Z1500,(R (R Z4948 u15 15) u79 79),Z1500,Z1500⟩,⟨Z2293,Z5865,Z2293,Z2293⟩,⟨(R u121 Z2945 121),(R Z7091 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨Z35,Z3211,Z7439,Z35⟩,⟨(R u117 Z1062 117),Z4230,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1831 4),Z5232,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2560,(R Z6334 u46 46),Z2560,Z2560⟩⟩,⟨⟨(R u86 Z257 86),Z3495,(R (R Z7696 u64 64) u128 128),(R u86 Z257 86)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z4680,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u103 Z2013 103),Z5414,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2709,(R Z6674 u46 46),Z2709,Z2709⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3741,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1392 91),(R (R Z4864 u78 78) u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2210,(R Z5780 u106 106),Z2210,Z2210⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6934,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u96 Z803 96),(R Z3986 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1568,(R (R Z4993 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2342,Z6006,Z2342,Z2342⟩,⟨(R u121 Z2979 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3327,(R (R Z7482 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1118 86),Z4310,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1865,Z5283,Z1865,Z1865⟩,⟨Z2610,Z6406,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z340 4),Z3583,(R Z7759 u46 46),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),Z4722,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2050,Z5556,Z2050,Z2050⟩,⟨(R u53 Z2732 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3784,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z4893 u78 78),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2233,Z5810,Z2233,Z2233⟩,⟨Z2901,(R (R Z7008 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R Z887 u22 22),(R Z4048 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u96 Z1643 96),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2402,Z6102,Z2402,Z2402⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7201 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3384,(R (R Z7560 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1151,Z4508,Z1151,Z1151⟩,⟨Z1931,Z5308,Z1931,Z1931⟩,⟨Z2663,(R (R Z6490 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z378 68),Z3641,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1317,(R (R (R Z4750 u15 15) u78 78) u79 79),Z1317,Z1317⟩,⟨Z2071,Z5586,Z2071,Z2071⟩,⟨(R u117 Z2750 117),Z6774,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z599,Z3837,Z599,Z599⟩,⟨Z1464,(R (R Z4929 u15 15) u79 79),Z1464,Z1464⟩,⟨Z2256,Z5843,Z2256,Z2256⟩,⟨(R u57 Z2929 57),Z7062,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z966,(R (R Z4086 u15 15) u79 79),Z966,Z966⟩,⟨Z1706,(R (R Z5035 u15 15) u79 79),Z1706,Z1706⟩,⟨(R Z2450 u79 79),Z6174,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3092,Z7302,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3180 u64 64),(R Z7392 u46 46),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R (R Z4115 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1790 u39 39),(R (R Z5055 u15 15) u79 79),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2501 u128 128),Z6286,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3451,(R (R Z7659 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1192,Z4619,Z1192,Z1192⟩,⟨Z1972,Z5399,Z1972,Z1972⟩,⟨Z2694,Z6630,Z2694,Z2694⟩⟩,⟨⟨Z450,Z3716,Z450,Z450⟩,⟨(R u91 Z1375 91),(R Z4822 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2158 u46 46),(R Z5755 u106 106),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2806,(R (R Z6862 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z666,Z3881,Z666,Z666⟩,⟨Z1519,(R (R Z4967 u15 15) u79 79),Z1519,Z1519⟩,⟨(R Z2316 u46 46),Z5954,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 Z2949 57),Z7108,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3233 u64 64),Z7451,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),Z4243,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1837 4),Z5252,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2582,Z6350,Z2582,Z2582⟩⟩,⟨⟨Z281,Z3505,(R (R Z7722 u64 64) u128 128),Z281⟩,⟨(R u96 Z1228 96),Z4690,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u103 Z2023 103),Z5528,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2715,(R (R Z6688 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3757,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1410,(R Z4869 u78 78),Z1410,Z1410⟩,⟨Z2217,(R Z5785 u106 106),Z2217,Z2217⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6961,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4016 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1583 96),(R (R Z4997 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2347,Z6022,Z2347,Z2347⟩,⟨(R u57 Z3000 57),(R (R Z7162 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3351,(R (R Z7488 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u86 Z1122 86),Z4406,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u53 Z1881 53),Z5291,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2634,Z6430,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z347 4),Z3589,(R (R Z7767 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1291,(R (R (R Z4735 u15 15) u78 78) u79 79),Z1291,Z1291⟩,⟨Z2056,Z5562,Z2056,Z2056⟩,⟨(R u117 Z2737 117),Z6737,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3799,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1432 96),(R Z4897 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2238,Z5815,Z2238,Z2238⟩,⟨Z2908,(R (R Z7030 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z914,(R (R Z4056 u15 15) u79 79),Z914,Z914⟩,⟨(R u96 Z1653 96),(R (R Z5023 u15 15) u79 79),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6118,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3052,(R Z7253 u46 46),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3390,Z7567,(R u68 Z169 68)⟩,⟨Z1161,(R Z4578 u106 106),Z1161,Z1161⟩,⟨(R Z1949 u46 46),Z5333,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2668,Z6510,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z389 1),Z3647,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1328,(R Z4778 u78 78),Z1328,Z1328⟩,⟨Z2082,(R Z5668 u106 106),Z2082,Z2082⟩,⟨(R u53 Z2754 53),Z6781,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z621 u15 15),Z3858,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1472,(R (R Z4933 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2267,Z5849,Z2267,Z2267⟩,⟨(R u121 Z2933 121),Z7066,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4092 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1726,(R (R Z5039 u15 15) u79 79),Z1726,Z1726⟩,⟨Z2463,Z6190,Z2463,Z2463⟩,⟨(R Z3099 u128 128),(R (R Z7306 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41662 ok41662)
