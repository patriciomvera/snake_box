import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s19090 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1144040757645852700) (lf 548869) (lf 548869)) (node (lf 7315234829) (lf 140746884366348) (lf 7315234829) (lf 7315234829)) (lf 68725987057741) (lf 3424567)) (node (node (lf 10403045515) (lf 1135030259721961526) (lf 10403045515) (lf 10403045515)) (node (lf 105015911276715) (lf 891795195900248086) (lf 105015911276715) (lf 105015911276715)) (lf 8781695141208057757862) (lf 3506557)) (node (node (lf 118208171548823) (lf 1022401787740766228) (lf 118208171548823) (lf 118208171548823)) (node (lf 7047028807) (lf 140750776680518) (lf 7047028807) (lf 7047028807)) (lf 17248919729) (lf 1144013270325116980)) (node (node (lf 794655) (lf 15235219550) (lf 794655) (lf 794655)) (lf 131405666967695) (lf 139104597410012) (lf 837764092583575580))) (node (node (node (lf 7158066364012550996100) (lf 8264979101420431556638) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524510351) (lf 1153006176531857422) (lf 97318524510351) (lf 97318524510351)) (lf 53332689936415) (lf 3457357)) (node (node (lf 1171471) (lf 9298122885732774887482) (lf 1171471) (lf 1171471)) (node (lf 1024045) (lf 936833391197290522) (lf 1024045) (lf 1024045)) (lf 109412288176133264657432618) (lf 102263641554972)) (node (node (lf 14563877013) (lf 1022424877619511318) (lf 14563877013) (lf 14563877013)) (lf 15638143177) (lf 2023669) (lf 963882479369502796)) (node (node (lf 125906229436579) (lf 140752723689542) (lf 125906229436579) (lf 125906229436579)) (lf 15101206735) (lf 17249050849) (lf 1026916379263352860))) (node (node (node (lf 1368199) (lf 9371981904228622581790) (lf 1368199) (lf 1368199)) (node (lf 11879686289) (lf 792718206744870932) (lf 11879686289) (lf 11879686289)) (lf 123709890961617) (lf 3318163)) (node (node (lf 5435957261) (lf 9371972933313251541088) (lf 5435957261) (lf 5435957261)) (node (lf 4765294659) (lf 17181376688) (lf 4765294659) (lf 4765294659)) (lf 8389500973) (lf 963857190602063902)) (node (node (lf 1946378253) (lf 1044959918455324698) (lf 1946378253) (lf 1946378253)) (lf 59929625501773) (lf 2007269) (lf 117656804851798)) (node (node (lf 1035920284480454790) (lf 5682263784414951669772) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 134155184144532) (lf 3162383) (lf 102258474139676))) (node (node (node (lf 1253521) (lf 9297996778346138517550) (lf 1253521) (lf 1253521)) (node (lf 1098979476296319140) (lf 1153042460818767892) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 107598678076773038304280644) (lf 3482023)) (node (node (lf 12013707411) (lf 124803965763596) (lf 12013707411) (lf 12013707411)) (node (lf 98530627489893313900199942) (lf 17181425848) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8523735087) (lf 94566926450732)) (node (node (lf 2080563215) (lf 1022438072832983078) (lf 2080563215) (lf 2080563215)) (lf 8707800064226900869260) (lf 16577781975) (lf 138547391594616)) (node (node (lf 15637881001) (lf 8117306059743079727116) (lf 15637881001) (lf 15637881001)) (lf 1777753) (lf 3162395) (lf 963883575726948380)))) (node (node (node (node (lf 548883) (lf 8412490003615593103390) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 666610816484802574) (lf 97318390243469) (lf 97318390243469)) (lf 12839492374438441746460) (lf 3440955)) (node (node (lf 13624369291) (lf 1144040757645852726) (lf 13624369291) (lf 13624369291)) (node (lf 104466155389082) (lf 1044917583902130198) (lf 104466155389082) (lf 104466155389082)) (lf 66527500755017) (lf 3441023)) (node (node (lf 963857191877664902) (lf 124806918995988) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 5973352521) (lf 990906273539784784) (lf 5973352521) (lf 5973352521)) (lf 15638077617) (lf 125353251864630)) (node (node (lf 11208532131) (lf 127558584090728) (lf 11208532131) (lf 11208532131)) (lf 1071971074416623758) (lf 1720444884832141406) (lf 1026915279751708700))) (node (node (node (lf 565253) (lf 9298077834343338311710) (lf 565253) (lf 565253)) (node (lf 131403519221903) (lf 101164599984142) (lf 131403519221903) (lf 131403519221903)) (lf 69825364418591) (lf 3244369)) (node (node (lf 113810124955787) (lf 9298185936127558189114) (lf 113810124955787) (lf 113810124955787)) (node (lf 8388976669) (lf 104465417142308) (lf 8388976669) (lf 8388976669)) (lf 1941675) (lf 123154362794012)) (node (node (lf 10404098780955983101962) (lf 1022438071759241238) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 13758980291) (lf 2023603) (lf 1135019265209892940)) (node (node (lf 8412490009117514285188) (lf 1044959922079203408) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15101206673) (lf 3547567) (lf 1144009971319816220))) (node (node (node (lf 335897) (lf 9371756731943835041836) (lf 335897) (lf 335897)) (node (lf 3959873587) (lf 1153006176934510612) (lf 3959873587) (lf 3959873587)) (lf 1153045214430691536) (lf 3391845)) (node (node (lf 14026940559) (lf 1022395190134030348) (lf 14026940559) (lf 14026940559)) (node (lf 1613893) (lf 118760007925848) (lf 1613893) (lf 1613893)) (lf 1941709) (lf 86870345056286)) (node (node (lf 1946329101) (lf 1022424878559035428) (lf 1946329101) (lf 1946329101)) (lf 100344827939109294114947084) (lf 8523817079) (lf 1035951068523839584)) (node (node (lf 2751782949) (lf 8117234002149041668108) (lf 2751782949) (lf 2751782949)) (lf 52232775720983) (lf 3326223) (lf 138546787041308))) (node (node (node (lf 1646745) (lf 9298167915131978907694) (lf 1646745) (lf 1646745)) (node (lf 1098979476296204436) (lf 7674539171474529533974) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 9003074085041039229124) (lf 3375481)) (node (node (lf 801725406134829203) (lf 1022399588314824718) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 127007486173379) (lf 140751448506448) (lf 127007486173379) (lf 127007486173379)) (lf 1958095) (lf 1144009971924451374)) (node (node (lf 52228882882575) (lf 124808529838160) (lf 52228882882575) (lf 52228882882575)) (lf 1695823) (lf 1693419988264583256) (lf 1144052852877934716)) (node (node (lf 11745468587) (lf 140749300662284) (lf 11745468587) (lf 11745468587)) (lf 15101272279) (lf 3178785) (lf 117655797940252)))) (node (node (node (node (lf 1138823) (lf 8264952079822667284510) (lf 1138823) (lf 1138823)) (node (lf 1062946280693907620) (lf 855766402102116366) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1810637) (lf 3178821)) (node (node (lf 80999653353768227677749252) (lf 8265060181606887161914) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 483373) (lf 104465953931290) (lf 483373) (lf 483373)) (lf 13282128667113555558440) (lf 86870344319004)) (node (node (lf 5972893719) (lf 1022435872601735188) (lf 5972893719) (lf 5972893719)) (node (lf 14027399367) (lf 1153042465382170712) (lf 14027399367) (lf 14027399367)) (lf 1071986469257216176) (lf 138547525812278)) (node (node (lf 1351717) (lf 124807723860036) (lf 1351717) (lf 1351717)) (lf 53331750395921) (lf 140204310388927) (lf 1144008871808172060))) (node (node (node (lf 1613957) (lf 8265105202209998159902) (lf 1613957) (lf 1613957)) (node (lf 8781442908838841073806) (lf 891790797853736974) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 6510338141) (lf 3178841)) (node (node (lf 7600842263877932630150) (lf 8265105227498765598796) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 140200551866527) (lf 882806693175001126) (lf 140200551866527) (lf 140200551866527)) (lf 1859787) (lf 138547525812252)) (node (node (lf 10671579283) (lf 101165405331482) (lf 10671579283) (lf 10671579283)) (lf 1695947) (lf 8389599349) (lf 113258624122958)) (node (node (lf 30239724216359) (lf 140752723837016) (lf 30239724216359) (lf 30239724216359)) (lf 14832836757) (lf 3260681) (lf 927840484519739420))) (node (node (node (lf 1187975) (lf 9297996777246626889772) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 936849887495585812) (lf 12550824099) (lf 12550824099)) (lf 827491) (lf 3408231)) (node (node (lf 1204243) (lf 1022408384273760268) (lf 1204243) (lf 1204243)) (node (lf 125907840311491) (lf 140750643134532) (lf 125907840311491) (lf 125907840311491)) (lf 15906676909) (lf 1144001175831429150)) (node (node (lf 6241361933) (lf 140752723410980) (lf 6241361933) (lf 6241361933)) (lf 121510062301381) (lf 8523800679) (lf 1144037459715145824)) (node (node (lf 11879653543) (lf 675616916227932172) (lf 11879653543) (lf 11879653543)) (lf 135804250415303) (lf 3277077) (lf 963872580610506780))) (node (node (node (lf 1006739467) (lf 9297996781644673400884) (lf 1006739467) (lf 1006739467)) (node (lf 101716906541208) (lf 104465417027606) (lf 101716906541208) (lf 101716906541208)) (lf 9003074083391570215076) (lf 3473785)) (node (node (lf 10182836931263069331460) (lf 1022424877082640398) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8486430125394151096454) (lf 17181376606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040911023) (lf 927840488210939956)) (node (node (lf 105014031999119) (lf 17181728944) (lf 105014031999119) (lf 105014031999119)) (lf 52232238784527) (lf 1024123) (lf 837756396002066460)) (node (node (lf 11745452195) (lf 104463000649740) (lf 11745452195) (lf 11745452195)) (lf 1008925627905540248) (lf 3326241) (lf 1035951066443415580)))) (node (node (node (node (lf 1597579) (lf 1134993975837900830) (lf 1597579) (lf 1597579)) (node (lf 1062946280693858444) (lf 1153003977508569102) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 53332690001999) (lf 3162439)) (node (node (lf 918813498284261508) (lf 9298086856935755857978) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 434221) (lf 101165405290522) (lf 434221) (lf 434221)) (lf 15638241449) (lf 95666571690012)) (node (node (lf 10268893333) (lf 1022401787874983958) (lf 10268893333) (lf 10268893333)) (lf 14564270277) (lf 974965) (lf 1135009369605242938)) (node (node (lf 88255274414891845003001860) (lf 1022435875957178438) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 12396644407632502259728) (lf 140204243271870) (lf 918829986595848220))) (node (node (node (lf 319495) (lf 9298167906335885885470) (lf 319495) (lf 319495)) (node (lf 11879702701) (lf 990869989656068110) (lf 11879702701) (lf 11879702701)) (lf 6510321753) (lf 3342681)) (node (node (lf 1140973581) (lf 9298167932724164952142) (lf 1140973581) (lf 1140973581)) (node (lf 139650796044446) (lf 12752191664) (lf 139650796044446) (lf 139650796044446)) (lf 8389501029) (lf 810734803271188510)) (node (node (lf 12550627475) (lf 1022425977399590938) (lf 12550627475) (lf 12550627475)) (lf 1679437) (lf 7852564533) (lf 1144027564110495822)) (node (node (lf 127005338443943) (lf 17181728862) (lf 127005338443943) (lf 127005338443943)) (lf 134155184308420) (lf 3244301) (lf 1035926877187244060))) (node (node (node (lf 1187973) (lf 9371954890327439704108) (lf 1187973) (lf 1187973)) (node (lf 101716973740197) (lf 990896381559013396) (lf 101716973740197) (lf 101716973740197)) (lf 1859779) (lf 3211625)) (node (node (lf 3422740499) (lf 1022425976460066828) (lf 3422740499) (lf 3422740499)) (node (lf 15369609413) (lf 140752253747292) (lf 15369609413) (lf 15369609413)) (lf 8523735143) (lf 927836090164428844)) (node (node (lf 1302559) (lf 1022424878693253158) (lf 1302559) (lf 1302559)) (lf 121509793800333) (lf 7986798647) (lf 1144039658604183652)) (node (node (lf 12416524453) (lf 693631314737446924) (lf 12416524453) (lf 12416524453)) (lf 118761685827734) (lf 3211543) (lf 102262634922012))) (node (node (node (lf 9597722763) (lf 963872580610506806) (lf 9597722763) (lf 9597722763)) (node (lf 12416516248) (lf 101165136855062) (lf 12416516248) (lf 12416516248)) (lf 108203214782563297027211302) (lf 3391869)) (node (node (lf 1237015) (lf 78071970119694) (lf 1237015) (lf 1237015)) (node (lf 1646665) (lf 936856480941473860) (lf 1646665) (lf 1646665)) (lf 17248936145) (lf 1035926879268028468)) (node (node (lf 104464276177038) (lf 124807858815046) (lf 104464276177038) (lf 104464276177038)) (lf 100949364644899552838074382) (lf 14020088513050675347548) (lf 1035914782559158300)) (node (node (lf 6862972516324592599178) (lf 936825694615896076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14765605018) (lf 3309863) (lf 125352379449372))))) (node (node (node (node (node (lf 90119) (lf 138546787581980) (lf 90119) (lf 90119)) (node (lf 97318390292645) (lf 1153049057351761932) (lf 97318390292645) (lf 97318390292645)) (lf 53332555702301) (lf 3473719)) (node (node (lf 11476787339) (lf 1135032458745249846) (lf 11476787339) (lf 11476787339)) (node (lf 105015911211163) (lf 936831192174034966) (lf 105015911211163) (lf 105015911211163)) (lf 9076870067985174806694) (lf 3359103)) (node (node (lf 711652314142883974) (lf 1022407285298987028) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 5436416069) (lf 8117540284307098763344) (lf 5436416069) (lf 5436416069)) (lf 15906513073) (lf 112159112134710)) (node (node (lf 794653) (lf 127558584041576) (lf 794653) (lf 794653)) (lf 1071971074416656582) (lf 2089087) (lf 918828887084204060))) (node (node (node (lf 106501) (lf 837756400163045406) (lf 106501) (lf 106501)) (node (lf 105015240155303) (lf 96766553473038) (lf 105015240155303) (lf 105015240155303)) (lf 69825498701855) (lf 3359055)) (node (node (lf 43433863667727) (lf 8486511182484352008250) (lf 43433863667727) (lf 43433863667727)) (node (lf 1024029) (lf 1153042461221421082) (lf 1024029) (lf 1024029)) (lf 1958125) (lf 113258757996572)) (node (node (lf 14564139161) (lf 1022425977131155478) (lf 14564139161) (lf 14564139161)) (lf 1663051) (lf 2007267) (lf 1026932871938015237)) (node (node (lf 99517413531813) (lf 1022435876628267088) (lf 99517413531813) (lf 99517413531813)) (lf 15101206733) (lf 141304291885280) (lf 1035923578652311580))) (node (node (node (lf 1630343) (lf 1134993975838441502) (lf 1630343) (lf 1630343)) (node (lf 797232803100295312) (lf 828747003763834900) (lf 797232803100295312) (lf 797232803100295312)) (lf 141302345474265) (lf 3375457)) (node (node (lf 663569) (lf 9298194964217533874272) (lf 663569) (lf 663569)) (node (lf 13356277955) (lf 107764891648068) (lf 13356277955) (lf 13356277955)) (lf 7315497005) (lf 1008893186875850782)) (node (node (lf 237595) (lf 1022408385884373028) (lf 237595) (lf 237595)) (lf 51132727140365) (lf 16443547829) (lf 1144031962157006934)) (node (node (lf 1035923583082487942) (lf 792714907673067532) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1761367) (lf 3211535) (lf 117653515976732))) (node (node (node (lf 1384593) (lf 9371783754641110941742) (lf 1384593) (lf 1384593)) (node (lf 1098979476296319124) (lf 140747421237268) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 107598678076773038304280612) (lf 3424627)) (node (node (lf 10403111059) (lf 1044959917515800588) (lf 10403111059) (lf 10403111059)) (node (lf 98531217785703672605851654) (lf 140750777417798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7449731119) (lf 1135001673023848492)) (node (node (lf 6375596055) (lf 1044959919260631078) (lf 6375596055) (lf 6375596055)) (lf 8707854109071898132620) (lf 139654554501334) (lf 138547525812344)) (node (node (lf 1400875) (lf 1153011673955860492) (lf 1400875) (lf 1400875)) (lf 66526963769431) (lf 3195163) (lf 1008919572671741980)))) (node (node (node (node (lf 1138821) (lf 9297933719155262193694) (lf 1138821) (lf 1138821)) (node (lf 130304007577765) (lf 5682272792713718054926) (lf 130304007577765) (lf 130304007577765)) (lf 1843421) (lf 3309885)) (node (node (lf 7453250302387237781643) (lf 138546787582006) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816283967642) (lf 140747555454998) (lf 102816283967642) (lf 102816283967642)) (lf 66527500754985) (lf 3473791)) (node (node (lf 963857191810515078) (lf 1022424877485293588) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7047094345) (lf 1153042464845299792) (lf 7047094345) (lf 7047094345)) (lf 17248690353) (lf 126452763508790)) (node (node (lf 11476967587) (lf 1022425980218163268) (lf 11476967587) (lf 11476967587)) (lf 1071970524325265550) (lf 1720444884832075870) (lf 1035922479140667420))) (node (node (node (lf 1155205) (lf 7896134291938117009438) (lf 1155205) (lf 1155205)) (node (lf 105015105904783) (lf 140749837549582) (lf 105015105904783) (lf 105015105904783)) (lf 69825364353055) (lf 3260753)) (node (node (lf 113811198828687) (lf 9298194943326812946490) (lf 113811198828687) (lf 113811198828687)) (node (lf 11658900732827557789724) (lf 140749300858916) (lf 11658900732827557789724) (lf 11658900732827557789724)) (lf 1958115) (lf 125353251864604)) (node (node (lf 10404224882845128286226) (lf 124804636852246) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1679563) (lf 1859763) (lf 1144026464464650316)) (node (node (lf 8412526037914533249156) (lf 140752723771472) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8265082710607389065360) (lf 3178761) (lf 98959670804508))) (node (node (node (lf 598041) (lf 1144008871808253996) (lf 598041) (lf 598041)) (node (lf 12550840499) (lf 104465417011220) (lf 12550840499) (lf 12550840499)) (lf 123709823844560) (lf 3424613)) (node (node (lf 11879456909) (lf 1022398488668962828) (lf 11879456909) (lf 11879456909)) (node (lf 11953832472922519257092) (lf 120959031181404) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1941677) (lf 1134993976442454046)) (node (node (lf 237589) (lf 1022431475628900388) (lf 237589) (lf 237589)) (lf 121510062301387) (lf 8121147495) (lf 1135030260326170720)) (node (node (lf 7046766631) (lf 666609716973174796) (lf 7046766631) (lf 7046766631)) (lf 48934106488855) (lf 3178773) (lf 139646432886812))) (node (node (node (lf 1646761) (lf 9298194936729743179822) (lf 1646761) (lf 1646761)) (node (lf 1396180759362289702) (lf 693636812295585814) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 9003074085041039229092) (lf 3408249)) (node (node (lf 1220629) (lf 1022401787338113038) (lf 1220629) (lf 1220629)) (node (lf 127008023044291) (lf 118759604600920) (lf 127008023044291) (lf 127008023044291)) (lf 1958063) (lf 98964972421172)) (node (node (lf 87421577519247) (lf 124809335144540) (lf 87421577519247) (lf 87421577519247)) (lf 44535523139655) (lf 13872496543863466164312) (lf 774706000279355420)) (node (node (lf 11611234467) (lf 104465953816588) (lf 11611234467) (lf 11611234467)) (lf 14564384969) (lf 3211553) (lf 1135024762163740700)))) (node (node (node (node (lf 1204359) (lf 810734802398773278) (lf 1204359) (lf 1204359)) (node (lf 8707655931444491223180) (lf 8117243010447808053262) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 2072797) (lf 3195205)) (node (node (lf 81000833945388945089052676) (lf 9298077849736501100602) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 483357) (lf 936849887898239002) (lf 483357) (lf 483357)) (lf 15638257893) (lf 86870478536732)) (node (node (lf 204821) (lf 1022438071625023508) (lf 204821) (lf 204821)) (node (lf 14564270279) (lf 140751984640088) (lf 14564270279) (lf 14564270279)) (lf 1153052362329948336) (lf 139647037456438)) (node (node (lf 55528894341157) (lf 1044959921273897028) (lf 55528894341157) (lf 55528894341157)) (lf 12396644407632502292552) (lf 140754603131118) (lf 810743593928343580))) (node (node (node (lf 1105927) (lf 9298122870339612098590) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651726) (lf 1153030365788028942) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 53332690018385) (lf 3211609)) (node (node (lf 7600842271574581174406) (lf 8412724216084984234060) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 140200551768223) (lf 1044936279760633894) (lf 140200551768223) (lf 140200551768223)) (lf 1859755) (lf 139646903238684)) (node (node (lf 102815008776331) (lf 124806919045146) (lf 102815008776331) (lf 102815008776331)) (lf 13893197963) (lf 8121131109) (lf 1135020364721520718)) (node (node (lf 56628540203047) (lf 124809334472796) (lf 56628540203047) (lf 56628540203047)) (lf 14564237461) (lf 3326217) (lf 963869282075574300))) (node (node (node (lf 1253511) (lf 8412724198492798189612) (lf 1253511) (lf 1253511)) (node (lf 12550824083) (lf 972878684514615316) (lf 12550824083) (lf 12550824083)) (lf 843875) (lf 3424615)) (node (node (lf 1543675923) (lf 124806382059532) (lf 1543675923) (lf 1543675923)) (node (lf 15369543875) (lf 140750777352262) (lf 15369543875) (lf 15369543875)) (lf 16980484269) (lf 810742499852582956)) (node (node (lf 761885) (lf 124806382272550) (lf 761885) (lf 761885)) (lf 114912724033677) (lf 8523800663) (lf 1035953267681312868)) (node (node (lf 12416524455) (lf 792718206208000012) (lf 12416524455) (lf 12416524455)) (lf 119311441649815) (lf 3293461) (lf 1008908577555300380))) (node (node (node (lf 1812045835) (lf 1008905280631341108) (lf 1812045835) (lf 1812045835)) (node (lf 12416614568) (lf 96767090343958) (lf 12416614568) (lf 12416614568)) (lf 57731273252903) (lf 3187075)) (node (node (lf 12147925139) (lf 1022425976594284558) (lf 12147925139) (lf 12147925139)) (node (lf 8486466154191170060422) (lf 114361960742992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17114718415) (lf 927840488345157684)) (node (node (lf 87421510402190) (lf 17181311099) (lf 87421510402190) (lf 87421510402190)) (lf 52232104501263) (lf 1040507) (lf 927828389891653660)) (node (node (lf 12550791339) (lf 7969876222341210996748) (lf 12550791339) (lf 12550791339)) (lf 14832722075) (lf 3195173) (lf 123153356161052)))) (node (node (node (node (lf 1335443) (lf 7527109338470707314718) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 828747003361181710) (lf 1433647) (lf 1433647)) (lf 69825498701911) (lf 3227975)) (node (node (lf 7527046280383705464964) (lf 8265105217603160948794) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 434205) (lf 1044936278955327514) (lf 434205) (lf 434205)) (lf 1049465172316979368) (lf 98964972404764)) (node (node (lf 12416393367) (lf 1022407285433204758) (lf 12416393367) (lf 12416393367)) (lf 15638012101) (lf 958547) (lf 1135009369739460666)) (node (node (lf 99517145063587) (lf 1022438074980466758) (lf 99517145063587) (lf 99517145063587)) (lf 12396644407632368042000) (lf 17249067261) (lf 927837185984806940))) (node (node (node (lf 581639) (lf 9371954882630858309662) (lf 581639) (lf 581639)) (node (lf 11879702697) (lf 1044913185855619086) (lf 11879702697) (lf 11879702697)) (lf 6510321745) (lf 3195229)) (node (node (lf 139279) (lf 9298194958719975735382) (lf 139279) (lf 139279)) (node (lf 1144019321196232862) (lf 118759605272664) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 7315693645) (lf 837756401035460638)) (node (node (lf 12550627467) (lf 1022431474957811738) (lf 12550627467) (lf 12550627467)) (lf 42336231399437) (lf 16980549861) (lf 1008923973335646294)) (node (node (lf 127005338427555) (lf 140753059471464) (lf 127005338427555) (lf 127005338427555)) (lf 120960776175764) (lf 3260685) (lf 98964099989532))) (node (node (node (lf 1253509) (lf 9298185928430976794668) (lf 1253509) (lf 1253509)) (node (lf 101716973740181) (lf 104463537520660) (lf 101716973740181) (lf 101716973740181)) (lf 1859747) (lf 3391851)) (node (node (lf 5570224147) (lf 1022431474018287628) (lf 5570224147) (lf 5570224147)) (node (lf 8412634141899923931268) (lf 17181311070) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449927759) (lf 963864887183458348)) (node (node (lf 2080595991) (lf 1022425978204897318) (lf 2080595991) (lf 2080595991)) (lf 130306960629901) (lf 7986667575) (lf 1135033558861054054)) (node (node (lf 15637749925) (lf 1153006176397639692) (lf 15637749925) (lf 15637749925)) (lf 135254427492502) (lf 3227927) (lf 1135009369000722460))) (node (node (node (lf 10403029131) (lf 102262634922038) (lf 10403029131) (lf 10403029131)) (node (lf 101716906541208) (lf 140749837615126) (lf 101716906541208) (lf 101716906541208)) (lf 128108608413863) (lf 3416479)) (node (node (lf 47832447049751) (lf 124804099981326) (lf 47832447049751) (lf 47832447049751)) (node (lf 4899528773) (lf 990899676470018116) (lf 4899528773) (lf 4899528773)) (lf 17248936113) (lf 1035926879402246196)) (node (node (lf 855771350710796430) (lf 124808529903696) (lf 855771350710796430) (lf 855771350710796430)) (lf 114912858300615) (lf 1153060609204256988) (lf 1134993975837704220)) (node (node (lf 1417261) (lf 1153040261258608652) (lf 1417261) (lf 1417261)) (lf 14765605018) (lf 3457327) (lf 1135032458745249820))))) (node (node (node (node (node (lf 155659) (lf 139646433427484) (lf 155659) (lf 155659)) (node (lf 97318390292621) (lf 5534689832924518449166) (lf 97318390292621) (lf 97318390292621)) (lf 68725718491165) (lf 3522871)) (node (node (lf 13624270987) (lf 1144039658134208566) (lf 13624270987) (lf 13624270987)) (node (lf 104466155454634) (lf 990874387702579222) (lf 104466155454634) (lf 104466155454634)) (lf 1908841) (lf 3383707)) (node (node (lf 7895918115861830975622) (lf 1022408384810631188) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 5973286981) (lf 972891875030270032) (lf 5973286981) (lf 5973286981)) (lf 17248886993) (lf 113258623778870)) (node (node (lf 10625756948515482959888) (lf 17181728952) (lf 10625756948515482959888) (lf 10625756948515482959888)) (lf 8781587041621250719886) (lf 14093884496544902529118) (lf 963864884028997660))) (node (node (node (lf 172037) (lf 9297996769550045495326) (lf 172037) (lf 172037)) (node (lf 97318524477583) (lf 140749300678670) (lf 97318524477583) (lf 97318524477583)) (lf 69825364418639) (lf 3457359)) (node (node (lf 81604190059559036492267526) (lf 1008908579166224442) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3557138461) (lf 140747823890458) (lf 3557138461) (lf 3557138461)) (lf 1941731) (lf 123154228576284)) (node (node (lf 1269787) (lf 1022431474689376278) (lf 1269787) (lf 1269787)) (lf 5302231115) (lf 2007219) (lf 1026932874152804428)) (node (node (lf 125906229502117) (lf 1022438075651555408) (lf 125906229502117) (lf 125906229502117)) (lf 14027432081) (lf 3416479) (lf 95665565057052))) (node (node (node (lf 335889) (lf 9372080983420424912926) (lf 335889) (lf 335889)) (node (lf 1466419) (lf 855768601528057876) (lf 1466419) (lf 1466419)) (lf 141302345474257) (lf 3473761)) (node (node (lf 9731956877) (lf 9371981940512506298464) (lf 9731956877) (lf 9731956877)) (node (lf 13624729795) (lf 108864403275846) (lf 13624729795) (lf 13624729795)) (lf 1941733) (lf 1008893187010068510)) (node (node (lf 6241361947) (lf 124806382256164) (lf 6241361947) (lf 6241361947)) (lf 51132458639373) (lf 2007221) (lf 1026943867054456837)) (node (node (lf 1035923583015338118) (lf 828743704692031500) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 48934106587159) (lf 3244303) (lf 123151745204252))) (node (node (node (lf 1646737) (lf 9298086850338686091310) (lf 1646737) (lf 1646737)) (node (lf 9002839869819446395028) (lf 828747003898052630) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 107598678076771388835266596) (lf 3473779)) (node (node (lf 12013723795) (lf 140752723214348) (lf 12013723795) (lf 12013723795)) (node (lf 98531217821735768226848774) (lf 972891881070067792) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1958119) (lf 1144008872278605868)) (node (node (lf 6375596047) (lf 15235219632) (lf 6375596047) (lf 6375596047)) (lf 8707854107422429315212) (lf 13872496543863466164312) (lf 139646903238776)) (node (node (lf 3154485291) (lf 104465416945676) (lf 3154485291) (lf 3154485291)) (lf 12691792317210438467608) (lf 3244315) (lf 1135020364117164060)))) (node (node (node (node (lf 1204357) (lf 9297942726354516951070) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 792716007318929422) (lf 130304007577741) (lf 130304007577741)) (lf 15101305037) (lf 3350935)) (node (node (lf 1155085) (lf 139646433427510) (lf 1155085) (lf 1155085)) (node (lf 855786745484361882) (lf 792724804217389082) (lf 855786745484361882) (lf 855786745484361882)) (lf 66527500738633) (lf 125353386082309)) (node (node (lf 1677910037) (lf 1022425976996937748) (lf 1677910037) (lf 1677910037)) (node (lf 7047159881) (lf 140751447769168) (lf 7047159881) (lf 7047159881)) (lf 1153052362330144976) (lf 8926462006)) (node (node (lf 11476983971) (lf 1022431477776384068) (lf 11476983971) (lf 11476983971)) (lf 1712209) (lf 141304358953151) (lf 94566053412892))) (node (node (node (lf 1220741) (lf 8265069173412979130398) (lf 1220741) (lf 1220741)) (node (lf 7010555477762724118670) (lf 104463134867470) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12913153249393488019486) (lf 3342673)) (node (node (lf 6420178585566483398790) (lf 1135009369001230394) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015911243935) (lf 936849888569327652) (lf 105015911243935) (lf 105015911243935)) (lf 1958091) (lf 8926461980)) (node (node (lf 10404224882845128286218) (lf 1044959918186889238) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 13758980235) (lf 135256306630834) (lf 963883575726948357)) (node (node (lf 8412526040113556504708) (lf 124809066037336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14832836805) (lf 3211529) (lf 837768490630152220))) (node (node (node (lf 598057) (lf 8264979109117012951084) (lf 598057) (lf 598057)) (node (lf 12148170915) (lf 140749300727828) (lf 12148170915) (lf 12148170915)) (lf 140752589652184) (lf 3457381)) (node (node (lf 14026940557) (lf 1022399588180606988) (lf 14026940557) (lf 14026940557)) (node (lf 97926681079912863791333380) (lf 127556100948072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16980484325) (lf 1134993976576671774)) (node (node (lf 6241361941) (lf 1022438072698765348) (lf 6241361941) (lf 6241361941)) (lf 114912724082829) (lf 8121147479) (lf 1135030260460388448)) (node (node (lf 7046766629) (lf 1153002877862707212) (lf 7046766629) (lf 7046766629)) (lf 52232641372183) (lf 3195157) (lf 918836583665713180))) (node (node (node (lf 7379454317793767374980) (lf 1135006070465806388) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1396180759362289686) (lf 1153006177068728342) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 8707908163813707907236) (lf 3424633)) (node (node (lf 83417800140907063963435012) (lf 1022407284896333838) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 127008023109831) (lf 140751985377368) (lf 127008023109831) (lf 127008023109831)) (lf 17114718439) (lf 837768495663366196)) (node (node (lf 105014032031895) (lf 127558583976040) (lf 105014032031895) (lf 105014032031895)) (lf 52232238784583) (lf 1693419988264484952) (lf 783713199668314140)) (node (node (lf 12550774955) (lf 140749837533196) (lf 12550774955) (lf 12550774955)) (lf 15101272265) (lf 3244321) (lf 1144031961552699420)))) (node (node (node (node (lf 1204363) (lf 9297969747952281223198) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907596) (lf 675618015739559950) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 15101305037) (lf 3260741)) (node (node (lf 81000834017453136398098436) (lf 7896134307331279798330) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1024059) (lf 972878684917268506) (lf 1024059) (lf 1024059)) (lf 15638257865) (lf 94567060045852)) (node (node (lf 5972893717) (lf 124804502634516) (lf 5972893717) (lf 5972893717)) (node (lf 15638012103) (lf 140752253075548) (lf 15638012103) (lf 15638012103)) (lf 1153052362061512880) (lf 918836587491065914)) (node (node (lf 88253503491431971867082756) (lf 140752723673156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 101553310987325458780586000) (lf 140754603131070) (lf 95661135872028))) (node (node (node (lf 122887) (lf 8486511167091189219358) (lf 122887) (lf 122887)) (node (lf 8781505959783715618958) (lf 936826794127523854) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 6510338137) (lf 3227993)) (node (node (lf 7600842271574514024582) (lf 8265105228598277226574) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015844126878) (lf 140749837746214) (lf 105015844126878) (lf 105015844126878)) (lf 1663147) (lf 139647037456412)) (node (node (lf 10671579275) (lf 101165405528090) (lf 10671579275) (lf 10671579275)) (lf 1663171) (lf 8121131061) (lf 1135020364855738446)) (node (node (lf 88859811084653856798556166) (lf 1044959922884509788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16443449493) (lf 3178765) (lf 1008905279020367900))) (node (node (node (lf 1384583) (lf 1008900882584829996) (lf 1384583) (lf 1384583)) (node (lf 1482805) (lf 101165002637332) (lf 1482805) (lf 1482805)) (lf 1876195) (lf 3457383)) (node (node (lf 1812111379) (lf 124806918930444) (lf 1812111379) (lf 1812111379)) (node (lf 13758963909) (lf 140751448440912) (lf 13758963909) (lf 13758963909)) (lf 15906480301) (lf 837764097616855084)) (node (node (lf 1946329101) (lf 124806919143462) (lf 1946329101) (lf 1946329101)) (lf 121510062301325) (lf 8523800631) (lf 1135032459349426276)) (node (node (lf 15637749927) (lf 828747003226963980) (lf 15637749927) (lf 15637749927)) (lf 135804250415255) (lf 3326229) (lf 1026922976333217820))) (node (node (node (lf 1812062219) (lf 9298167918430513791028) (lf 1812062219) (lf 1812062219)) (node (lf 12416614552) (lf 140749300744214) (lf 12416614552) (lf 12416614552)) (lf 108203214782563847118798918) (lf 3219847)) (node (node (lf 12147957909) (lf 1022431474152505358) (lf 12147957909) (lf 12147957909)) (node (lf 8486466157489772093574) (lf 120959030509660) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 17114718383) (lf 963869285229969460)) (node (node (lf 104464276209814) (lf 15235268792) (lf 104464276209814) (lf 104464276209814)) (lf 100949364644900102929465414) (lf 1007675) (lf 963857187447488540)) (node (node (lf 12550758563) (lf 882782499087351820) (lf 12550758563) (lf 12550758563)) (lf 1802442) (lf 3227941) (lf 1135030259721961500)))) (node (node (node (node (lf 1597587) (lf 7600896314765679738910) (lf 1597587) (lf 1597587)) (node (lf 25841409253391) (lf 855768601125404686) (lf 25841409253391) (lf 25841409253391)) (lf 53332690001951) (lf 3260743)) (node (node (lf 918828891447050372) (lf 8412679170193105797178) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1024053) (lf 140749837647898) (lf 1024053) (lf 1024053)) (lf 909421) (lf 98965106622492)) (node (node (lf 14563877015) (lf 1022408384944848918) (lf 14563877015) (lf 14563877015)) (lf 14564335817) (lf 958515) (lf 1144016568860000314)) (node (node (lf 99517413499043) (lf 124807858077766) (lf 99517413499043) (lf 99517413499043)) (lf 123709085573325) (lf 141304359002337) (lf 963865983540641820))) (node (node (node (lf 1171591) (lf 9298185920734395400222) (lf 1171591) (lf 1171591)) (node (lf 11879702673) (lf 140747018584078) (lf 11879702673) (lf 11879702673)) (lf 6510288977) (lf 3342685)) (node (node (lf 5435957263) (lf 8486529217773582450784) (lf 5435957263) (lf 5435957263)) (node (lf 139650795946142) (lf 120958628528220) (lf 139650795946142) (lf 139650795946142)) (lf 7315693613) (lf 918821194328277022)) (node (node (lf 837756402512576650) (lf 1022435873004388378) (lf 837756402512576650) (lf 837756402512576650)) (lf 51132727140421) (lf 2072821) (lf 1026938371845161046)) (node (node (lf 783718705347707014) (lf 5534662810227242549260) (lf 783718705347707014) (lf 783718705347707014)) (lf 134155184308372) (lf 3293453) (lf 1135006070465789980))) (node (node (node (lf 1384581) (lf 1135002771930923054) (lf 1384581) (lf 1384581)) (node (lf 101716973625493) (lf 1153040261795479572) (lf 101716973625493) (lf 101716973625493)) (lf 1876069) (lf 3457387)) (node (node (lf 10134659219) (lf 1022435872064864268) (lf 10134659219) (lf 10134659219)) (node (lf 1630279) (lf 140753059053672) (lf 1630279) (lf 1630279)) (lf 7449927727) (lf 1008900883457245228)) (node (node (lf 2080595983) (lf 1022431475763118118) (lf 2080595983) (lf 2080595983)) (lf 8707854109071898132676) (lf 17114783975) (lf 1144040758115811430)) (node (node (lf 12416589993) (lf 828752500785184780) (lf 12416589993) (lf 12416589993)) (lf 1108004270018969750) (lf 3277079) (lf 1144016568389681180))) (node (node (node (lf 11476770955) (lf 1135009369000722486) (lf 11476770955) (lf 11476770955)) (node (lf 1531963) (lf 104463671738390) (lf 1531963) (lf 1531963)) (lf 9076870068535266394310) (lf 3441021)) (node (node (lf 84023517438318590189256710) (lf 1044959917650018318) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5436416071) (lf 1153035867104346182) (lf 5436416071) (lf 5436416071)) (lf 16040730801) (lf 98964972961844)) (node (node (lf 253981) (lf 124809066774616) (lf 253981) (lf 253981)) (lf 114912858300559) (lf 140754468897004) (lf 783720896249823260)) (node (node (lf 3020251149) (lf 990868890144440332) (lf 3020251149) (lf 3020251149)) (lf 1654938) (lf 3522863) (lf 1144039658134208540))))) (node (node (node (node (node (lf 548875) (lf 1144052852273938460) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 5682263785514463297550) (lf 95119232770189) (lf 95119232770189)) (lf 12839492374438441746460) (lf 3391803)) (node (node (lf 11476885643) (lf 1135033558256894006) (lf 11476885643) (lf 11476885643)) (node (lf 104466155454618) (lf 1153042460952985622) (lf 104466155454618) (lf 104466155454618)) (lf 66527500755045) (lf 3408255)) (node (node (lf 963853893275631750) (lf 124806382125076) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 7047028805) (lf 1153040265822011472) (lf 7047028805) (lf 7047028805)) (lf 17248886961) (lf 123154228576310)) (node (node (lf 2617548835) (lf 124807724646468) (lf 2617548835) (lf 2617548835)) (lf 1071971074416656526) (lf 1720444884832141422) (lf 1008900880973791260))) (node (node (node (lf 303109) (lf 7896125284738862252062) (lf 303109) (lf 303109)) (node (lf 105015240155279) (lf 104465953832974) (lf 105015240155279) (lf 105015240155279)) (lf 52232641437727) (lf 3211601)) (node (node (lf 81605370651179753903570950) (lf 9298167921729048674362) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8389042221) (lf 828753601907441700) (lf 8389042221) (lf 8389042221)) (lf 1941707) (lf 123151744991239)) (node (node (lf 85231410240267290920763402) (lf 1022435872735952918) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 13893214411) (lf 2023651) (lf 112159112495180)) (node (node (lf 6641602578041397330052) (lf 124808529166416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15101206729) (lf 3514795) (lf 1135002771930857500))) (node (node (node (lf 598033) (lf 9297969755648862617644) (lf 598033) (lf 598033)) (node (lf 3691421747) (lf 693635712783958036) (lf 3691421747) (lf 3691421747)) (lf 141302345441489) (lf 3490145)) (node (node (lf 11879456911) (lf 1144037459111116896) (lf 11879456911) (lf 11879456911)) (node (lf 1017924579749298371) (lf 114361961414736) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 2072813) (lf 1026907585385365534)) (node (node (lf 1946378261) (lf 124806919127076) (lf 1946378261) (lf 1946378261)) (lf 100344827939109294114947140) (lf 2023543) (lf 1026943869269082208)) (node (node (lf 1384489) (lf 855765302456254476) (lf 1384489) (lf 1384489)) (lf 52232775721031) (lf 3260687) (lf 8053506076))) (node (node (node (lf 1384601) (lf 9298122879135705120814) (lf 1384601) (lf 1384601)) (node (lf 1098977826827436180) (lf 855768601662275606) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 128108474179749) (lf 3252619)) (node (node (lf 12013756563) (lf 1022398488803180558) (lf 12013756563) (lf 12013756563)) (node (lf 118211393151171) (lf 114361558089808) (lf 118211393151171) (lf 118211393151171)) (lf 2089199) (lf 1135002772535476270)) (node (node (lf 52228882915343) (lf 124807724531780) (lf 52228882915343) (lf 52228882915343)) (lf 8707854109071898083468) (lf 1693419988264583272) (lf 1144052852743716988)) (node (node (lf 3959808043) (lf 990888684440748044) (lf 3959808043) (lf 3959808043)) (lf 12691900407449987383320) (lf 3277083) (lf 1144027563506122780)))) (node (node (node (node (lf 1335429) (lf 6862999530218191224862) (lf 1335429) (lf 1335429)) (node (lf 792728653582860428) (lf 828744804337893390) (lf 792728653582860428) (lf 792728653582860428)) (lf 16980386013) (lf 3547567)) (node (node (lf 42334217805837) (lf 1144052852273938486) (lf 42334217805837) (lf 42334217805837)) (node (lf 483381) (lf 140749300776986) (lf 483381) (lf 483381)) (lf 66527500738601) (lf 126452897726469)) (node (node (lf 204823) (lf 1022431474555158548) (lf 204823) (lf 204823)) (node (lf 13490512069) (lf 990910671586295896) (lf 13490512069) (lf 13490512069)) (lf 1153052362330144944) (lf 138547391594550)) (node (node (lf 8338730055520019054755) (lf 1022435875822960708) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 53331750412365) (lf 141304358887615) (lf 1135001672419213340))) (node (node (node (lf 1351813) (lf 9298086841542593069086) (lf 1351813) (lf 1351813)) (node (lf 8781505959783715651750) (lf 140750240202766) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1843297) (lf 3473751)) (node (node (lf 7600770206283894702214) (lf 9372080998813587701818) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 140200551866543) (lf 140749300875302) (lf 140200551866543) (lf 140200551866543)) (lf 1958059) (lf 138547391594524)) (node (node (lf 102815008776339) (lf 1022408385213284378) (lf 102815008776339) (lf 102815008776339)) (lf 13893198019) (lf 2007157) (lf 1008919575154917454)) (node (node (lf 1368103) (lf 1044959922616074328) (lf 1368103) (lf 1368103)) (lf 16443482329) (lf 3227913) (lf 918833285130780700))) (node (node (node (lf 79791760605869320014184452) (lf 8412553061706957799468) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12148170899) (lf 104465953882132) (lf 12148170899) (lf 12148170899)) (lf 140752589652176) (lf 3359079)) (node (node (lf 14027202705) (lf 1022407284762116108) (lf 14027202705) (lf 14027202705)) (node (lf 11953940559313576148996) (lf 17181425840) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15906676941) (lf 1144001175697211422)) (node (node (lf 237581) (lf 1044959919126413348) (lf 237581) (lf 237581)) (lf 121509793849485) (lf 8121147447) (lf 1144037459580928096)) (node (node (lf 11342766245) (lf 8117243009348296425484) (lf 11342766245) (lf 11342766245)) (lf 103367511432038939215151174) (lf 3227925) (lf 927843783054671900))) (node (node (node (lf 1138699) (lf 1144013269854765108) (lf 1138699) (lf 1138699)) (node (lf 1396180759362191382) (lf 101166882144278) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 9003056068993060733092) (lf 3449251)) (node (node (lf 10182728842672787832836) (lf 1022408384407977998) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7896134315035445444742) (lf 140752253812828) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040911055) (lf 918833288956182580)) (node (node (lf 105014032031887) (lf 17181311075) (lf 105014032031887) (lf 105014032031887)) (lf 44535523106831) (lf 1693419988130267224) (lf 810734797835190300)) (node (node (lf 11611234443) (lf 990896381022142476) (lf 11611234443) (lf 11611234443)) (lf 15101272217) (lf 3277089) (lf 1026943867054456860)))) (node (node (node (node (lf 1335435) (lf 837756396002263070) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 8559964868217642598414) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 16980386013) (lf 3293509)) (node (node (lf 774698310208405636) (lf 927843785873408058) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8389091373) (lf 990893083426783258) (lf 8389091373) (lf 8389091373)) (lf 15638257833) (lf 95666437472284)) (node (node (lf 729113) (lf 1044959918052671508) (lf 729113) (lf 729113)) (lf 14027399365) (lf 1153051262549885104) (lf 927843786745823290)) (node (node (lf 88255274378863047984037892) (lf 1022431477910601798) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12396644407632502292496) (lf 140754603065534) (lf 837765192095219740))) (node (node (node (lf 188423) (lf 1008893186003435550) (lf 188423) (lf 188423)) (node (lf 8781505959233624260750) (lf 1153035863346249742) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6510338129) (lf 3277145)) (node (node (lf 1187857) (lf 9298122896727891165262) (lf 1187857) (lf 1187857)) (node (lf 139650796044462) (lf 891803991993270310) (lf 139650796044462) (lf 139650796044462)) (lf 1071986468854513834) (lf 774706006252159006)) (node (node (lf 12550660251) (lf 1022424877887946778) (lf 12550660251) (lf 12550660251)) (lf 1663115) (lf 8389566565) (lf 1144027563976278094)) (node (node (lf 96218610196643) (lf 127558583386206) (lf 96218610196643) (lf 96218610196643)) (lf 14832672917) (lf 3195149) (lf 1026919677798285340))) (node (node (node (lf 1646727) (lf 9298167914032467279916) (lf 1646727) (lf 1646727)) (node (lf 3557072917) (lf 140749837598740) (lf 3557072917) (lf 3557072917)) (lf 1892579) (lf 3539303)) (node (node (lf 1812127763) (lf 1022424876948422668) (lf 1812127763) (lf 1812127763)) (node (lf 15369576645) (lf 140751985311832) (lf 15369576645) (lf 15369576645)) (lf 1957999) (lf 918828890909671468)) (node (node (lf 6241361933) (lf 124807321796646) (lf 6241361933) (lf 6241361933)) (lf 130306155323533) (lf 7986798679) (lf 1135032459483644004)) (node (node (lf 11879653541) (lf 855768600991186956) (lf 11879653541) (lf 11879653541)) (lf 135254427492550) (lf 3162391) (lf 1035930175722176540))) (node (node (node (lf 2885804043) (lf 9372080995515052818484) (lf 2885804043) (lf 2885804043)) (node (lf 101716906541208) (lf 104465953898518) (lf 101716906541208) (lf 101716906541208)) (lf 108203214782563847118798886) (lf 3375485)) (node (node (lf 810731505810817156) (lf 1022438071222370318) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8486466157489704943750) (lf 17181425758) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040714415) (lf 1008905281503756340)) (node (node (lf 104464276209806) (lf 124807724597316) (lf 104464276209806) (lf 104464276209806)) (lf 100949364644900102929465358) (lf 2072701) (lf 1008893184392282140)) (node (node (lf 12550758539) (lf 1153029266142167052) (lf 12550758539) (lf 12550758539)) (lf 1802394) (lf 3260709) (lf 1144037459110920220)))) (node (node (node (node (lf 1597603) (lf 7896044219945569435678) (lf 1597603) (lf 1597603)) (node (lf 1360147563759878182) (lf 693632414249074702) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 69825498701903) (lf 3342663)) (node (node (lf 918828891648401540) (lf 963872582892437562) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 368669) (lf 104463940173850) (lf 368669) (lf 368669)) (lf 909355) (lf 102263507337244)) (node (node (lf 12416393365) (lf 124806919012374) (lf 12416393365) (lf 12416393365)) (lf 15638077641) (lf 111830139851395718072385586) (lf 927853682350473292)) (node (node (lf 125905692565667) (lf 1044959921408114758) (lf 125905692565667) (lf 125905692565667)) (lf 14027448525) (lf 17249067233) (lf 1008901980485435420))) (node (node (node (lf 1237127) (lf 9298194927933650157598) (lf 1237127) (lf 1237127)) (node (lf 11879686313) (lf 8117243013746342936596) (lf 11879686313) (lf 11879686313)) (lf 12986944728738600517712) (lf 3277151)) (node (node (lf 139277) (lf 9298185957018279116896) (lf 139277) (lf 139277)) (node (lf 1597507) (lf 12349472862) (lf 1597507) (lf 1597507)) (lf 8389501005) (lf 927828393583034398)) (node (node (lf 1946378261) (lf 1022438072027676698) (lf 1946378261) (lf 1946378261)) (lf 44535388872717) (lf 16980549813) (lf 1035945571099918422)) (node (node (lf 8486285992611741450374) (lf 639588119208902668) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 134154915709076) (lf 3326221) (lf 1144013269854748700))) (node (node (node (lf 1646725) (lf 8264979110216524578862) (lf 1646725) (lf 1646725)) (node (lf 828761849185206420) (lf 990873288190951444) (lf 828761849185206420) (lf 828761849185206420)) (lf 57731139018789) (lf 3285391)) (node (node (lf 10403094675) (lf 1022438071088152588) (lf 10403094675) (lf 10403094675)) (node (lf 56630687948871) (lf 12752191582) (lf 56630687948871) (lf 56630687948871)) (lf 8523735119) (lf 1035922481221517356)) (node (node (lf 6375596059) (lf 1022435873809694758) (lf 6375596059) (lf 6375596059)) (lf 8117504253868195217548) (lf 17114783959) (lf 1144040758250029158)) (node (node (lf 15637815465) (lf 7969732107153134878732) (lf 15637815465) (lf 15637815465)) (lf 135254360244374) (lf 3326231) (lf 963882476215304220))) (node (node (node (lf 13624254603) (lf 1135024762163740726) (lf 13624254603) (lf 13624254603)) (node (lf 11585104749883086422042) (lf 140750240268310) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 9076870068535266394278) (lf 3473789)) (node (node (lf 84023517546408279848181766) (lf 1022399588717477908) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 5973286983) (lf 1153042464174211142) (lf 5973286983) (lf 5973286983)) (lf 17248919761) (lf 1135006071070359604)) (node (node (lf 6509813789) (lf 124809335210076) (lf 6509813789) (lf 6509813789)) (lf 114912858267791) (lf 140754468896988) (lf 810742494416699420)) (node (node (lf 3020201997) (lf 1153042460281896972) (lf 3020201997) (lf 3020201997)) (lf 1810525) (lf 3359031) (lf 1135033558256893980))))))
set_option maxRecDepth 524288 in
private def p19090 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe40da40f1804a03c2077c02501dd0b8e01d82e285c300ec17042e580760b922c4c5730b1118ee33d86488c571a1432745ff8d0a17fa30ac65f0c2917de32f85f68b77197c2dd45c78cbe171a30ec65f0c55186e32f861c8bb7199c2ed45cf8cce173a307c6670c35181630786048943198425046398cde19b2306c60d0c7918b630686388c3f183431646138c1a187a305c6410c1517e632085f88bc719d431d45b38cea184a2d6c6750bc5147e332851e809f16cc02745ab8b5a013a2bcc5ab009d09fe2ba827e8ae315c42bc446388a2118a232c45108c90dee021837a97fb00f45fe45b7807e16da5dfc03d177d2f9e22b8be697eb13245fa4bf389922fca5e8c1e917a1197627a865c96cb010c5b24b97807e2e5a5b9c4df16e52d3e0168b4e96a700b45a941bd808206f20e0c0410381071602081c485e7010c17942f780860bda178c04305e10bbe02182ee85eb010c17a4b1b80862c6a0e1c041038506a601781a8813b00ac04e4099805602620c7c45b031d0b1e22c82c681ef00b407b40b1807a02c205ac03d0169120e22b8482820b00fc0824107807e041a085c03f0215042601f8108816700f405940ad807a02b2057c03d015d026e015809a813f00ac04f4103807e040a235c45508d511be22a846e8903115c240447f88ae11fa23ec45708f9069e01781a6835700bc0d541ad805e06b216dc03105b511b622a846c88e311542384b37807a2cda5f4c4cb17d12e160208b84980729d40b18ada881b10341fa4c01815a020c04284b697ff12cc296408b896612c40458b78966f03241be8bfc86f70dec59b4bfd810a02ba5fdc03d008208c245bc8b7084a10ac41948b7905e10a445b4a59951e05044f449ef93de052452c4bf9824609c252fc327070d272e52f814d02a2272a52fca5f029227f25fbcbf702fa06043fa4bf79072060c3bd4bf589d20e7c289447788a613742ac81b308ed2fce015803107460d9a5f8c2df13390e2627483a107112a9e123845109ba15640d98aa704d6121430284770c1e195a5f7c2df15c52fb6272850e8c4b19843124beb978e2aca5f4c02b005e08e40f482129567091c1354ab1895e144a4b1c1c912c52a9e0178031154e2acc22f8ab097cf139423f4be5805a00c41df83c107c20ffc21f464d8cc2193226cc4d908e916be33385af009d17c631681850c1a17c2325c64b0cde19f20dfc223037d19ce31885d78ce6175a317c1850c5e176a2e6c6750b992f8e06980fc8b6f0474081412d825a16da5f0c3a900d918063378600908f0a6c14f88468cc719bc331851e97bf171431ac6670c6917a62f485c18ce617025eec6350c5f199c2f643cf8aae0f3c317847497b719d42db4bd987ce16c602785b10c6d2f5e31a86670c5117d633385f497ab03240364bd3824601b25e8c23909d608ca5e7c2c307712f362ba864696d3104c5b44bcb894e2c625e4c0cf00d92f1e30186558cc219525e2c4a707e92f0e5bc84b696db114c5b64bc18aa213642c24bbf818e02ba5dec2df08e90d2620184c3011e0d225ddc1dd04f52ee61cf8384976b0c9c1ae4b81976a0a2c1fd82511701178633985e0976f16c40274bb5896a0fea5d9c3e907b519761578596894319742504bb189ce164a5d7c4cb06622e3a5d6c0fb15152eae2af8592975312d41fe4ba784a2094c196c32d07f919e619583f48b4b169433c4ba583e612da5d1c0ab070d2e862948598973f0cdc1fe458b8ae6162a5cec1f702760a2a5cdc32b1631190e27385968c47190c3114b9989d22d5a323c5550b11169e2d38646972f038c0854b95826e0fda5c9c3f30b012e461588598902705f44094b8f89d212da199c333065e00825c6c5730af217f42c3c5730aa213642c3447988a611e25c5c45709de0bb42b0848297130fa42254b87864e2dc25c2c45708b606fa5c1c3ef00d92e06129832d866e0cb25bfc08902720cb619a802086530cb4194802096fb04dc5bdc40b07ed194e329868896f3116422d802096ef10341fd4b7586560ff25b9c553084a1612310c6610c412dc626a8b5696cf15cc2c34683826e0ff22fecb670d0516a62d485fc8ca719bc3294b6f83ce087a13ac27509412db616f84788c5f1954330862e96d7079c124827e8b0b15cc2c24417882e2da629e857a96cf1a1433b45fb8cc217ea2d8c65f0b612d9616182f084d300bc0e781890355097e12f852504d12d8e2e6812d8cea17aa095c12d000a04aa070c0e10a592d86125828496bf00b408f806c96bb151413142c580860b1419382ee96b707440e7821096b30c3c188835c96af07b425b4b4b83d22d2a5aac04103a601b25a9c0df01ed2d4615a84f505712d3e06f811f01ed2d3619584b6969713c41184b4981be097407b4b47812e02645a2c4d50421025e01580968be719d42f94b43839e01040c481c08c3319cc30c4b4188162cb259fc41307ed2cf627b838a967704c409a80209673196c1fe8b37866a0bc2321c6850c850d261c7832506912cd61988b189667092c1334b3182ea089c0b9446988aa11a2597cb1f0c852cb619883f49657069422a82d908e1181e33d86069653104c2c04b27871e10fa592c1370cb70cc41fe42758cf6196a139c27500ce09ca591c3e30a9a2c8629a8568963f1a143414b1d8a7a160258dc2c505ed2c6620983f4962f106419282df06e9) (ReplayFast.packedGroup 6 0x1e843cc845506562dc427284e90f461e6c32f848517c51a5e63a87a90f3e303c3d3869716ee1e6234bc6970d3212fc59283ff026e2e02592c2d90f3a154c594857118ca19dc58f8b2499d32ea41454b77826e0cac5bb479f8f4a31d43d4879f19f60b643ce855316520f8c3ca8ce18c823146628868898eb139c63a8d1517220ac429486430b361e9c1508c3d0ef931d616c879d0b3e190c3ca82b10eda03ec68384271a010b66674879f1a02345c3d48d0d0f4e0b643d1855119d21e7c67f8ce10d1218e459487a50ace305c24287a117c61e6425f8cfc85b3345c3d48ce90f3e34343d38cff19c21a1c2d28cf7165231d42b887a1097e150424982d90f3133a667487931a1a0a743d34cdf99be19a2670c4df19c133a63d2824b1a2e1ea467d8d0d0f4e2ca42a48d0b090a33a468b87a919f6092c6884d0b9a32169462687990a922ca46398be30f461e846858bc09a331a1c688cbc11a21345e2738cf10abe2e442cf8d158eda344e0c0879e9a2331cc3d14d0f849631e2686c4c719e9342e2438ce898e7115c2b08c788a2f131c63945158a2e128c28a4cfd8d0e16945948cfc8cbf114c32f4d098ae230842b24d0795162bc4682c11b021118ae31586769a070bb42b083d699c333842c24d0196821e6a67fc42b16fa1db2592cb7308522c92146c683026e12d41464cfd8ae233de14e8cf70f2533ee20f8423164b1e6c592876c99f3075c1214cf784961a6434b83ff170204dc2c182a10efa07b415e8284984b159423acc2508e933d62098b1c981f14f42d084c7181d33ce24984e50a1933c62738baa99df323c5b34ced85be2dcc212868b0c4a0dd21e7c2df079d2ed62cd857a965314bc5da87a70f4a14cc3d084cd16512ed629887a4873b0e745da4b2b89aa2caa675c33505b533a63448ce78c72159a672c52904c1338e31d866a99c315543ca4cdf963e161266ec12504fd316e2688c5a98db0394296436780f2031404b8099194202b419384f718d90d7e08e83d302090d6e1b384a706bd0d3e1ad834f096d17c606185f10729336e12881f5051506d623981b499b3030c2f68629030a0e540ac83691941335e05f8023006e034c2d585cd19a902560a4809499ab05240774cd381aa04fc0774cd18642126c2388ccf898a126a666c6130bbd332e2768598999310f45894cc780c20fc2662c06b00ce0fc252fc4f314bd330e29083bc998313d4159859698db135463645b581aa16d265fc12304f132f607185b699770ec45264cb995b610dc56a4cb7860216ba65ac4a7096a08421a6c34d06ae12da659c37f0161147e32a851e9963039c2964caf81a603ba656c1cf037932ae0768005012132a61e981068c7f171c31f4ca780f60262652c56107b5170e03880a701262f6c2e14ca381da321407e45b580e6024409485e10b69328603c80c5015d327e0eb81aa909b213415088a6872f15141df439380ea029a023c393008e0e5a64ec4e9070d326e18489a89933047c13348c780d201ac13c48c1918e121c4604c9380c6324a64bc11b04f1325629483da9927018413c4b8d8a622e32648c06904f119b6187866c991f18e43444195830e0652646c2090351322e147829905361e02644c227018e090a61dc28b18760a1a643c1ed051132162e685d89907031404f4c818b76174263fc5490b1131f6071810498f7091c1364c798a8a14b263bc4ef0ac20bb423e4539832614e42314c75897215c22c5c4e10b1531ce29f857c98e307a410a4c6f83d208ca636c1e9096d31ae27a82af0b3131a60d2826698cf0ccc25b4c118a863042632c5710bfa1622631c4570ac214b2618c4ef186131862a1846898bf04640814c5d84960a2a62dc1a508d531660d9821e98af158423f4bc7978e09aa62ac24b050d19be271866e98a707dc1444b2b8a822caa628c6390ad1313e0858b9701ca0a1a626c5311809312e08e81089893074c0e14bc3827604e41418bc2988f019416d4c458a820b6a621c24b04c531062af8598987f06942688470987b07b41424c3b83e60af261cc4b90a6e15c2041c083016930de0f68b60986b01f404b4c33833a0842206c32b081930c61768382985f2c642538b68985b1574276859298570b0c1774b49880230141c78b490d0130a608180150169309e0ea81bc8893102c22444618a661182612c62b0cd1308e04080ac984316943354c1f83b209e260ec0e31837046c0814c1982060f6a60bc533090e159a60ac233046a07c40e04c1383e60a12267c08101690b6626782d881c3038407b4c11834a0982607c40f0af52efe0408bbe981b02040574c0b81c604f2604c32b08220fd2603c4f5175530162008c01897e15c25f1c4cf0a820b6616c84688c930e3c3244bbd89e62eaa5a4c5a7087d2d1e25685929673102c1fa4b17803a040a342c0e3020519ee1f185648ceb031c059466f83ca1282336c2c305e5199e27985928ccb00f460043cf88a60f3a330c02b168d197e2ab8bbc8c9f010c59c464989b62c5a323c03717c5136622984d8837f01040df4271823609c2320c5730c8d18f608f8b4888c3114423040ed804a03b223ac45308e9065e01381968333009c0cc4195804e0652166c02905990b2e01482ca859f00a4167409180460242049c02301250256011809481fb00dc07e40ff806e03fa052c0350149029e01a80a6836b)) (q (ReplayFast.packedGroup 6 0x12bc5d04df5974e0a2a6f9c07d013119a60a5814f138917fe2ff86689be3353403d82169bdf032c04f4deb894612b41ae48499bd60a7c14d88489bdb0ab46f04deb8f7e0a643c849ef93de05340a889c69bd3010c17580209bcf14a42cc8de5895a0ff26cfc0cd1b3d11d623a856698df08546ba8c6e9bc712b41fa4ba389ee2e8a301c07b013917ee2658512843f06cc135821f0bf6180a672c52119c930ce0f58c329bc307cc5b04ddf826e33a26eec0dd0209341668281090232098a29bc4b90a6e118a196c24f0659376e19b80209bb30cd41fa4b7186562dc26ebc02f00ba00b402d827904bd375664c82609ba700840218dc29ba306740c74dcf899637360f682109b9706cc5e38477890e11da6e4c1e9099612da5ccc4cb06622e626e3c01703d635325f0c3a717c137162a7856685970c141654b6382262d8a6a7c10f1a9d355601d8d5499c31524670462f81ae18ba6c2c4311b09335e0878cd698bf037462f4ced89be33b2668c1e119a1370e2768dc29b2702f46c94d5f817a357a6b0c0bd1ac135761838d5c9a8b07246a24d13821e344a67fc4cb19fd33560898cd48b8702e42e141b5839606d26ddc4230c81305e2a58c169ae304746dd4c6183b6318223dc31508f50e5e07983969ac703146b84d3b8636358a679c55f18d506560e48194991b050469d465f89b6197a5b5c4c519e5191e0eb8c8c8aa3043432344d98aa213620dfc1d1037d1e5e2ba8b6a8c7b00b431e42d985b21e5a6acc0791ab1347e0628d1e999715746654c3f8a8630fa615c30f18550dee188837a96cb0c3c5b24dc38aba1a626e0c16102c628a26d4c24f1b5136fe11c8c7097a707745e94dbd83a609e26ddc3d5020d3636066809e8cb316cc32c4c61863636320d3c1a718c206a20cbc1cb08be061c0cb447b88f60bc26dcc4a7070d36de26585109b6b032c6cf4db3819a0d546534db1894612bc1084daf819202c26d6c089010e12da6d5c54108d5363e0668d8e9b530934010401f803e06a2656c1891959369e06483aa9b4b13a419384c9096d18561fe813900410b2e30a82ca9b4709341278332868f0c941a34da188b2115c29383d7198f0c44178423580ca331a116c235095e08b26cfc07b012d3676272847c9ae70c0c160836d1ae532be0868cae88d713142354d9b8a420efa6ccc0710172024a6cbc34d013100a60148303176d04b609680929b2b0c4c0364d9380ea357a6c8c31106fe0bba6c7c353013134d65db85ef030908660668d34841f083c25482189b1b119c24d46158c2a0f926c5c359013136261a983aa9b0f01cc0494d858226058c6a74d838abe08a2317c10f02b618bc07e4d8180e235fe05c80a69afb13142874d7b82462d526bcc31305dd353e0698d4e9aef038c0834d7580f2031404c4d73879a0b826b8cca1055a347a6b7cc09194d1b4606e879c8d9f1b44367806c9adb13cc2cb466180f619826b5c03b196d32ae5ed8caa9ad30d140494d6783c2126a6b2c1631a21334e0898cd280fb01f403f84b69ac7119c16d4d6186e205940534d5f86de029a6a0c0251a813576160847305c5356e0b78c229363132c4d84c7d823a31f26acc0c5012d0e061be8381096d08a627985988443088411484b697bb06145ee83e4833307240c381989aaf07840ec846a9aab186c5db800105c1354e1d58d5189920d926a7c14d16c706145b180ee9383052c0a189c09a9b084410b80cb0131352e1e5892c812b02fc04a4d49935e10d44db4d4781022de2699c94704ae24224c9c0bb11e9258e6998993060626a24a1c94312c6253a6a2c2570329350e08b8113122135065db85d101dd02b60628079015934fe0a788d49a7b00bc01582169a7702fc69cc0730121327e22a845b193d34de15985989923115c22a81e11922126a69ac3550131134e2698cf4993309cc64c8278928707340e589429a670c2c183898c9a63052c0a18900991f323c2c34d2f817e030c46d4d2d8fde1fca655c5cd195534ae29183be9a3b052c68e40518022014404c4d2984ba06aa693c11f1a4b077413c4d23935210f44d74d21806a23ba68fc07901612d6e5ad81c09a3b053c465495392da072c4a949ad935a268c21a89a6935b10f421b89ac9a37177407e4d1980d201ac13d4d17829a24a268ac0fd0ce60f92689c1411a2503de08c80f69a2702fc039815b012204b609681848fe3115422b81e1093601a413d41ab88aa116c0d547ef88aa115c3f884870fdd344608780fc9a1700ec01b892297d70c8424d49b18482144a34ec55908ee06cc5f5469b8d361a7403649ab936210f44d54d0786a2340618b82da99ff08fc0f0850e965300b45944cfd99fa237c0a4891299fb05340a888ca99f703341d54cf7884a20b263ac13518e932a621588b4835707640d54c7582622de2632c1130396335a62dc239056d309e4ce89ad079624aa5f1c12516ef12c41fe4b2981be01ec5bc4b2589620fd23d1c59b17611e862a18c5a8b6316c41f2479f862a126a3cec11d195103de06e80f68c2b185431b479b83a607023ccc0dd0232041a3bec0cb012d1db612881f505091a662418c2708f91a5e0908b5289fb140c27e84b682f700fc01e817a893b04dc5d3828c85b31a5c3b682d90f4e303c68942d998ea1ea434b876d05b21e742a984290b120a843be868b0caa33f424e84b9097e) (ReplayFast.packedGroup 6 0x1fcc6fc813702fa20da733c4630fba0a8c4574e578a8a00bc01682649bbb15146ee4bc38a8a092c6ee8bc299bb091466e4b4583da2d1266ec1e719b93896243865e984b153416f84db18492f0e5e18df88cf7153433d4dbf899636fa5e1cbc3186d13be568845f15550fee27782ed07f605ac1c544d9890e1362612c4871849323e6478dc49c3b101461c4e0384be1f226d8c25f1031355e14a87d899c7167c5d8458b8d16162a651c4cb1b62144a64ac1371bf12f0e1418bc285cf0b9c1ef4bcd856a360a5cfc4f307052e0e18982f296a3320465748a3947a058454547d78fae2d4460788a2915714d42b34575866215d22c2c5490b091f5e45582a30fad2cf6055833116760b9c59e4b5183061f5a5a3c07101492c7618c8031007a031c5e94b198816112a461c4c90a22143c1d185a2917f0a6c403486b813a180c0fb828a90b30af45b0464b8a6e192c61c46458c8a10fa278c25f08c6134c2788183117e134c12f829110b113c612f886a83d313ac0f4823909e2085245fc25f181e118a45dc29310d70a443c8486781a63502432c3e31c351d5e6158e508b3b0a54701436189920d8229cc4bd0a71103e2ce840e878b121c1e28c168af71324287440f881e2f142bd83f50a422d1a39ac31d075516562c98b510b2913362668e1c8cc7124c236462b80c20eaa2ffc603173e02722bac0ab167913de1c7834688ef30e4315847689af167c678449f81a6328a231c293052a201a1fdc5611cad0b5e2ff826a84ff2c642538b1c84bf343414a8e0308c6102c14a825f179a153c5b3849f118a161c12482d706620ff4092827f0c12180431c826b035e132c27b8423083622ec43384d70a660fec22a8e251b9221aa26bc29504be161c6e28485117d118e14a825f0a9e2d9c26f84d71bb22cb43f288650e6a1ccc1fb8c0902fa07a411c84cb105e37c410a8b3b1aea062411843c599c6118a16bc2950a9e097c5b384df05261f9212fc2d70826097a16bc25f1c4e14f412fc2951c061a2430082490a9e09ac0d78d151ba20f14299825f0eae0fea12fc6890c0209242a78d150a8a09b407c86390f4230fc26882d7090a00c42b683e105261ac42ba87eb04be0f8c6498d570fea2d7c20588c28aeb30fc01884d1034a1514358825f1aae325464c43c58d121804124854f04d606bc68a8dd104da18e42ba8dc51c36121418687a1170610bc3ab8451182e198c06d83c5117e1fac0be81108eaf1fec3ab875502fa102c41e8e2f9bb22cec1fb4b838d1218e470d8dc5090a1804124854f04d606bc136857507f6114460b8663117e0f1414987ea917f0a4c5c143fb8ff6060c45f425f834a30fc2688b2b05a630446e3825f049e36a41db8e2f03de37c41fd4d1585260a3c3de4c6785860b6a5c1cdff0ffd2d2e2748c668223044468a48c38a820f041de82d717050b562a283b9077a0b545a548b981f6284227bcb670b0e231426f88c310d213dc45c457f85b60f0227bc45709ed14fe29f857e9ccb14d46e24e63833a371a730c3e30ad1397e16483e10771397615b81769c8f0c641e04d03807e04045f04b4b81ea01b2231c5330976118a45dc8331a0620fa433c54f10ce22ec05582391c8e2d2a117c1e909d608e41174e5b87b615845b24e5987d20f641ed85210ac22d941df4b27883e2c9a72bc2ed07bd219627088649cab07a41184e53894e12b428744f19aea08c223fc56109e211fa105c203041612da432c4df10c93946272848085d7158463182eb07ad393e0f6824288fb13942b0849308f93936145852b1b49392e072810a9c93132c2874e3b89ca38ea3cbc1250f2d391e0d7826a86cb0b9c163432d806200ac1b242eb849a0cb41758b3a9c8b006c09e4e439a06196a720cc6d021538fe60085fd16e538ee2628e3a9a0715841768d03197a0f7a71ecdad027938ee249850e9c7312bc10a4e37898a11a2109c4cb0425376e6ec8ddb07e938d626f842b0b0938ce265821489ef07a427b4e31914e1f4c14a87f49c5f12d419a83371a7a0082716cd8d1bde144a715c55f0a592ed62638bb498b3139c2cc41e583ca3162714c3db02da385670a83fc9bbb00bc016826699ef04646ee485799ee215a713c4c70b01215e42b82a30f0d38962498c76914f0a8c14988a6909b389c4264c6f83d2132c11c8c6e90eb389443a829b0fe933de150829f0fe923162708b66918323044624ca9995210a467b4ca9995220c2058c17902ea02040584ba589d62e926e4c4eb1b91389e14a829110ad38961518e23853a1ed2146c2b1051937a62af8b9098d313241cf8c6886c30e7c19383609843308470d4229856608a234ccde90d31304e1578c129c43157c69b4e1f8ce2159270ec031005e11c269bc4f51a6d386e2a785689c3313ac15e4e17853a0a8c3df4e15865a384e258852c865b09341964e119b5214b21b5c36b0941120e02080430905383e25a82129c1b13d4620412d80e602fc0a0812c9c171e843ea4e0986622e8a27bc4f7066212da703c2b3199537461268dd09c0b13b42ae847e9ba307ac6e84e0385260a443c74e018032007409e4c69864e0d8a2a1c54318d12d362648b4c9bff15845f34bc39be206745bf8bc29bfb324c1214dc183ba090a507cdc114f205945074dfb853620526fcc1ed18b9202e14f880a9bef07cc1444df5975237d25d0c289050e))) (q (q (ReplayFast.packedGroup 6 0x262c01f8cf705ee02a45bc4225811a242c016816302ca2484478803f1a8d0236046897682ab116c22c802b1cd1051e0e882251709023604689668183089c6ad408d811a142c4ca408d92ce0554478814711ae01c42fa85f30f36256406080390dd226345ed8025022602340a489491b3207242d785ed0b8a09c411b898684e3029c1c78184846f0564231815d1242307449b414788b61154323894903ba1e6c4ac85f50be61734075852b0a46099c12b8d4503f61df403d893701aa051c076810d04e224820cac0d5032905562fa85f30f36256406085cd007a05544a48113046e00ac03c8b7901a2095c0a580ec846f1e6c4ac85f50be6030408985cd17b6235c0a4823703f6024400280ee846f0774644898682ab00f40ee85f517b6115422d802f035606a4323825503f6235c0aa8cab1a72043449b8d47124103064c6845508b602f4060896711e2235c3238237129207ec6a246e985f21ba22fac5f5124217643898551130e118c4b346e988aa115c37447138afa26422fac5f512cd1ba66b389628beb077464b4581818606122bec3c308ae11641e483cd131e2e0c4c5446388c623c406382271ab6056c49b446382d2264220bc039039616aa131c52b0a46098c64f423780f21df20cac11301d9023674c81fb029e0242045c8f1011a05644c3808b02da24844c880d312160f742e28195046e25621eec07108ae11646b08d7f131a0da41b98cc7131506562fa819512ed022e068893701aa035c4858921005a00fc04541958c7a2d3c4a4825503fe065211bc79b12ed014e0298237094a148c2be8417111d0a165948b7680a7118c11b845500a614ac22d85230b020f7444784d310aa098414243dd890a1154442864b0322141c1ee4581846e1f2c11b84a50a460ffc2c082a3111d118e22b8237111211544428463090e2232231c0531305105e15187ca87bb014c259852b094a148c108826110960a9c43743a5805a116c22c808101be008211bc237050b0a142698848850b385c45f8876846f148c029852b04c2115422d823700aa06a42698ea0846f14ac1d284b3046e0a2c14285771ccd0a1629584b3074a08dc145852300a6098414288af09a63a644b2423787ba08dc142c8bb09a6118a11bc0530a56395c259823710c60a1475182bc846f014c2958e570a46098c06f8b790102115c1308b43095612cc11882371d32134c4578807055a05f442243dd80a614ac291826316520a8c15087a91b7e1e421d2c21b074a0adc0298974874b2ddc22b845b0436071402989550436115c37481b30eba3a8c420817d10010b560a58d3f16522422029c27307ba0e9464887130062115422c8c931d523a5413c806900a60b6c20a82d487bb0e942d084a5082d0e964638713074a115422c8b9b05b50e9664884ab094a0e942d1850c874b115422c87130ebe0c6416d83dd0062324425583a517a6230a3afc7131922168c4dd88c11d2a26ac13c47518ea20c3418589a28ea3326c4d7474388aa11646834739935211cc4ae43dd8e26149c22a845708b2015c02a803f00861d7c3a882db197e0f7419387430e7210645f8479b88ae116c3cd47139d4a1c4c460845508ae060c3fe47139d4e324425584a50a461c4c1df83b9023e111475547139d4e324425584a50a46143c3898d249d5734942884ea799223a9c754c12309561294692850f088e1442753c123192212ac2528ea71a4a143a753c1230a561294291827304f2168c0ec8ea69d4b3244255852b094a148c4dd8ea5024609cc13c8d2503b2144422385a31d4f099c1d885809d4b3a9464881dd12d93a8675087689d4b148c13c8713823e0efa374c7130ebe06cc3744ea3825e04cc5bc4ea185461ad274fc231057926ae22a84590a4601a408f89ab077a0efc1a882da9d3b0c840ef4e9b895612942878513130a39f60f08e7c83bf077c41b48c188aa115c4604e9988aa116c7414e9797b6025274ac4ab08aa116403581dd11860b6a749c45508ae078418d849a9d23238c4968d1312811b965f486e49d1f08540d44e8d8a0e2612745c06500c620da744c35305b53a1e4cd843b132d3a1622b845907a60bca68cc3e1077d2eee22a84590a462eec68c8123023e0efc1de841505b502a605483869d07075c0d44e8186320ef273fc00519a9351e0718d469cfb0c7c41b47fd900a1ff424388009cf712a4257850e9cf305140a889da97ab0c745ea4b0b961610dc58a4db9894636e2152c6af054a1bfa73bc2a705521a6a57ec13d002e376a51bca3706e62bf273acb0d16020dbc51e4e7380a6015c1f8438b86620e2a5dcc55f09a90c9e2748043007a0c9c5dc4ced864a33b22c2c4df0b09087610e8274890713b42ae84829ce30c4c3ce83d3003a0bba559c5551565371e268819f1b8d135601f804307bd0e7626a839c9bcf2de463c428d826e379c1464d958132027c265807c96df010c6ca44e389c606cc2ab86570b522dba196c4b509520cb2721c16d19790fee19883fb1c8539be5b283d89713102c5c44e6d82ba28b21c5c4f30715385618882f296db166c61745578aae2db2708c54509620cdc7084e139c260ff2452c5450abe385241bc45708aa126a3f9c837114a0a4c3f9485583b606a241bc83710aa0a7c3f94e6b83a632625b6c4db16d921ce19a82c6906f20dc439829b0fe539a603d8020906f) (ReplayFast.packedGroup 6 0x1144d781cb0f36257a022c0011092041400080a5039602dc424808b164a1d0c0d5895d087a01120d5c79b109101262598455094a116c7478944808b0e640248045038e115422d890512a623444a1891d029206ac0d4825503f632ac68985eb125e06140b088ef0182255a1ccc049008a071c22a845b0f3624144688943035606a412a81fb12a6052465585eb030a0e563cd895702b212cc295845708b606fc60e828b125e0ad40ae822711dd029605b8001009201140e3884901162c943a184b308aa129422d8d23122e02940d581a904aa07ec0a5839511c6085465585eb030a262464b892d1d22058447e80c1818e03021cac84900020416052845508b6191c3cd8952816f00044248d29014b1e6c4a1404f828218ba000c08b164a0edc00089111a86212402782e301162c943a189a301861d44420893d016e029446e40b78002022c59287430ea2350c48889a30186212402782e3004a16ac2e689af133235ac2f687530292335c66a8185124e03440ac8c1a809f1d4c0458b250e8600044d180c30ea2115422b845916ca0c3c1b482db076e105419c83591a8624441ca88dd07ce052431486a70b5d00063a9884901162c943a1875110960b8c374811700020ce41db804f016e0f9c2d88105121a0f1c48a410585c6045c1f38bd90b5617342d88117020a052446c83c711c1041625584a50fde03c42888255177502de592808b0e861d44424884b08b211540008339076e013c05b82db00d201941718117014a35d404c801500de0e6401288410b5e16c449c88eb0b8a0f0c1e58d5f123205640824399921a2404473836f1002172430f8398816f0b8c08b808b0e861a3448780250b61013e04587430eba35d4697400181162c943a180b7164a022c3a187510dd2212c000804f0c6e0edc48646378e860edc487836d1229013e592808b0e861d44424884b05c6045c012804f0c3e16c41cd868c8c6b39fc049448f8282361a1f3c025004e008c34788ca85c71e6c3be4001822e022c3a1803108aa18dc39c868d072a18a430f85cf0c6a0f9c2478001076e24340128cd3009e24e401a8d0b1a8e23ca000c60f1ad6000417184870e8a1054391468d81161d0c3468996908304fc433473981161d0c05bc0b70eba34bc03c8d8a8c6f045c1f286310c3218dc061875d132e25a417281470e7118de1f28637108235544cb484b81162c943a1845508ae11645b2830f0cda0da416d83c3076e0ce41ac84150ea634bc08b83e5108218b446d890f00460524353804e8dd3045c0458b250e86115422b84591352348c06186e916ca0c3c336836905b60f0c19c88408dd3045c0458b250e86348c43188e3109626a40618751133e00ec01185af0bda06140ac85ab0b9a21241db85b1122e0f0c3748cd5023603440824863933e00ec0458b250e8626a40618d23022e1d441db8917004a16c42d586e90b9a023466989409093022c592886310921d7c3a1875108aa11641db897d12f62354484843d01860d6401282db061e25e401d85b10b560f2c2e6891f19a60234499486781aa3502431c4b308aa129422b845b038e260c0e681cb128e25545ad81a8909321244c1484b811605241db891690932c94045884902920edc484484981162c943a1897d0ea602fc011875f0ea221244bc803b0b620f1c4c0484988aa116418782db082a34b23a9c08b164a1d0c4d6468f919e34a446a468d878e269a247c03308aa123c243848b0d1a013a247c03308aa115c3a9868f091e013a420c309072a2f5c1f2480182ba364a3fec0bf11a51df601d803912b51d7e08b897c8ebb030c4c9472d88ae116c2d5894312ea06fc4b245f191ce2434487836f0be11c4e012802712051ba64d78d4b133d18fe4968301124517d63e1825f0fa1175e06b81108afb07845af446386fe2d921eec4ab094a1432112c7ab04be1eb20e0c10d093d06c6086886682ab115422c85231d020b6a07fc45508b20c5c74440a9984e02a41e383c9124502a64cc83cd124d029622a845900f60d646238d8a811b00fc0718154811712c41fa808b011a242c22b84590762263c05282f906120bfc4c6898b07420bc2052c08b014a15f44c640a5811a242c5f189370762263c1d288f101be118c045842f071a26440548225014a248401f8b2911ae0f945ef83dc814b023448583a511e226441b8822509560e342588387131e037c05480bb011610bc29380f907b61cb41f2803508ae116c31886370b82175c5db80ff01fa071c00281c1014a06c44ac457d888a2652231c08d08c6242a216c12104e30c741f842378fae227c16f8896811712c41fa8991011a242c04583b1086a263a045c991011608dc4c78271011a242c293852b0a46384c6d988d7074a10b447843a5807a0e92138c3c3078e09c44c5442d9322115c22c842d1b4222d417b8373131510b64c8836902ca0f7431f842c84e3115c22c8e14846f02341d8890a8117149c29585231c2609c44c68991011a242c01680df0762263c08b80a9046e18c42e085d7011600fc6a38b7911e201bc6b0408b93220894046890b01be149c49083db01163442138c98d13220234485843304e1022e39d883102aa0e9404588d688c7045c138c3b1131d08de4c68991011a242c18483e50afa02a406e892081532644046890b005a12ac258845708b20f0c2be83c71242)) (q (ReplayFast.packedGroup 6 0x29404a81c7039a0122019c08b00020ecc1d6809319fa02342ec84a502aa12c41b180330672115c18d80b701a632bc0b085d11a2216ec1e18d990cda236205bc08b00020c644ce8e85125502960228431011600041d983ad012633f404684a502aa12c41b180330226009401d85ab060226e428289b6812b022c00083ad0766055425284b106c601142188003136e14144b84093811603fc0228001075a024c04580ff008a10ec0824093837e2692046c08b000200cc2e68cd3008a0eb41d981550672029465780b701fe024c0468925087624a2049c045011600041d6893b087624fa022c08b00020ecc1d6804501fe33f400187fd0066055419c8093014a02da049c0330226022c000804501fe000c3fe8093012a1214012845508ae03443cd895305c616ac18089a1088e1fcc24684891179024e022808b00020eb41d9809302a903460018964816f000c4694095808a025405b8505130902de4c18095811600041d983ad008a03fc67e80030ffa00cc089815506720c6429381231cfa238c04a825705ba250405285eb030a05644dd8447183a0f7c1f840a597b6173431a40458956129400180450a210256019808b00020eb418c89b5133e3a140d5404581163a4c03c80330226009404580010632115422b849b00aa071c0ea804516ca1df404a85af12f20bf44bd409580f2022c00083ad0766055419c862912f60e6c17e897880f3000c0618968808b022c00083ad0766055419c8369008a18a4023897a808b12c425583830b9e12940458001075a0ecc0aa84b106c600cc0898319006212ac22b866d1d0a0f0c1c3807916f203440778d170bb635944c040338006022c00083b3120d000e0458001075a0ecc0aa8319006212c425280a506c6033c2848003122e00cc0e589091af62412019c003011600041d98909014a022c00083b30006232c05f8023063212941d6815509620d8c2848917019e011419c8031163a2f4c473803f0066010c6cc88ff121a16e40878cb68007022c00080a5000602fc05d88c9163a2352001c08b00020c6425283ad0766055425880a506c6142406780450062000c2dc85cf195e02544c1892d007e2f4a04ac0450116000400185b90b9e025408980f104aa327c1d683b302aa009425284b1014a0d8c28589a112a207346b540958116000425283ad0766055425880a506c6024e22b8092800712940458001075a0ecc0aa84b1014a0d8c22b81c9028e000c46c8093873e2d92001c1c9028e025408980b70116000418c84a5075a0ecc0aa84b1014a0d8c2848045067200c412b8d99012601bc00180051a820c6c6c28385007e3a145bc80e312710e1622b863f08c623a218dc08b11f6115c231899c839302dc0458001094a0eb41d98155096202941b18509008a0ce401888e304ae36644a088fd007a351c0d5c9b71b0a24b20a3c03b022612940458001075a0ecc0aa84b1014a0d8c067804506720c640188301012a06c46a080050126233401f8bd311a90256252808b00020eb41d98155096202941b180cf063200c40e681cb012a23546bd88d0812b022c00084a5075a0ecc0aa84b1014a0d8c28480450672366404a81fb1d32250c0a388ec816f022c00084a5075a0ecc0aa84b1014a0d8c28480450672244c46f89b5070a044c05f899b00760c0405b8d990126025447b800503f6051c6a08e99128502de0458001075a12941d98155096202941b18509136a0e144cd830111be02fc4898113004a02dc02285b917b6173c2f58417195e0614494839512fd02de052808b00020eb41d98155067202dc0d588df017e0e144cd831b039224fa1c2c08b00020eb405288df094a0ecc0aa84b106c6011419c831908ae2d942318e8506d223dc4d9892902d2170a18dc08b00020eb405281ab11be02fc25283b302aa12c41b18509136a02dc0898025008a0ce4180831b11ee36645ed841712c21e6c4bf431b811600041d684a50766055425880a506c614240d589b511be02dc018803d028e351c4b08c651251095e05f81c999a6320424741ab886212940458001075a0ecc0aa84b1014a0d8c28589b8816f022c00083ad0766244c2188914814b032c22d84550c8e022c07f804500020c641d98031095612c4295852304ce029405b8b1d17a61d7401f804100860e140d581c90636248c474891b06de095c379431b811600041d683b302aa0ce40698caf16c617442ea81610bee183447b88ed11de3514150840883931d740458001075a269447a892502c2353a0d5c4b10956010c1c28041006600fc3ae8113011600041d985230a56099c1d684571d0e06ac4a588f5124a095c0b0849f0df60b7c37941ab811600041d6843b05fa25344948961039206c205bc08b00020eb405b81ab087606fe21b89b28357022c00080b701fe0eb44d281058862269a05bc08b01fe02dc061897a816f022c00080a5008a044c22d84550c8e0ecc69980f10b9a173c07f845712ea06fc4bd8e8d1306022c00083b30e260eb40aa83390616105c3968cd91a41029604580010766032c18c8031014a00fc5e98908814b022c00083b311fe2424087808b00020ecc07f890f075a244c21d80cb008a055419c831900622c745e988e70086058448682fd0be101160458001075a0ecc0a58153122500060458b2508aa1164000831b08220b6a000c8490002) (q (ReplayFast.packedGroup 6 0x3e00581550dfe0a8436984cb03da34f2005c1550056002c14e876680170a740aa800b005e00c4373800f0eaa1314077846d0eb6121434e808c801f017402d827b02aa1abc007859f03061d2a007c15500161b9c007805d037a1c3c5538c2d0eb5017e4f481ff155501660a4813f13a500b62a28b32805700b4015805b00b2017402f829f1bae1a6a016c2990057025407884c71bae00ac0168d3d03da024c376402d812a02dc0788dd7005a00c436986e10a922314344863916420f8412b402b9bae0a3c01586fc81e31b8c2658d3d1bae07b437f828f0e3102de005809502aa1b9a04ac0f101fe02dc04a80ff81e20bb407f82950da903fe14b82a90d3d03c66eb8295099634f40f6829d0dd903be262802f0062198a049c29b0d3d023e01b81b08057097c375400b81de024c07881c90a8205543aa81930a8a002c357808f00b600ac017805d04ee2772078c0930a8a03bc04ac05900b6017402f8e768127025404940ef82aa024c5f486e3012a151405bc29d0da5002e0058c090e4d002e049800b016e1c942a080958816025205bc41517e5002e0498c090a6602dc1f4800b0cee2fa460786d70e5212f42b882a707fe03bc377400b8e42002c58f8b7316821c7a05bc02d0062102c1dd409381fe024c0a3800b0e06097c38a82ed0dde055439482a717d21b5a049c155016e051c0d58487090a041404980f100160bb4385825f0fad03c62a2805b005a00c402f8c7701e1024e0d58485016e051c243810505c6016c02c802b005e00c402e805f01262fa40df86d30df231dc34d83f10dea023c1f189f308be277a0dfc14705c602dc0d5800b0a92121c24281bf18ee0a9c36f41bf989a19f431c8533054e398436d4093816e016c015802f00ba1bfc5f486e30d5e09dc0494105816e051c17180ff00b2017c1d5810517d206fa082c14705c6002c2a2809507fe08146268677163e041438282ed04be1c5a102c02d00621ccc20f8d19040906fe005805b005e017415281bf0dc61ccc0c9838f04ee2ab20dfc00b189a19dc58f8105054e06fa152c6f10dfe073608285fd189906ae171800b028e152405b8be9039a0a9408286d902aa1ccc20081ab0c9615140c986f085db092c6ee42a580b600b4018805f02aa2cb41ff82ed054a15141df83f1061f0fec32d42a582aa0b8c05b81470a660c3c15286e2861f002c2a48c4d19ce19f2176c0b7028e002c2a482e3039a14cc187858705d90c3e005854503561d6c647870e85db1d6c36f86f90326192a0e6c2ed02aa073437142e3816e051c299800b0a9200b401881550e960c3c59683ff180219f431c82e30aca0f841df85450dee399438342e3816e051c18786a500b600b4015802f0062017402f82e307e22fa41df86dd0a8a023c37b827703262772187c1550e961cbc18d86870b4a0c3a18dc00b09be15245b3430f9c3a1a92176c533005a00c434486870c7216942b28c3907c20ffc1dd42e3890a121c63b874884af14f41df4205964e2cbc2c241cd8d161a2432686390a6600b401885390aca0f841df81c98a8a14f437f41bf97d21b620a3c0ff0e4e002c3f98147071e1cc41c680b702aa1d842008c390cee2c7c70486c90846190438641478016160c0aa85a301fe2fa43708727005600bc0df814713c506fe00580ff016e1fcc0aa8be90dc21d84393840118721a042d3845d00b600b4015803100ba017c0c986fd0a8a06fc22f83bf17ca1ab41f88423083e023c3648731140615d4176849a837f00ac01889f7028f023c35640b7828e02dc3a34147816e051a0d5c549005a00c42988c4d0cfa18e468c8564828f060c3554105883e161207fc02b00620d8402c802b0062017c208832b1aa60d6a04ac02d00620f02006c44707e1002e00584eb00a6003404a872a801b002c05b800d0eb102de01780310a821314238409588220cb45a6400d801605543b386e5005a00c4006840b0782151438081930d6600ac0178405011e2782006c00b0dca1d943a78c4d0cfe188402d805900ba017c04a86cf001a1cdc1a486b2812b1d3c0bf86b2801b196c09b86b305261c72005c00b012a02dc07f82290d9200b4018810507760ffc05b800b012a03fc11486c3077e14bc2a285410a7a1ae436386cb097215c433e8639001a2c8c360400d8452016c0068c18820b025405b80ff0452002c02d805f07e233cc35d82950f461b2a07fc05b005a00c402f852101fd02de5a080958016041405b80950d76103c14a86ca816f00b40188cc11a6e148405b8443077d04160aa8147001600b401881ab077604141df83ff08221afc361852f0d221af4600867f0c420d245f486b68357016c02f83f11c42383415782950d75055601680310a7a104c1e041478016016c02f86cb1c420fc4082c02d0062366c69b40ff8abe03c61f883be8017375c04a800b01e21bb414a84130dfd03c604a817d051e1a7a005c159012a0034005813d07ed03be01680310a8a0f02068c2951a29025604a8c6b016f00b401880a58a420f0204ac05b005a00c402f865d18d614842af83bf08860fc2046c709011a1c3a049c193011e2772046c53b0999022e1878c6680f30ed42964049840a30d2022c53d0fb6151414e87ac806700041648d2a80070b0417040018116000c00087fd01fe01e2000c08b00020eb4001896b0126011400184310066) (ReplayFast.packedGroup 6 0x2bea1cecd75073a35621a2c34513ea0cf44fc434586860d1457c41c5995a0714126825680fb0d5c03e46e58192308a36dc6db02b6057c54546af9cf227fc0a08aa287cf1abc1f346e382ca058c50c427b84f628dc73a44cd899a1992367c6cf02462d72367cb5d183e08121e3c3c70d9e2922370c3ad07ed1b7e0b784ce8d6f053c0a589cc829b272c0a681630d6d05360b28163029a281236ec11314ad1b6e536816315491afe35f8141027e271236cc1dd17f11b5e18d82048dab05244f446d384a200822cec59d0f020a843ed4473831a06f204bc47315b901f603e80968d9f05244ed4473955e11cc5694227844e19d2364c6c91442058453646cb89de2b72364c15d02b62862348c69114991b16526813f151d038668780e08d87054c36245f78bee1b0c50b409b80f6026a14fc29305460a7c42846c183c232fa02cc6c100b205044e142978f7a1eb414b877e8d8f04143c782990f7917263b6812f0b911b160a789e68d87058c51d46c180b2290235fc9d50292290a35ec2930546209235dc18302fa208235cc29d0fb51ade4e78149147d1ace0be81830d89085e25284b3042d15fe6ec8c090afd1abe008813c8d5b128c71c46ab9aae200a353c14f0296054c4e4456f856205e22b6c31305e90b6e18c82da81c3048407045198ada14642b746a5894e2ce234fc4f504611a762538e0e858f0b1c010469b8226294234cc11d1aed1a46089884085e70bcc5cf468f8002083c469896d08122512339c67302b6057c541468d82ca282a339caa102c629a2336c15b02c62a7a331ca7902be2992320c6410c6a0594539465d867a22ca329c04103a201b230fc61f0c8318d4506453d945e058453f445f8a7a117a31fc11714a518de1748dc28c6b05840b18a228c5f0acc0bc4629807a0314036461b8c362aaa30fc16114e1186e0cc8aae8c2b0c841f844ed88762b52199c4ed1b5a0cca309c1d9040918362b08b42878330ac1e045fd823635da2fbc16502c22a222f8c16113a117b61f883c30aa315446428cae8baf0c4c1e9811d07e117560b68c5e8b93314c010458f829e270220fcc8b0f5a0a443bf43c7828204fc4e6436f82ba056c0af8a14800f0dcc003436d86da20440c1876e86db06040be87b486532d4404842d1944a0dbc569427b9cea0dc41b68a32801f092c007826b9a1a1f6a007c24b04d61f4c3e0800f0fba1554350827b0cee2c7c462864116ce161c16c84df0fae1f3c19483a118622e8c3e884290ee109ee125826b0fa6103412587cd0fb2092c25f86a1049a093c29885d50ae109ae125824d0f82003c3ee826b0d0e16943448639049e175c1508c390f021f543d084850fb214c46e2426b8aaa23143208dbb05b2106c3b883c70fa1003e2e485f105660b64125824f049a107c3e9826b0bae163c3e086a10a5609143ec8531001e0a8433e8781180a30e426587cd0faa09ec61f84b705a217b22f8c24b083e176c3e9426b8a522ec2007c54f0c0218e41358dc5035e06cc00745ed83de0c6a2edc1810ee1175e35085d587fe0d8220fc24b0d420934127841e8b9314a462c441f88160d821e3ce210fba1a8420f87cf078e196a1e7c4db079d16fe439802084b7096c5a7446787d60efa005c03d001508ce18485d6810f02040438232803f119c00f8d3a8b73033418b8d888b63045c5ee45838c2616fa2baca450292275a0eac04103aa01b222fccc9161910260ff845f081114f621b8435160d14ee2aa826a8a7332a4211841f083620aa268ca6b02c2287a266c22b166e12da25ec54911551026204880902fa1e22204c409097a216c14a8b95109d12f620587890306214a204cbcb16d210242d088528813060c3c44287866a1022129c5a10a2d04be129812f050d05560ed81e102a912e62498e36893f391c1de449d819a081c24ac07d1b2d0b2e21c81170595123e06b83c90229075e0eb8256891b0c441bf8da688e301ec09e446d8562190a231c65f0ca62dca02dc06100b511762cd8b68886713440f68df9034a2cac6f8400b80162f5220bc00b1d45105600588a4881f002c6f34409801638421fdc00b16dd0f9e0058afc87bf002c71743c780162cf21ccc00b16950e560058d02870f002c34c42eb80160baa1c2c00b1be90d8e0058b3a86c3002c6ed435b801638a21a4c00b09390cce0058dd2865b002c5f043298016368a18dc00b1b510bb6005861485c7002c5e942e1801631d2154c00b174d0a9e0058b80854b002c199428d80162dfa13dc00b065109de0058b548043002c010406d801601b2136c4e71c31099e005831d179100c6184803084cb14cc61241e98a9e09b20b4c4cb03d10436086816881df0324077400385f6000a0cac13f032902e605c8b4684c3151462142578a8a0982102c54504cd07262ac8dca837f151468241b19ac210dc2f480fe82d3034c076400782d2043406983cd000e346a018c43300610416151810483572a041b78a82832708e46ac41558a8a09920a3c49717d904560ad80fc820b0a74150877e800f171c30d80a7000e0b8207fc165030903c66c78219077503be1bf80ae816f0dec27e4095849631ca049c0bf091d02360648cb280bb05b460e405b881a329a018c115079205a41f286730aa100be24a850c8017375c005402b85620a32007c7d7090a3812005c00b001e1bb40aa82950dfd))))) (q (q (q (ReplayFast.packedGroup 6 0x193e269864f12c9194669484088c9f14ac22a845b10aa08143f845ff8bfe2d7231dc9a9136e06c447e46378d7a1dec14a87708813085c00084551376239420489508c0b1fec14a87d48bff000416484a508b607640d345c99a52259229cc539137116a60ed82568adb12c422d845902760bb2104c20919f1015e13c8ac080ab015c02a88368933139c24c43c78f320f1a1a5c4c9069612da2b5c4af09521c0a2b4c123198a09e22adc017002200540f783988a03132c2738df3019a26c215bc14b056d13ee1aa8cfa89331454667851288e3037c23841338b9204cc01044958a9233bc2b441938292296a070c3b501c101461398051185e064a241c143029e276a0c9c193007e06ec14d4029818600a20c9c1930552014423dc3e908cf102c226419388f6119c154805119e21adc14d8137032511ee23d8b95053511ee154805108ce0ec41a783d90a4e158414d832710ea07b405b845e88f30ec4577446780a22b02212cdb30d6d0c46188831707ae148423342f18292297215bc143149109fe030807e848f12a4558423d89d236e428940f186e60e4a028c27304fe091c11e82a901e209fc1238051019619e4653427f881608f420985a2848f0fdc123858f047a01440c9803f0a0213ec3778269819609fa0c9cb3102ea064c0b9424780a203dc5988175047a05cc1348193832635646ba8247056d064e0c98d1e84ff01246f940f184fe0bc2028c05104fe014411e82a907ea0fdc07882f185e21a9a078c337084a03c42d142f181ee1a5c1ec84610b462f3c22583a105e103c61f480f1089510965a9869700c2168c65383a308950166066849480a3104c11e805107e62ce42d1405188260aa4028823d084a03dc02c442587fa168c221844507b20f6c241870e84d3050c0a789d480a31264028823d0552156c0dd847907fa196c19a8cb5084a05a423d82688ab70ff419b82190e1d1266206823d1736168a241c561062a193a23ccb750bfd0b9e173802088c314841ed40bd817a0dc41c943d187a214b2178cbb30ac23964178806916a5109668f8e5c864f04144234233887a08ca11ec2a9047a166c14dc29b064d0d3e07b83b107b501260658049069d105e2758c6e864f0a4c15188708553060c0e141e58ada0792137c48309e60cc425b81eb07fa18dc1b14247864e13a40f68b87082e3932117c0ab17a107965e782f68387055c5be86f4837704dc1548dde82af1bd4607815716821bd20abc6f502ae167c6718cc1185a14842a382a30526228444c8861115a21f43eb84db05be06cc23c855b0ca2195c32a851d048e18ec2d486050ce221c40f2826f10a2070c454840d0376224a0e1cc3f0f4230ac24284990ad6070c1e48ab68377121c25d856b08c2102c72f41578dea055c2068b7b08162ce411684b1096a129c09a84eb04722fec1ef81bb02de08c40c48d4c82af0a8c15b8293115e228444c842515be324c03f840b13e2055c57a41bb845e06ec34e46fd96b20bd237ac6f500561c8437a87d316da1bf234ec23917a208bc6e48d7516861a72393c5411c6d156e2ad81b3178e155a37acd0d0de91c661258dde8deb1bd409b87188deb1c8437a4349855a05ee09b817b06911c961b1865a8e47104c5da47218e422cfc38c88a68e4304dc38e471f83e6393a38ecd0d114d0d7638b835c8e3321d46fc88568aeb13ac11c85fa828315d40a0813f138d0b8629382e080ff302403f42e18a560b847094717894e12b428647158a8a3902389c52b1d320812140c18b1d0503a666d828103ee03a4010470f894e12b428842c598560b146a8470d873e13a46be8d008e1703bc00c8d908e0f39b454f47018e0219b63368a668e0b12a425785108e03056c53e45f18be226fa37fca2d02c229f22f4c5e907251bd637a87f280fb033403e8d8c8def1e341f187848beb053c0a989fe8acf054c0a58a608aa717d43f4447d8aa615543e14473819a329a21dc1d308e5103e3ed86f710050a9e2548230853f152466f856684a311f4421419d88761c1a016c27f005904e637f8704805b1c0442b829f054e04e409d87011bb2008443a8251081e06746e88ce5005a047c6de459d8d761f4a14fc7011c6108b614f859c83f32d0c0c5822d03f11c1e3838435086e2c0a21dc431087518ae034862a8e031c042d187048e1307ac0104707961210f45874705962210d458a470381be38f2380c5a30dff10c437f443b887210ec58246ff88722c4a37ec29505261fd2379c4f90de51bee2658b8e8df3129c256851288fb36c4412426984d211f45a146f79c06201a37ac7f70f8a097c3e946f389fe12da0dbc22d09d606ec0db8c148de30c8418e85148ddf12c417083fc847b139c6f4423b847608f403646ed849a093c0fc8398847f08fc120806c86970d2c28946eb802e3912110cbfd04411b9e51e815d15491b5604283fc8d1b298c0a48a0089a32c2c21d843116190dbe3738a8502c228e208ac6d5149902661b784d102c61a3203fcca7013201fc1fe40d781ae0452374c7730fce108c3f146e38dc6228a31fcb1502c62a1a07fc0bb01fd06c606181b0838b31240e2448f822618fa027c0bf009d105608b848e822b043c08a401f83b6007a1b2cbb908290cbe1978364870f15841c3435b8a8a0d6a175c54505d51b9e0b181651425160621d8580868b0d1458489fd067e) (ReplayFast.packedGroup 6 0x29d2148c159038e2b040f08add00c601ac0338277155e00e40ec8aab004e27a405f85e915ae2b3c1728bb70b5634d42f38bdb08622b641488a8f02da0ec453a808f14990a464f48073191a0ec452680d50522049a172c04b021e045c0898a7515ae293402e817101ba0ecc56d8a8f14b21e643ce8a2515a20f0c56980970a7e0dcc2c182e48bd3045c18684351a6917361e48ada8a7f27a403980bf1ad20ec456c44238f6a108c3df43c1817617a407f437f807e041c00d83de84f302fc05d89e91906289212dc40b02a303ac1fb410d9aea2892075cad90ca22b0434781230cf2051433a81510ede15140758a4d0c7a096c1d982790cea05440a286790ede2b040758a4d0a7e1dec31e866d15b216040c28ad5054202fc31b876b13d22d1423940eb9582051433c8151159e017453a86750cda1dbc56c810d0b9a17ac2c08ad501d62b6a0a8c145158219e434786f502462b6456d8151149a0ed431e825b07660fa42fe8a75021e2b3c0b78a250cae09e62f585f304f239ac0f086cb0c35054637a844f15b60544075c11301d62b0433c814515b219d42a2869d0bfa29d40e0810d079a173456985eb0cae28941bf83c08d3b0f0c0e086bd14e91a3e56c8ad708721a3c56c8ad70872051433a869c8d7b0174567469d889a1dda347c44d0de919e612a815184e62b020a2cad9028a2a3c0a889e907ea19e425384ad08e6144a33acc0302b22b6c0af8671951e038c60d8ac08cdb043c0898a7518be2932332c36714490d4e0668353096502b60568b3708ee320a000c4cb000119866b78a8e8caf10c407f465188622b6a0d5c1ab1429193e21e8aea8c9710dc21a8ae48b6f280421a89fa8a9f13ac196823b0a25082615e826d0461032e0658208874b17ac2e68cae84d303ec2a741ad874a16da024c269009206b22c5c3a502150dde1bb86250b1515b63ef856d02fa209a2b6c56d085e070c3ef456d9162060c3ef456b810615b405a42d98f2a0b642b587a904be1e922b5c64b185e15aa325c59b0ad511f623e87ed0a9a20120f7c1ef0e11191e3238a0902ba291a323c16502be281a31dc2031852077a2ffc5311a11156e2ad86da89331bc424c45f78a8a37521a7c4cb069d17261eb8cc7162e0f6a2a7c54f18f515b604283108a03139c2808e2c884b109415b456b8f4e0a5416c455b98461b8a2aace01050914e638f840883d3032460640f981f207a2000c0010ab501660008058869700041a5450180021402296c0010ad50f4600083d0809300040244269800209a2070c00101c109be000826e8a57000434e452780021c5203ec00100f9149600086f28a4700045d7450780021bea27ec0010dd9134e0008e3c899b00046f944c180021332199c00106651276000849c816f000405b420b8002082a25bc0011c5501e60008078896700046ca439980020e62258c001174912ae0008dac894b00045a644778002372222dc001173111660008b7088af00046d244558002343a1c0c0010701107e0008cb08813000427e43dd800231e21d2c00118d90d9e0008366869b00041a64383800219921a7c00116ad0c4600084b685c3000429642d588660882162c5490aaa1f1a14bc4a9095e143200ac10b0212005403080ae850b0cd41fe4281898212fc3c141338eda04ca131c4cb186e09b45e142218546202a10bc2950f5908562928529069e0efa063c6750002031c110420d8ede0a743bd42038e02057c33641df8e0e057c0b28a1c83b710ac21487e08327064c4f841bf854637ea0d6c20d1bdd02a658d86fc80ff31a4162406f8e1a145202ace4b037d014e18e83108067080c140402181a605845b1400189620fd4000840b00aa010c01f852708aa115c26a8e7301521d0439d873d0e7e121c6a44001882601fc019850b035a102c4d6885700fe102c01981ad135a000469385a30ebe014c258845b08b208e40ed8c9f07fa03cc1d2802100de0b54696863a83b7149c25585990002102c259852b042e2ca437a828b056901fe029800107ba01fc328898480a706b4019840b095612c4283850903be0c541c189ad0a4e0f5c255859300a61bd429c41ad87620002019c413006606b400085c908aa1a3a0d6c0330002102c25884b3094a085474d850507620ff44d6856d109900ce142800180020a5c0d68d1d0066134c74c871303b634cc22a84570f6e1ee43dd877f090e195a0edc4d30e26107a019c2971a3a00040d683ff0a56115422b803304c62d7469982170f6e1ee43dd877f0f7a121c2ff864a8067102c0008297006634740d685270962148c0ee85a318b20b841fe856d192e030431b81db0bed00ce0d683dd00660b8c1318408883f1b6401942978002115422d86470a56081414b8db51a6212cc295828b083d0a5e000845508b6191c295820507fe134c1398d3308ee000422a845b0c8e102c295820504e634cc028836c835b3a740194001896611542528001052e08540d6868e852f000425584a500fe14420edc1811a5901fe066807e800312cc25281db042a193c295845b08aa21541028d1d00020b2425884570a4600cc1fe8cd10ada34cc14b41db88aa115c33081db09360c8401946619d16149c259852b0a461984709447788aa115c3de87bb0f6e1ee43d5847704721e4a32bc94f0bff07fc47142e3819e0c7417141ad8a56115422d85ff0359)) (q (ReplayFast.packedGroup 6 0xe001800915ae05441d88a4d009a27a405f8031000e19b433a83a5030a2b6c01083c3079a106456985c30015008606980fd0382176414c8e968007002456b8027151e05441d88a4d063a01344f480bf0046001c33686750006289401e8081019203bc56d8ad3004229d406983cd1a22177401d80a900d9008600380270ce1000e0a8804d13d2009c547800915ae001c33a802114ea31f4071835f15b60f0c56983731b02171430780030071008602689e900e2002456b8151076229341ff838d017e00c433a897312de0eb40108caf0aa20ca456885cb09860cec2e080a7017210643378644809b009c54780eb0062009c5478675000e096c6d98ad5006f09e43bb4031804e2a3c0048ad7000e19d412d8145076204546d9836715b62b545128371086e08f44164029824a001c06180bf01762b544f48a25166e00a41fc4027800e19d412d8027028a1ddc013865115b1009e0048ad70762009a014c3550159009e09286c5149a035466985cb0bc2001c013807300ea19944f440278cea04a2004c00715b600241e183c914ea33dc526814b000e2b6c21a867504b61dda005c70b1449002656d843507c2001c336867504b620c40048ad307b20bfc00585b107ca030c05f80bb0c622b544f48a250c320b0c6508ad106d2000a004cadb086a096c33a800705ba1ddc12d867515b610d4003883107c219b44b9896f028a002c53a80270fe60edc1ed8ad10a8e157c2b08305107620d41f281110c66002406c80db0b660b3c26c85330a3d009e0a28007149a1b1408a83671b6628940188ad48017001c62f80a0800f096c0ac8007144a025c53a800b15ae00a44f480bf006e2b540138a8f01d62b6c21a83c9009a12341a88ad1060a0b942d8404d80162b5c04b8a7515b60f2421a802913d202fc0ac825b15a60bfc39085b0804f001c512803715aa00a44f4809f17b6002c56b809714ea096c0498339091a2b4c1e58027009d00de0058ad7061210f401489e9017e025c53a815904b62b6c1e4809b0b6100a60868007144a35d406285df0c5a002c56b809714ea043c0ac8029151e08cc56a82c306aa2b4456c830508720f92014c0c50bbe18b42ee800b15ae025c53a810f006e03ac56d8029086a01341f240c581ba2b3a04fc09714ea001c51285d9013e031408680d70cc1043604b8a750016173456b40dd80162b5c04b8a75000e28940b78a8f082a2b6a04fc9e9017e17ac0058ad7012e29d4087815905ca0614013c43515b5002e04f8cb9000e2894013800a813f001c5128027013e2b54005c00b0153048c560409f800e289404f816f159d027e04b8a75013e293406980c302b21b145b1409f95b6027c54783b101d5027e090809714ea043c0ac809f13d204b419f83b315a1027e04b8a75000e289401380c50c520fec18c8ad315a20f346b98ccd01ad025e0038a2502e22b3a003c097151e02a456d8097151e037407583b1149a027c05d815904b62b0409185ed05f20c4c0038ad281bb2b6c56b843504b61bd2054ca7502da2b3a04fc145013e2b5c1d880a18296293204fc097151e05141728db315aa096c04dc43d0e41025e050812502e6050c04b812501760fdc56d80dd023205641d883b715ae2b440838435060a0f0c2d84097949a035409286c500ea056404b85e50251025e52685cf19a501be0a382f480530d541ac8ad500522b4201dc03b038e2edc17f82fb15ae00e61d68ad0804f071c033806300d60564560827703b207845578aab15ba061c148806f01362b5404f8ad301520ce4013835915a21b2c16082cd0c2e18442fc8619036a357410d83691a3e0b42013c09715aa030c5558027155e00e412d8ad9028a13b469a811702262b5c52683b3076a1b2c6f5846f090222f2054cad50186078403781d91556009c031806b00ce09dc5578039038e096c0548ad9028a13b469a811702262b5c52683b3076a2b44365846f0cb902a60e38063194e2a3c0548117022632ec56b40a98186009c01c85790b822004086409f9582026c56a80c303c20a4403781d91556009c031806b00ce09dc5578039038e05640548bb70b5617bc2f982bf0332329c547809f076e1a4204fcadd15562b440cb81fb013d06660ac8ac101362b5405481d91556009c0e381e1052201bc031806b00ce09dc557803901862edc2f782bf15ba06641ac84ee857f2b640a2858083332b040f0829100de0764555802700c601ac0338277155e00e404d8ad50186071c05485ab0be605640cc825500a234d413cc43715b502a60878117022629d456b86d11499026e56081e1052201bc0ec8aab004e018c035806704ee2abc01c81c704b60b0c56886cb013633ec27d833906ae15ec56c814709d6347c51280bb04f2331c05482bf07860b3416585b315ae16ac1e9810f14e909e656e8ad3012e0b0424886590599026e5608291058605641b481d903c22b440378aab004e018c035806704ee2abc01c8add038e096c5fa84e919fe026c13c8c83151e28941c985c50c1e16bc6ae810f022e2b4c53a85d715ad0b0e12d85b909d20d4a037cadd04b60c2c183830115aa2b4456985b9058601ba148c2e505222b6a172c14f13d10a4656089e9017e0764555802700c601ac0338277155e00e40f08add038e05642f48ad705220c1c56886e104b60ecc5268acf00ce01ac0ac816d0bda) (ReplayFast.packedGroup 6 0x52e62f82028287050c0a58a448417018431d40b595ee28f436f86d50169049610587d3024a0a843c38e23001205640d6420b852a04920fcc00b03df060c0d941338856109c3f6412f967203645bd41259a1a1fd206bc0d70fd60a543e840f99a6e0acc604855d0a55035e263855308ba1fb2062c459024902860978132811f00ec07b808a80d3132c1f783ed088e05a428840398b16312c62f8cc28027023c06b80130072226405681ee807300e405080d7011e07e44508013018a0f8c07c806903021f5c70388248143035c009808f014107e606b808f1c4220940c0801281f3035c009808f01f2228471081ef8302209207cc41d08322094056889881af166c01c40c58b3622b2050c4030fb5026e05087ac811f023c04d80c5113638842ce40c5830203147108823189a19f430086391c42208c298855f102e386c14e83e1101e0f741ed824501f1031604d8181103e026c44f8c4d0cfa18e429888791b8a121433f8621080212fc15980ad199622543eb838f068e305c16487271139026e00981830026026c3e780ad030206ca04dc01302161f62009c08f0fa6023c0be8012811f167c01cccc1007101a61c786490c4610fa01cc039185e20940be87da8073023c0348039112e21ec1e184f51982164c411855d01f6109c11b8a8b16022e5c04d403990f60f0c056865b1682208c5cb80390fe5023e062808f19822d0440e817d0f9d023e660859d185a1f5c660853100d2153425f83c307c6100462681ef0bfe19f43408b2d0cb6122424586390b4e2e5c047841d01ae205a047c43f16262a2c1c883b10d76023c53140c580d203141b483c309ea164c2ae87d705be2c0417a88c715e10316034810b06d2109c6608c2d0b2a002c3eb852105be01a41e1840b018a07942028afe821714c41f181f880d3301c660881f02fa1f4200eccf71896042c08483bd077600740348c4483df14c41f181ef03f310645a441ef830220720ecc1d9014e217a0ecc1d9181e21820ecc2a305b1071e18785870fad03ae09d80ea83830324260402f89ca0e9c01740dd89d63784125854503e6132c1a782391b7e373461980dd1ac606ee170860d046106d625784a901920e0a0d9cd0d0ef60a8410686370ed606b66048198818b03146788774818b2db43bd84e7078630b43bc82950ee20a843b5834f03da129422d81990ee62c6c1398bee802300440624031802200c20d2c0110a9d0666008826282670044099419780220b8a0c6c01105cd061e00881ba81d30044074402d802200b20c2c011047505a6008823e82b7004436b415180220b1a0a3c0110b7d05160088266827b00442be412d80220a1a094c01107bd04960088bc2822f0044175411580220e12088c01106c5043e0088360821b004419640fd80220c6a075c01105d9037600882a481b30044146406d80222d7a021c01100d90106325864f15cd00fe2a284b6807b10942b3401180220a8c02040138e42002a008c04101b200440c1874c8023037406c8013002200f401f8043027a0264366404381ba10bc06c804102ae135c02140dd81b20374366817d0081037609b80d9007a00fc06e81730d99037601e803f0131036600980d90022037409e8b3e81bb104c02080510a8a389a06dc4e70621036601e803f01b204dc0b940d9808230bc2d086b280871da4388871b04be1d8a020c0411a1a1ac2020c0d9008215dc01e803f00861a4c2d186e280830104021c03d007e05cc14a81370d410106021803d07121a8c06c86b5008200fc349842b0dfe0af4206816905421a5206cc0db0d2603642cf803d007e1b8a06cc0d901b700f401f856f052a1a8206cc6a903021a4a06bce1b052a208a045ccc3077a0eec1eb85410115031607386d3027902e6331816302b62a62056c0a9056608ba055cb6d005602ac5de82a900322db40158cc109e6164c29480a918120b6404b81c5015a092405c8c110c0a072414a87fe8173132c67f88c70bee06946b3850f0662082a056c7cd0fae06cc55a8cff0bee06440d283c50c0902ae35582a3052622b2054cb6d005608b2053c18305b1021e1f18c21180900660538019198208a42ae852901560acc71084f30056021c32d85fd0c5d029e05480510f9200642cd8cc080332cd4054802b0032157c053842f02ae1f22053c0a91102060c3e44019814e02a42798b9119c61e8c440887d10ba222c4438019110614cc243828f10da1514056865b19ba0b82056c0a90c1218e433d80ad10fd006643e854105c20064147886c80331314388824d049e0e6401884fd00321c92018c031187d021e0558bd10662382432d850b0a4a021c0fc8256815b157c1ee824d09aa360c596835b0e4a0eb419740a980560a5415187c0814f332c616855d0662196c0b78131193a0e2c28284ff0a4a0ba45f3818d0665028600783dc813f11142218b1881370a1417b409781a2024c14d87da81270a6c14e821680e710ac26f80a306ed01c60f58dbf09d63284027c4cb047239540c48210809b1eec028881280770f642308e5b077100e620e8bac806f2a740af8af080630b4c0f740278132317c32340238296053c52389d918be0d9c04c4021835a0f54625400b8016343441c400b85461dda004c6f50eed001e29083b88007000c56a8031000e19d412d80368007009c547800915ae001c0018cbd14e9))) (q (q (ReplayFast.packedGroup 6 0x1bc40058121004e018c65f80091581009e021813d0b51002e125802d001214540aa80548013002400583b10012002c0908517005a018401384d107d605a442b402780c2017c004800b024200b411a83f1004e329c268821680c300b4227405f80160024125802d0516336c25a81f7052e113c09085450c2a0f440dc400b805a1124004805f0aea30dc6fc82411ab6175409b845f0015017e01684490a2e117c42b400984962d740eb80091bf20a2c0f98dfc8013092c5ae81d7001230dc6f08dfc80bb112435b8092801300b402f844904962d7402e80c108be002c02f802d08be1124125820502b237b400480cb0d6d017e12581d70496015665f8b5c80171b8c005402d8496017c02a803d00f2033c0eb80610a720a2c037840b005901e601e8002805b1134016403d80be00f42858079030e098467b84ff011a2afc3208a6f157602041e4800b04a611141148abc811b2cdc06484b10475020621a8aba80f3017c03c8445074614142a28dd9077a0ee412e821080f313fc06680558496304c60485450e4600f422a802b03320154040858d00f21b9437181a4810300ac1258c13007a2d8403081b50c86167c02a861f03f101e61258ce8807b092c2a284b7012a1c64040805f04960234145803d0d0a31cc03c4081811a1024125828b16c200f402f826d057a1a141888081025e051405785f6812b092c046828b16c2017c29280a102da0f6404a837a8143023427f850b09f2092c1458b61007a0704050810d028a3a7a050c4ff0a4a15145c985a2811b1c640f982bd096a2ce401e871918aa1a140f981b503da12a467a81a50b4614f2030c24b019e075c38f403d849615140338061011a02dc0fb81f317fe158401e810101420a0c2fb871f1cf6318406e811f01d20cbc6d7817281bb07b411f40a18202092c2a28bff0ac207cc0f680610142038412b822501b90386080856100c2019c2a28c991b82037673d8c61065e02c201ec0b7011a037408f811b03e606d401e40dd816e07cc12581ed011a08f205bc24b051604dc42c824b05160234033805f09d637b42fb80af01ba038408c80b681c303742758b5d023602de0408231016e0f62040c08101de0f6206ec4eb171611fc0f48509046102be125828b16c215141118189168638ec2b081a9083e0372046c06100be092c2a284f90a16141427f808d023e046c10280e101f60a2c29284ab034e37b405781ba834f32b462b807881f7046c03381ed03ea07cc21d81a718ae39ba070c4ff0742033667a85a2811b03d4130407986f60f62037c3f30059017e125805f0d9d00f601e80fa80bf01e418e824b0a8a0484046806f00860434066842d076603cc10683d1096e023c070805f0515038625a81f703ea0542037c24b024202342a280e1095212d40fb81f500de06e607983b302a101be18e83d107e20e84223806e81c303841258121076201e418e854516c20a2c72186e50372302425b847307e2111c2fa80fa837301e442c80e184960514090808d00f213ac0f98c13046230ec62f8b3701c211dc02f414583a6073c12b405f876215141f48d9f1c4e168c2fa88570366088431f825d00be0752070c4eb0762048418e83f101c20e846ec85631af2125c0dc8480811b075c0a24079826e37b4125828b19b612d40fb86cf00f203cc1d98d7102a202340b941d783ba075a12dc46708be1bd211fc2ad049608f612b8ac1044b033c67c4221845a1b1c130824b0366317c112822116c237840da853c844b0a2c36481f30369088611686c704c2317c0d98ac101821b8a0eacc090f1e10043c141a5844206ca0c2c59f096a129c0d2818500c6394c05781d50d3d00ee20583e90076317c04541bf856a165a0a9c2d5037d04ee028804c825f128c15340fb8dc606ca049c45f0249023e0f68e3280cb308c26786e500ca0bca039c15306dd009e264831906420d72011c159004604fc01340718816113a026c071165a01cc092804d011e03ec3df854901261ecc1f1841b020b31fc2988c50812701c418787b900e60494047804d066203ec3df84110f5e313433b8b1f1782108c0d986830449023e3de8b3500e101ce5a08071809a01c43de80fb0f7e01cc20983f70f560db412f81370f5901ce0388c0f0f7901c6604804d0f5e01c43d980fb0f7e1ec426f85490a62073409280730cee2c7c5b340738f5e12fc2b883e907fe023a038c7b100e2049460487af02160132038cc0901f61efc3d887af097e01345b986870b4a14c4600868b0c9a102c049810507ee2e5409d84cb03da35340c8812f03661ec43d7832501f61efc0388dc705b21edc039833d08c903ee11e80fb0b3e0db211ec23d01f502ae333855d015503ee07d87ab047e1ecc2368cc1185a1eb416c87b90156138c3d840fb8f5606cc11f87b301f609cc12d87b1084e2bc212dc23f0cb62e5c53d423f99e208fc2cf8124847f10bc1b6823d80561eb414a859b0f7908ee05984e90705013e275804e847309bc05440f182be03c2075c0d901d5024e2bb8092837f01440df40e9850603a203ec49d00f900ee1f4803a820f168c62c855f020d075619081d4846f10bc0e142338702347a117c181024908a60d98833080a30242b6421b8dea002a10bc5f5024908466d58d00841b0f541ee40f1817603c20a5cb190249050600581df0016052c09283670281) (ReplayFast.packedGroup 6 0x3c0a2405b813e0572022c42f003a070a01dc07119c500b60c18000801f00ec016829d0546013464a8295001e30f4265826d018900b6151803b005a01145ca81b3030205aa022c02d02d60a84151803b053a0134022879107fe11542a3805b05460a843c2841b0f1a1bdc082405b85460a84604828100760a740268295001e01143c8854518c61e2c5c6878c805b102c15182a1053a00ec0268295001e011400e87850f222e540d9842907ee2e746ec80eb005a302404580cd013a0d141d9844a808b01c422a403b8546000200cc1570001004e26580ae800300ec022859f002600640808001003a035c616810d05be016c660811909c60b6202dc0d70366155421382f71601011600080d1015e004c01d8133008a035c2af854505c20d9408c824501ce093409684cb09ce036c23b84ab00620b641c380dd03920432022c125015e004c00c8101007604cc00083e30a9a1064022810d00b60374299805d090a38140d7811904920b5c432405d802604cc092805b01ba14cc1f1854d0aca02bc00c803b02021064022810d0aba00043358607025a11dc16c83fd0f2e046202dc0130266006408080af07c61064022810d09261e82022c54d04ca03743d084850cbe0f3c32a851b1c3d0066057803b0026000402281b3003202b4265824905b2079c11c81b50219011601d81590142056400981688077004c0cd40398b3e03ea009c2950003004c0008b410249004e057803b0fba00e43e6826b0f9e1f640098531000204942658045003a035c71f83ff1cc604a2022c29d009900ee009826b0fb214c400081250b3e30b405587d7015e02543e784db0a9633c406b82df08ea12142438e0a807300042068124802700040928b4103661f6400987dd0a921f3c71a86870b4a1a2c312842b09be09ac2988001024a011420687cd064a30041ff803b01ae02bc265805d05b20aec051837905be1f5c272856b0f8200e445c40138f9e06cc00081250b3e135c60480d70f9a109c0338013014602d2000c7d90bb60004085809b00b61f7413580191812021c3e6400180b61f7404d80d70002016c3ee809b179a360c009817d073e115c1158a5e821709ac29887d881371f643e7805b0fba0114135853118121f3425f8c4d0802042c33f867d01ae188431c855f09ee0b243e08e1b01360f8425b8255042a0ee202dc26b0fb2016c3e78c09039a1f3202dc7d904d630243e68c4d0cee2c7c02d841b038e035a02dcc7f0fb1008e02d8022837f1514010419780e231aa065c1c103f101b60cb83bd07720c5c0364071839616440df807107460ea425982b1055e167c23384410abe312c06586a702421abc0048b5280e306fc2cf8070839706fc0e0c59f0c8506fe0e081bf0435070601581ef037f056402a41998f321a641de40fb9812057407d88050f9613c43ee8b7d053a01340cc82a10f2106ee1f08494837313946ff8be7090230ac003418d8b3e164a0bec18d103605f43e6418d8f9a06e400e8183112100062af80a90002148c32d8d8303d604c40b6818c837306e444881830f9906e621781570f99064e0ac819318be1bfa044c089024906de21e8124836b13742ac821e82a734340a941a99a1a1b1a0d3cd0d116d069668681a4820f343408340d19a1a034204bcd0d012d066e686840e832b343431b418f9a1a0c9a0c2cd0d04a105ae686885682d334345fb415d9a1a168a0aacd0d10650516686882e82833434406413d9a1a2062099cd0d100504be6868842823f34343c741199a1a1f2208bcd0d0fd5043668687fe820334343f240fd9a1a211207dcd0d100d03d6686883e81df343443440e99a1a2052071cd0d10510386686883c81bb34343fd40cf83962a32041cd0d03be05641b3808313e2033c62a82550406317c54f8a5b032a17442dd8c8d03f608b2041c65b0106077c0ac83670406317c2c780b3003a02240a040b383b604cc3f3408383be05641b3820318be163c05982891bee313c6c180828167077c0ac80e101ba13d410580b281bb165c2cc859f0abe0372070cd6d1b06167c06ec0d7083a0492067c1df02b20d9c1018c5f0b1e343402680d10d8e321c35c408982b20222066cdd90a8a056c24f81a10afd032e2ad81b28103020410740c98132077c2c68526816f27940ff8aa8815f343411640a1874213a42cf8575037d02566868051009a034435c4093886a0bc2045cc090f05022621086e88103075c2fb405580aa08bc0fc406f813e000a00ec47b171211142238b2d1bb201bc040840d003902065c4844507ee111c5968dd900de05b40b58b9501c6043c59c80890b42142c1ca81b7012e12d407e8117033607140c7407994ee058c56f406f994a0f646638b1880d732f4233406780260762030c15d02be28a202dc07318be1a1402d86a680bf0d34239401d98be022c00e405d8572105a02bc67315062bcc0b080c1146901560be81f8804f061415a400b84ae07842fb4009805a092c00485150016009c033805501ea081402b83bb1812007a02bc02d0016009c004824b01ea081428a854500ae139463083be80af009c005802d0012091c12580f500ce0154145834b0c06017202ac24b005a091c14585150df210cc26585fb19461ab461984e518c201ec24d8397062a0542013c24b005a002428a805700d6018c01381548017092c01680090a2a)) (q (ReplayFast.packedGroup 6 0x4540df809680471b6c002401b800a1b6c00d845f024a317c15b401b86622cdc00d4021822a025a00dc32b000a18ac04c8103065618ac0028099004a042462f80530756018c1fb801b01ca0084011850500b6157c01f85c9012e37fc0cb81bc804b129c25a84ad00b2317c2c74023800a0cac3158099095a04245d580890dcd003e0b181651421001e007800702f5003e003808b04e6001403c800f011609cc003802506ce008c0028a4f13d6057c26581491522023465e864b029500960028165144d008e00280f700f1001e0458273000e03dc0118005004a00f405c402580460014045800701ee09cc5074023804a0ab4041800f0056022c028800701ee09cc0b980230d2e00ec2334025855a020c0458051001e00ac09d800704e607ec0b78023004a00e416288c500821a241a78639006a2c640348485097a028a012c42f01ee2a7453d84671a260ec41d989ed073a358a011c12502ba10d4218847915d9001e02f800700460ab40128171006e022c139815903da07ec265802f046600d4292840914ae27b401485b4805f020c015808b04e607b40fd802f085e00ec0238a7b0a0e344c68f89ec805f04940ae802f15d1011e25684cb011609cc0fd842f007629ec22785131a2601244f64037811609cc041802b02b201345328a43153a034c0ae842f00820d3c01a8a9301862d8a01ac08506fa36ba012c023055a020c02f800f00560564003808b009a09cc0f68037085e05cc0258035009e24d45218931153a009408980bb00b600e42658a97058a138446280410d160d3c19180471526111c285850500b22a541098a9b195a033c2f4404781fe17bc30e81b106e201dc02383410941013e217800f011609cc027846700ba1b74036404f801e0564045827304fa04ac21785e70b5a171c2f5807f009e111c24780fe809f1a6c07f404b811609cc01d8a2a806f00ac0ac827d024a057454e8a571456035403a81270bce171c5158a9d02e610d40788aed0bae2b8a011c007011609cc0078005006e012c0114037800a001c045805f009a09cc007804f007200da027c429003a0282025c005000e022c13981ed006e057413684cb01b6065c198856a800f001c0b7803c800f017c0c38006807700ac045804d00721384020807d0a1600ea020c03909c213e401dc0a3163214d40dd4007800e00ec15e804f04da024a003c005011609cc0f68125141e32f40208007011e142c025405f811609cc0078051000a017c01e86690122283a02fc0050d7e0d9c011c06102ca286a007c08b001e09cc04d809d00a2001456f803d141e017c011409b80a2026c002409d80a2015204dc0b9153203dc09f8a54812309fc342400f811609cc578800f013a00ec048400f813a0074045804d000a027404d803901460b142c486890c020284134800f0231028e14e813281430a7408b409d80aa026c015815c8137022c1398af0812b003c080403d86ce00f2048c05b172901f60488ab903da38cc6e784cb00fa36dc242819102ba024c0cf818916320f8404a8367041102560458051055a020c07d82c5118a1a2c344864d0c72146409985370ff1024e08a80d9069d0246139808b992a06b2043c07b03da081c23880971c02056a035c20302ea001202fc09f00d5001e02f8db31bc50016007800500aa001c0974083801e020c15482d88107007405380ee809f07c40274005830a001203fc167017901be0c781a880db05941e04021875e0082021c06d02ea139c62085990f3214a4037811b192609cc4638613008501be27385990a5201b40ba8c410f322e845ae809480db020c06540678abe331202ec36906e639c4571404b95e200dc0b280c1145500f6060808e805f10dc578401f8b6e024c346400d801e047a002c06701f9000e001814f13c9000e00182731571000e55c89e5001e02fc0018005001a1414563801f0d8206dc564401f93ca10bc0378acb06860e6c31385e3080d0036006870516c20002006c003007a0002002c00313ca02fc007854515720be40178259000a07ec00f8acd06020c2c1868ac5158e2b241e881230019007e17c8505158e0c0c18482fd15862b24562801f075a0f4403f400584ba292c025800f13ca09540368091000a03b402e85d280db003c12a85bd00bb182c155827d000100be10780b7023d001e003859f005e003c07e402f801e2d0402e801d000e167c0d3813d0b0a1a24300802f0a5e147429a85330a7603a407081af08aa158c2498757097100be01784cb034900be5a08007027a017426f801d034e0a7c2428ce107c2027c0aa85850d1619540d9868902a6038471280f5037218040d78ab301d2139406281a4800f003c043808b16820074352809b09ca055403380fd00ba2dcc34586250d0e137c19281a70ae60ce4017806d01c2114425d827503c60c4419a8ceb05de001c28980c704f5001e03380fd09be0ea404e840b000d02762998485053d001e7298d9d1ca2001c1f7865280db019c07e84df16d638ec249838d07520dd416e8d9d1ca214840e8846b195a102c036822315c1026e0aa806701fa01745b9868b0caa189434384df064a069c2b980f508a6118c67682df090e155c242838d06f2038414b8717098a0c442a0840b03ca13ac57f814106820872043c00f010d022e09782a30365021e60480e280cf05a401d819480bb) (q (ReplayFast.packedGroup 5 0x11342858640801b005c00c8007802e02640ac800316822c64010809f1bb235e4008800f003e01cc00380b308fa00e404a800d1c6a15cc26f81ab03fa0804345863502c2015c47c836b14610046001807b00220ae40038c0910d5008600b86e2803f02640ac86eb0002053406f810e8033111c3714017885e007c00b83490031005e2058017163204741bf801e802f102c00f8b410252005c6d78021002605da010c01f02da2dea00fcb970029004e02281370001003e2f8816302ca26f2005c00f0dfd000e273802100e2157c2ae80030b1a30240058013056602ac04b86f5003e019c11a87350932134412183ad099630fc5f5850c803f0084009800b0dea000c2c680ab1812007c315845e803f0084038855f00260004001858d0566302400f83fd094e140412d8035078e05ca00fc00300421634009855f00161bd409c80710002025c05582b30aba0fcc09a813104b636cc00f8025038a008a012c5210a123494204850308d200cc672402389ce008c18f8e49015d008e04b82f5028e3744057401f876e007a009c021000601c429084e70026008c1fb83f5077a129c06f84d280470ad400a83f308ee02ba009c00b0042000c2c6855f00e214a42b480230242004a011c61504e21c5c1fa83b100272d7404b400b8042000c2c6807109ce2dec2058bc516822ce4255844f074e119c1f780270042157c03882370001000e021802100e21574273800b08220fcc00180af099614ac25580db010e00a2001c64300460704010855f0a5204c400181070f32046c5ae4003804214a40388023001610441f980250262070409a81791aea00ac102801301b600cc001402b9aea1574038852909ce0edc00980db00560204054402b8066062c0a8848d015e14440d1879e805301c42af80010aba00146058e0100ca00aa012c00b07e6008403880230a52131406d80250a5a00a2015c00f032500a62a180ae804b002c1f984c501b6008c09880310151002e01181c10042157c03885290a42139c6ec8025098a302401481110342002c23540298002134c06f83bd046a13344f740259bb2302401180210a4200941de80f3077207040388d01033a1bd41f34025804214842af8199165a01c401181c109ce08d460483f51bb2129c16d80a501e6134c05880f9015d008e0108071012d0086010801b8036025a010c12d07fa139c09680210622132c22a80ae80431514170824f09521154273818d09a600b437a401b800e01ba00acb7b07fa008400d8331000a008c08a8015012e077c06482b880470cc425684a7000a01ac04c8367044e15ac08a8c71015d008601083f706ca016c00dc01b0046) (ReplayFast.packedGroup 3 0x1000e003409b80030009001e003800a800b002400380050e390026004800702b90026004801a801b001c0078011175238cc00884cb175237941888003001e0164006400f802200540288df9000600440078c5b028500465d4801118ba02ba008c0510029003e003801507ee0ec4001815d04b60ff419b83f70432120a006c15d0df100160bf80048017060c38e4001800e01540c38000800f0074001800b1682001c00a8bbf081632843618007168200545df8c0d00c607a458c8005016632fc55f400b80262dea003c017001a0014003800a801b005c0098172800f005c003840b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19090 : (runProg 6 (evenMask 217) (s19090,get4 s19090 0) p19090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h91 h96 h106 h109 h111 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u32 (R u30 (R u16 Z1609 16) 30) 32)
  have u28 := (R u32 (R u30 (R u16 Z1618 16) 30) 32)
  have u24 := (R u32 (R u30 (R u16 Z1620 16) 30) 32)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s19090 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4897 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u30 Z1096 30),(R (R Z6882 u64 64) u111 111),(R u30 Z1096 30),(R u30 Z1096 30)⟩,Z2362,Z3575⟩,⟨⟨(R u65 Z212 65),(R Z5492 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1484,(R Z7275 u111 111),Z1484,Z1484⟩,Z2662,Z3878⟩,⟨⟨Z526,Z6106,Z526,Z526⟩,⟨(R u4 Z1828 4),(R (R Z7831 u64 64) u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u120 Z2900 120),Z4310⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R Z6522 u28 28) u111 111),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,Z2013,(R (R Z3209 u94 94) u125 125),(R Z4754 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4972,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1158,(R Z6931 u64 64),Z1158,Z1158⟩,Z2410,Z3675⟩,⟨⟨Z281,Z5557,Z281,Z281⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z7385 u111 111),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,(R u53 Z2736 53),(R Z3996 u78 78)⟩,⟨⟨(R u68 Z587 68),Z6202,(R u68 Z587 68),(R u68 Z587 68)⟩,(R u68 Z1864 68),(R u121 Z2930 121),Z4478⟩,⟨⟨Z899,(R Z6650 u64 64),Z899,Z899⟩,(R u120 Z2064 120),(R u120 Z3304 120),(R Z4778 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5050,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u120 Z1224 120),(R Z7056 u24 24),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2491,Z3756⟩,⟨⟨(R u4 Z347 4),Z5842,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u1 Z1663 1),(R (R (R Z7642 u24 24) u28 28) u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2762 53),Z4086⟩,⟨⟨(R u16 Z654 16),Z6286,(R u16 Z654 16),(R u16 Z654 16)⟩,Z1938,(R u121 (R u106 Z2980 106) 121),(R Z4612 u124 124)⟩,⟨⟨(R Z967 u91 91),Z6732,(R Z967 u91 91),(R Z967 u91 91)⟩,(R u106 (R Z2187 u105 105) 106),Z3382,(R (R Z4799 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5233,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1336 u94 94),(R Z7169 u64 64),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2581,Z3830⟩,⟨⟨(R u65 Z421 65),(R Z6018 u111 111),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1787,(R (R (R Z7704 u28 28) u31 31) u64 64),Z1787,Z1787⟩,(R u53 Z2821 53),(R Z4178 u124 124)⟩,⟨⟨(R u16 Z710 16),Z6434,(R u16 Z710 16),(R u16 Z710 16)⟩,Z1973,(R u121 Z3039 121),(R Z4722 u124 124)⟩,⟨⟨(R u68 Z1016 68),Z6802,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2242,Z3441,(R Z4850 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4915,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,(R Z6898 u111 111),Z1114,Z1114⟩,(R Z2374 u42 42),Z3593⟩,⟨⟨(R u65 Z219 65),(R Z5502 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7290 u111 111),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2674,Z3883⟩,⟨⟨(R Z544 u91 91),(R Z6126 u28 28),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u4 Z1836 4),(R Z7837 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u120 Z2904 120),(R Z4346 u91 91)⟩,⟨⟨(R u65 Z840 65),(R Z6594 u31 31),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2028 u111 111),(R (R Z3234 u31 31) u64 64),(R Z4762 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5000,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1165,(R (R Z6989 u28 28) u111 111),Z1165,Z1165⟩,Z2420,Z3691⟩,⟨⟨Z322,Z5575,Z322,Z322⟩,⟨(R u30 Z1520 30),(R (R Z7503 u24 24) u31 31),(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u117 Z2741 117),(R Z4024 u78 78)⟩,⟨⟨(R Z621 u45 45),Z6218,(R Z621 u45 45),(R Z621 u45 45)⟩,(R u117 Z1903 117),(R u121 Z2938 121),Z4506⟩,⟨⟨Z913,Z6666,Z913,Z913⟩,(R u120 Z2076 120),Z3339,(R Z4783 u78 78)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5087,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u57 Z1248 57),(R Z7067 u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2501 u111 111),Z3776⟩,⟨⟨(R u68 Z367 68),Z5954,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1712,(R (R Z7655 u24 24) u31 31),Z1712,Z1712⟩,(R u120 (R u117 Z2782 117) 120),(R Z4110 u124 124)⟩,⟨⟨(R u16 Z663 16),Z6370,(R u16 Z663 16),(R u16 Z663 16)⟩,Z1948,(R u57 Z3000 57),Z4654⟩,⟨⟨(R u4 Z973 4),Z6744,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2196,Z3390,(R (R Z4811 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5296,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1340 u94 94),Z7182,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2607,Z3858⟩,⟨⟨(R Z436 u105 105),Z6034,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1803,(R (R Z7722 u28 28) u64 64),Z1803,Z1803⟩,(R u120 (R u117 Z2835 117) 120),Z4252⟩,⟨⟨Z723,(R Z6470 u24 24),Z723,Z723⟩,Z1977,(R (R Z3075 u28 28) u64 64),Z4732⟩,⟨⟨(R u117 Z1053 117),(R (R Z6828 u24 24) u64 64),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u106 Z2269 106),Z3469,(R (R Z4873 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4945,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1124 u94 94),(R Z6908 u31 31),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u109 (R u106 Z2379 106) 109),Z3632⟩,⟨⟨Z249,Z5525,Z249,Z249⟩,⟨(R u32 (R u30 Z1502 30) 32),(R (R Z7344 u28 28) u31 31),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,(R Z2689 u56 56),(R Z3974 u78 78)⟩,⟨⟨(R u4 Z555 4),Z6150,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1851 68),(R Z7845 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u120 Z2908 120),(R Z4364 u91 91)⟩,⟨⟨Z864,(R Z6618 u111 111),Z864,Z864⟩,Z2045,Z3255,(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5022,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1178,(R Z7019 u111 111),Z1178,Z1178⟩,(R u16 Z2458 16),Z3725⟩,⟨⟨Z330,Z5673,Z330,Z330⟩,⟨Z1595,(R Z7580 u28 28),Z1595,Z1595⟩,(R u117 Z2747 117),(R Z4044 u78 78)⟩,⟨⟨(R u109 Z638 109),(R Z6249 u28 28),(R u109 Z638 109),(R u109 Z638 109)⟩,(R u117 (R u109 Z1911 109) 117),(R u57 Z2947 57),(R Z4542 u124 124)⟩,⟨⟨Z922,(R Z6686 u64 64),Z922,Z922⟩,(R u106 Z2175 106),Z3355,(R Z4788 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5113,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1279 121),(R Z7122 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 (R u53 Z2512 53) 57),Z3786⟩,⟨⟨Z387,Z5978,Z387,Z387⟩,⟨Z1744,(R (R Z7666 u24 24) u64 64),Z1744,Z1744⟩,(R u117 Z2786 117),Z4120⟩,⟨⟨(R u16 Z667 16),(R Z6398 u64 64),(R u16 Z667 16),(R u16 Z667 16)⟩,Z1961,(R u57 Z3010 57),Z4672⟩,⟨⟨(R u68 Z1002 68),(R Z6761 u111 111),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2223,Z3417,(R Z4817 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5338,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z7229 u24 24) u31 31),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2611,Z3862⟩,⟨⟨(R Z466 u42 42),Z6070,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1814,(R (R (R Z7731 u28 28) u64 64) u111 111),Z1814,Z1814⟩,(R u117 Z2845 117),Z4270⟩,⟨⟨Z748,(R (R Z6490 u24 24) u64 64),Z748,Z748⟩,Z1986,(R u57 (R u53 Z3110 53) 57),(R Z4737 u78 78)⟩,⟨⟨(R u117 Z1062 117),(R (R Z6853 u31 31) u111 111),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z2293 u124 124),Z3475,(R Z4884 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4964 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1128 u94 94),(R Z6916 u64 64),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2406,Z3642⟩,⟨⟨(R Z276 u78 78),Z5540,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R (R Z7350 u28 28) u111 111),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,(R u120 Z2705 120),(R Z3984 u78 78)⟩,⟨⟨(R u68 Z574 68),Z6170,(R u68 Z574 68),(R u68 Z574 68)⟩,(R u68 Z1859 68),(R u57 Z2914 57),Z4414⟩,⟨⟨Z888,Z6634,Z888,Z888⟩,(R Z2055 u56 56),(R (R Z3263 u111 111) u125 125),(R Z4772 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5040,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u120 Z1212 120),(R Z7031 u111 111),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u16 Z2467 16),Z3732⟩,⟨⟨(R u4 Z335 4),Z5736,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R (R Z7634 u24 24) u28 28) u31 31),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u53 Z2758 53),Z4058⟩,⟨⟨(R u109 Z644 109),Z6266,(R u109 Z644 109),(R u109 Z644 109)⟩,Z1924,(R u57 Z2955 57),Z4552⟩,⟨⟨Z950,(R (R Z6706 u64 64) u111 111),Z950,Z950⟩,(R u106 (R Z2183 u105 105) 106),Z3375,(R Z4794 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5177,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1316,(R Z7141 u31 31),Z1316,Z1316⟩,(R u121 (R u117 Z2550 117) 121),Z3794⟩,⟨⟨(R u1 Z401 1),Z6002,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u106 Z1755 106),(R (R Z7684 u24 24) u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u53 Z2817 53),Z4146⟩,⟨⟨Z705,Z6418,Z705,Z705⟩,Z1968,(R u57 Z3014 57),Z4690⟩,⟨⟨(R u68 Z1010 68),(R Z6776 u111 111),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R (R Z2237 u105 105) u111 111),Z3424,(R (R Z4823 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5422 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z7245 u28 28) u111 111),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,Z2639,Z3874⟩,⟨⟨Z493,(R Z6089 u111 111),Z493,Z493⟩,⟨Z1818,(R Z7805 u111 111),Z1818,Z1818⟩,(R u120 Z2893 120),Z4294⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R Z6506 u28 28),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,Z2003,(R Z3179 u64 64),(R Z4746 u78 78)⟩,⟨⟨Z1070,(R Z6871 u111 111),Z1070,Z1070⟩,(R (R (R u109 Z2345 109) u111 111) u125 125),Z3505,(R (R Z4891 u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4901 u78 78) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1103,(R Z6883 u64 64),Z1103,Z1103⟩,Z2363,Z3577⟩,⟨⟨(R u65 Z213 65),(R Z5497 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1487,(R Z7280 u111 111),Z1487,Z1487⟩,Z2665,Z3880⟩,⟨⟨(R Z540 u91 91),Z6114,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u4 Z1831 4),Z7833,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u120 Z2901 120),(R Z4322 u91 91)⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R Z6526 u28 28),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,(R Z2024 u111 111),Z3211,(R Z4756 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4976 u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1160,(R (R Z6979 u24 24) u111 111),Z1160,Z1160⟩,Z2411,Z3680⟩,⟨⟨Z301,Z5567,Z301,Z301⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z7394 u64 64),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,(R u117 Z2737 117),(R Z4008 u78 78)⟩,⟨⟨(R u68 Z592 68),Z6206,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1871,(R u121 Z2932 121),Z4489⟩,⟨⟨Z901,Z6654,Z901,Z901⟩,(R u120 Z2070 120),(R (R Z3313 u96 96) u124 124),(R Z4779 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5054 u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1229 u96 96),(R Z7057 u28 28),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2492,Z3758⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z5845,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u65 Z1689 65),(R (R Z7652 u24 24) u31 31),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2763 53),Z4094⟩,⟨⟨(R u30 (R u16 Z655 16) 30),Z6350,(R u30 (R u16 Z655 16) 30),(R u30 (R u16 Z655 16) 30)⟩,Z1939,(R u121 Z2981 121),Z4620⟩,⟨⟨(R Z968 u91 91),(R Z6736 u24 24),(R Z968 u91 91),(R Z968 u91 91)⟩,Z2189,Z3384,(R (R Z4804 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5234,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1337 u94 94),(R (R Z7171 u64 64) u111 111),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2582,Z3837⟩,⟨⟨(R u65 Z424 65),Z6022,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1788,(R (R Z7717 u28 28) u64 64),Z1788,Z1788⟩,(R u53 Z2822 53),Z4182⟩,⟨⟨(R u16 Z712 16),Z6442,(R u16 Z712 16),(R u16 Z712 16)⟩,Z1974,(R (R Z3050 u91 91) u124 124),(R Z4724 u124 124)⟩,⟨⟨Z1023,(R Z6805 u64 64),Z1023,Z1023⟩,Z2248,Z3443,(R Z4852 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4919,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1115,Z6901,Z1115,Z1115⟩,(R u109 (R u106 Z2375 106) 109),Z3603⟩,⟨⟨Z225,(R (R Z5506 u91 91) u124 124),Z225,Z225⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z7291 u64 64) u111 111),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2675,Z3884⟩,⟨⟨(R Z545 u91 91),Z6138,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u4 Z1837 4),(R Z7839 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u120 Z2905 120),(R Z4350 u91 91)⟩,⟨⟨(R u65 Z843 65),Z6602,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2029 u111 111),(R (R Z3235 u31 31) u64 64),(R Z4763 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5003,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1169,(R (R Z6991 u28 28) u64 64),Z1169,Z1169⟩,Z2421,Z3692⟩,⟨⟨Z327,Z5579,Z327,Z327⟩,⟨(R u30 Z1525 30),(R (R Z7511 u24 24) u64 64),(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R u117 Z2742 117),(R Z4026 u78 78)⟩,⟨⟨(R Z622 u45 45),(R Z6222 u111 111),(R Z622 u45 45),(R Z622 u45 45)⟩,(R u117 (R u109 Z1905 109) 117),(R u121 Z2943 121),Z4510⟩,⟨⟨Z914,(R Z6670 u64 64),Z914,Z914⟩,Z2078,Z3351,(R (R Z4784 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5101 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 Z1268 121),(R (R Z7109 u24 24) u31 31),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2502 u80 80) u111 111),Z3778⟩,⟨⟨(R u68 Z372 68),Z5958,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1734 u42 42),(R (R Z7656 u24 24) u31 31),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u120 (R u117 Z2783 117) 120),Z4114⟩,⟨⟨(R u30 (R u16 Z664 16) 30),Z6378,(R u30 (R u16 Z664 16) 30),(R u30 (R u16 Z664 16) 30)⟩,Z1952,(R u57 Z3001 57),Z4666⟩,⟨⟨(R u4 Z980 4),(R Z6745 u111 111),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2198,Z3412,(R (R Z4812 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5305,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z7185 u111 111),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,Z2608,Z3859⟩,⟨⟨Z440,Z6038,Z440,Z440⟩,⟨Z1805,(R (R Z7724 u28 28) u111 111),Z1805,Z1805⟩,(R u120 (R u117 Z2836 117) 120),(R Z4254 u91 91)⟩,⟨⟨Z742,(R Z6478 u24 24),Z742,Z742⟩,Z1978,(R Z3076 u28 28),(R Z4733 u78 78)⟩,⟨⟨(R u117 Z1056 117),(R (R Z6830 u28 28) u31 31),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u106 Z2270 106),Z3470,(R Z4874 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4949 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1125,Z6913,Z1125,Z1125⟩,(R u109 (R u106 Z2380 106) 109),Z3633⟩,⟨⟨Z250,Z5530,Z250,Z250⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z7347 u28 28),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,(R u120 Z2693 120),(R Z3976 u78 78)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z6154,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u68 Z1853 68),(R (R Z7847 u64 64) u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u120 Z2909 120),(R Z4368 u91 91)⟩,⟨⟨Z882,Z6622,Z882,Z882⟩,(R Z2051 u56 56),(R (R Z3258 u111 111) u125 125),(R Z4768 u78 78)⟩⟩,⟨⟨⟨Z88,Z5027,Z88,Z88⟩,⟨Z1179,(R Z7021 u64 64),Z1179,Z1179⟩,Z2459,Z3726⟩,⟨⟨Z332,Z5687,Z332,Z332⟩,⟨Z1599,(R Z7586 u28 28),Z1599,Z1599⟩,(R u117 Z2748 117),(R Z4046 u78 78)⟩,⟨⟨Z639,(R Z6250 u28 28),Z639,Z639⟩,(R u117 Z1913 117),(R u57 Z2948 57),Z4546⟩,⟨⟨Z935,(R Z6690 u111 111),Z935,Z935⟩,(R u106 Z2177 106),Z3359,(R Z4790 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5172,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1280 121),(R Z7123 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 (R u53 Z2518 53) 57),Z3787⟩,⟨⟨(R u1 Z389 1),(R Z5982 u24 24),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u106 Z1746 106),(R (R Z7672 u24 24) u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u117 Z2788 117),Z4126⟩,⟨⟨(R u30 (R u16 Z668 16) 30),(R Z6402 u24 24),(R u30 (R u16 Z668 16) 30),(R u30 (R u16 Z668 16) 30)⟩,Z1963,(R u57 Z3011 57),Z4676⟩,⟨⟨(R u68 Z1004 68),(R Z6767 u24 24),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2224,Z3418,(R Z4819 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5400 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z7235 u24 24) u111 111),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,Z2623,Z3866⟩,⟨⟨(R u106 Z476 106),Z6074,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1815,(R (R Z7784 u31 31) u111 111),Z1815,Z1815⟩,(R u117 Z2846 117),Z4272⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R Z6491 u24 24) u64 64),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,Z1995,(R u57 (R u53 Z3116 53) 57),(R Z4740 u78 78)⟩,⟨⟨(R u117 Z1064 117),Z6858,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u109 Z2330 109),Z3489,(R (R Z4886 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4967,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,(R Z6921 u28 28),Z1129,Z1129⟩,Z2407,Z3645⟩,⟨⟨Z277,Z5552,Z277,Z277⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z7351 u28 28),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,(R Z2716 u124 124),(R Z3986 u78 78)⟩,⟨⟨(R u68 Z580 68),Z6178,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u68 Z1860 68),(R u57 Z2917 57),Z4416⟩,⟨⟨Z892,Z6638,Z892,Z892⟩,(R Z2056 u56 56),(R u120 Z3292 120),(R Z4773 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5041,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u120 Z1215 120),(R Z7034 u111 111),(R u120 Z1215 120),(R u120 Z1215 120)⟩,(R u16 Z2469 16),Z3743⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z5809,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R Z1603 u96 96),(R (R Z7638 u24 24) u28 28),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u53 Z2759 53),Z4066⟩,⟨⟨(R u109 Z645 109),Z6270,(R u109 Z645 109),(R u109 Z645 109)⟩,Z1931,(R u121 Z2977 121),Z4596⟩,⟨⟨Z956,(R Z6710 u64 64),Z956,Z956⟩,(R u106 (R Z2184 u105 105) 106),Z3376,(R (R Z4796 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5181,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1317,(R (R Z7142 u31 31) u111 111),Z1317,Z1317⟩,(R u121 (R u117 Z2551 117) 121),Z3803⟩,⟨⟨(R u1 Z402 1),Z6006,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1761,(R (R (R Z7686 u24 24) u64 64) u111 111),Z1761,Z1761⟩,(R u53 Z2818 53),Z4154⟩,⟨⟨(R u16 Z706 16),Z6422,(R u16 Z706 16),(R u16 Z706 16)⟩,Z1970,(R u57 Z3015 57),Z4702⟩,⟨⟨(R u68 Z1012 68),(R Z6778 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R (R Z2238 u105 105) u111 111),Z3425,(R Z4824 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5428 u91 91) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z7247 u28 28) u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2649,Z3875⟩,⟨⟨Z512,(R Z6090 u111 111),Z512,Z512⟩,⟨(R u4 Z1822 4),(R Z7812 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 Z2894 120),Z4296⟩,⟨⟨(R Z757 u111 111),(R Z6510 u28 28),(R Z757 u111 111),(R Z757 u111 111)⟩,Z2004,(R Z3205 u125 125),(R Z4749 u78 78)⟩,⟨⟨Z1076,(R Z6877 u64 64),Z1076,Z1076⟩,(R (R u109 (R Z2346 u105 105) 109) u125 125),Z3540,(R Z4892 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4902 u78 78) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1105,Z6884,Z1105,Z1105⟩,Z2368,Z3579⟩,⟨⟨(R u65 Z214 65),(R Z5498 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7287 u111 111),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2666,Z3881⟩,⟨⟨Z541,Z6118,Z541,Z541⟩,⟨(R u4 Z1833 4),(R Z7834 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u120 Z2902 120),(R Z4326 u91 91)⟩,⟨⟨(R u16 Z780 16),(R (R Z6530 u28 28) u64 64),(R u16 Z780 16),(R u16 Z780 16)⟩,Z2026,(R Z3232 u64 64),(R Z4759 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4977,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1161,(R (R Z6981 u24 24) u64 64),Z1161,Z1161⟩,Z2418,Z3684⟩,⟨⟨Z302,(R Z5569 u124 124),Z302,Z302⟩,⟨(R u30 Z1517 30),(R (R Z7396 u64 64) u111 111),(R u30 Z1517 30),(R u30 Z1517 30)⟩,(R u117 Z2738 117),(R Z4022 u78 78)⟩,⟨⟨Z599,Z6210,Z599,Z599⟩,(R u53 Z1874 53),(R u121 Z2934 121),Z4490⟩,⟨⟨Z908,Z6658,Z908,Z908⟩,(R u120 Z2072 120),Z3331,(R (R Z4781 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5056,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1235,(R Z7059 u31 31),Z1235,Z1235⟩,Z2494,Z3761⟩,⟨⟨(R u68 Z361 68),Z5846,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u65 Z1698 65),(R (R Z7653 u24 24) u31 31),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 (R u117 Z2780 117) 120),Z4096⟩,⟨⟨(R u16 Z656 16),(R Z6354 u24 24),(R u16 Z656 16),(R u16 Z656 16)⟩,Z1942,(R u121 (R u106 Z2982 106) 121),Z4649⟩,⟨⟨(R Z969 u91 91),(R Z6737 u28 28),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2193,Z3385,(R (R Z4806 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5266,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1338,(R Z7177 u28 28),Z1338,Z1338⟩,Z2585,Z3839⟩,⟨⟨(R u65 Z427 65),(R Z6026 u64 64),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1790,(R Z7718 u28 28),Z1790,Z1790⟩,(R u120 (R u117 Z2833 117) 120),Z4186⟩,⟨⟨(R u16 Z714 16),(R (R Z6450 u24 24) u28 28),(R u16 Z714 16),(R u16 Z714 16)⟩,Z1975,(R Z3073 u64 64),(R Z4726 u124 124)⟩,⟨⟨(R u53 Z1027 53),(R (R Z6820 u24 24) u31 31),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R Z2264 u42 42),Z3445,(R Z4857 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4935,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,(R Z6905 u24 24),Z1118,Z1118⟩,(R u109 Z2376 109),Z3613⟩,⟨⟨Z228,(R (R Z5507 u91 91) u124 124),Z228,Z228⟩,⟨(R Z1499 u125 125),(R Z7320 u24 24),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2680,Z3950⟩,⟨⟨(R u4 Z548 4),Z6142,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1838 4),(R (R Z7841 u64 64) u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u120 Z2906 120),(R (R Z4358 u91 91) u124 124)⟩,⟨⟨(R u65 Z849 65),Z6606,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2030,Z3244,(R (R Z4765 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5005,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1176,(R (R Z7006 u31 31) u111 111),Z1176,Z1176⟩,(R Z2423 u45 45),Z3696⟩,⟨⟨Z328,(R Z5584 u124 124),Z328,Z328⟩,⟨Z1593,(R Z7516 u28 28),Z1593,Z1593⟩,(R u117 Z2744 117),(R (R Z4038 u78 78) u124 124)⟩,⟨⟨(R Z623 u45 45),Z6226,(R Z623 u45 45),(R Z623 u45 45)⟩,(R u117 Z1907 117),(R (R u121 (R Z2945 u105 105) 121) u125 125),Z4517⟩,⟨⟨Z915,(R Z6678 u111 111),Z915,Z915⟩,(R u106 Z2173 106),Z3352,(R Z4785 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5108,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1270 121),(R (R Z7117 u24 24) u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2503 u80 80) u111 111),Z3780⟩,⟨⟨(R u68 Z373 68),Z5962,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1735,(R (R Z7658 u24 24) u31 31),Z1735,Z1735⟩,(R u117 Z2784 117),Z4116⟩,⟨⟨(R u16 Z665 16),Z6386,(R u16 Z665 16),(R u16 Z665 16)⟩,Z1954,(R u57 Z3002 57),Z4668⟩,⟨⟨(R u4 Z986 4),(R Z6747 u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2207,Z3413,(R Z4814 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5325 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z7187 u64 64),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,Z2609,Z3860⟩,⟨⟨Z461,Z6046,Z461,Z461⟩,⟨Z1808,(R (R Z7726 u28 28) u64 64),Z1808,Z1808⟩,(R u117 Z2843 117),Z4258⟩,⟨⟨Z743,(R Z6486 u24 24),Z743,Z743⟩,Z1982,(R (R Z3077 u28 28) u64 64),(R Z4734 u78 78)⟩,⟨⟨(R u117 Z1058 117),(R (R Z6838 u28 28) u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u106 Z2279 106),Z3471,(R Z4875 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4950,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1126 u94 94),(R Z6914 u111 111),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u106 Z2385 106),Z3637⟩,⟨⟨Z254,Z5533,Z254,Z254⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z7348 u28 28),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,(R u120 Z2698 120),(R Z3980 u78 78)⟩,⟨⟨(R u4 Z561 4),(R Z6158 u111 111),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1854 68),(R (R Z7850 u64 64) u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u120 Z2910 120),Z4374⟩,⟨⟨Z885,(R Z6626 u64 64),Z885,Z885⟩,Z2052,(R (R Z3260 u111 111) u125 125),(R (R Z4769 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5037,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1180,(R Z7024 u111 111),Z1180,Z1180⟩,(R u16 Z2461 16),Z3727⟩,⟨⟨Z333,Z5718,Z333,Z333⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z7587 u28 28) u64 64),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u117 Z2751 117),(R Z4048 u78 78)⟩,⟨⟨(R u109 Z640 109),(R Z6251 u28 28),(R u109 Z640 109),(R u109 Z640 109)⟩,(R u117 (R u109 Z1914 109) 117),(R u57 Z2950 57),Z4548⟩,⟨⟨Z940,Z6694,Z940,Z940⟩,(R u106 Z2178 106),Z3372,(R Z4792 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5175 u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1288,(R (R Z7125 u28 28) u111 111),Z1288,Z1288⟩,(R u121 (R u117 Z2538 117) 121),Z3789⟩,⟨⟨(R u1 Z392 1),(R Z5986 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u106 Z1749 106),(R (R Z7677 u24 24) u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u117 Z2789 117),Z4134⟩,⟨⟨(R u30 Z669 30),(R Z6406 u28 28),(R u30 Z669 30),(R u30 Z669 30)⟩,Z1965,(R u57 Z3012 57),Z4686⟩,⟨⟨(R u68 Z1006 68),(R Z6768 u28 28),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2225,Z3420,(R Z4820 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5401,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z7237 u24 24) u64 64),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,Z2634,Z3868⟩,⟨⟨(R u106 Z482 106),Z6078,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1816,(R (R Z7791 u31 31) u111 111),Z1816,Z1816⟩,(R u117 Z2847 117),Z4278⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z6498 u28 28) u31 31),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,Z1998,(R u57 (R u53 Z3123 53) 57),(R Z4742 u78 78)⟩,⟨⟨(R u117 Z1067 117),(R Z6860 u111 111),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),Z3491,(R Z4887 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4968,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,(R Z6923 u31 31),Z1141,Z1141⟩,Z2408,Z3647⟩,⟨⟨(R Z279 u78 78),Z5553,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R (R Z7352 u28 28) u64 64),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,(R u53 Z2721 53),(R Z3988 u78 78)⟩,⟨⟨(R u68 Z581 68),Z6182,(R u68 Z581 68),(R u68 Z581 68)⟩,(R u68 Z1862 68),(R u57 Z2918 57),Z4418⟩,⟨⟨Z895,(R Z6642 u111 111),Z895,Z895⟩,Z2058,Z3293,(R Z4775 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5045,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u120 Z1218 120),(R (R Z7035 u64 64) u111 111),(R u120 Z1218 120),(R u120 Z1218 120)⟩,(R u16 Z2472 16),Z3749⟩,⟨⟨(R u4 Z341 4),Z5838,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z7639 u24 24) u28 28),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u53 Z2760 53),Z4074⟩,⟨⟨(R Z646 u78 78),Z6274,(R Z646 u78 78),(R Z646 u78 78)⟩,Z1935,(R u121 (R u106 Z2978 106) 121),Z4600⟩,⟨⟨(R Z964 u91 91),Z6714,(R Z964 u91 91),(R Z964 u91 91)⟩,(R u106 (R Z2185 u105 105) 106),Z3378,(R Z4797 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5220 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1328,(R Z7166 u64 64),Z1328,Z1328⟩,Z2560,Z3806⟩,⟨⟨(R u65 Z415 65),Z6010,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1765,(R (R Z7687 u24 24) u64 64),Z1765,Z1765⟩,(R u53 Z2819 53),Z4162⟩,⟨⟨(R u16 Z707 16),Z6426,(R u16 Z707 16),(R u16 Z707 16)⟩,Z1971,(R u121 Z3036 121),Z4706⟩,⟨⟨(R u68 Z1013 68),(R Z6795 u28 28),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2239 u105 105),Z3427,(R Z4825 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5429 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1447,(R (R Z7262 u31 31) u111 111),Z1447,Z1447⟩,Z2660,Z3876⟩,⟨⟨Z515,Z6094,Z515,Z515⟩,⟨(R u4 Z1825 4),(R Z7822 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u120 Z2895 120),(R Z4302 u124 124)⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R Z6514 u28 28),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,Z2007,(R (R Z3206 u94 94) u125 125),(R Z4751 u78 78)⟩,⟨⟨(R u30 Z1084 30),(R Z6878 u111 111),(R u30 Z1084 30),(R u30 Z1084 30)⟩,(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),Z3543,(R Z4893 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4903 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,Z6885,Z1108,Z1108⟩,(R Z2372 u45 45),Z3591⟩,⟨⟨(R u65 Z218 65),(R Z5501 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7289 u64 64),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2668,Z3882⟩,⟨⟨(R Z543 u91 91),(R Z6122 u24 24),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u4 Z1834 4),(R Z7836 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u120 Z2903 120),(R Z4342 u91 91)⟩,⟨⟨(R u1 Z814 1),(R Z6570 u31 31),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2027 u111 111),(R (R Z3233 u31 31) u64 64),(R Z4761 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4993,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1163,(R (R Z6983 u28 28) u31 31),Z1163,Z1163⟩,Z2419,Z3690⟩,⟨⟨Z303,Z5570,Z303,Z303⟩,⟨(R u30 Z1518 30),(R Z7490 u28 28),(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R u117 Z2740 117),(R Z4023 u78 78)⟩,⟨⟨Z620,Z6214,Z620,Z620⟩,(R u117 Z1900 117),(R u121 Z2936 121),(R Z4502 u124 124)⟩,⟨⟨Z911,(R Z6662 u111 111),Z911,Z911⟩,(R u120 Z2073 120),Z3337,(R Z4782 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5086,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 Z1239 57),(R Z7065 u111 111),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2497,Z3762⟩,⟨⟨(R u68 Z366 68),(R Z5851 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1706 u105 105),(R (R Z7654 u24 24) u31 31),(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R u120 (R u117 Z2781 117) 120),Z4098⟩,⟨⟨(R u30 Z658 30),(R Z6358 u28 28),(R u30 Z658 30),(R u30 Z658 30)⟩,Z1945,Z2999,Z4650⟩,⟨⟨Z970,(R Z6739 u31 31),Z970,Z970⟩,Z2194,Z3386,(R (R (R Z4810 u78 78) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5283,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1339 u94 94),(R Z7179 u31 31),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2602,Z3854⟩,⟨⟨(R u65 Z430 65),Z6030,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1802,(R (R Z7720 u28 28) u111 111),Z1802,Z1802⟩,(R u120 (R u117 Z2834 117) 120),Z4246⟩,⟨⟨Z720,(R Z6462 u24 24),Z720,Z720⟩,Z1976,(R (R Z3074 u28 28) u64 64),Z4730⟩,⟨⟨(R u53 Z1038 53),(R Z6825 u24 24),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z2268 u42 42),Z3446,(R Z4858 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4938,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1123 u94 94),(R Z6906 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u109 Z2377 109),Z3620⟩,⟨⟨Z248,(R Z5508 u91 91),Z248,Z248⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R Z7342 u24 24) u64 64),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,Z2681,Z3954⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z6146,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u68 Z1848 68),(R Z7843 u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u120 Z2907 120),(R Z4362 u91 91)⟩,⟨⟨Z859,Z6610,Z859,Z859⟩,Z2032,Z3246,(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5010,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1177,(R (R Z7008 u31 31) u64 64),Z1177,Z1177⟩,Z2454,Z3721⟩,⟨⟨Z329,Z5586,Z329,Z329⟩,⟨Z1594,(R (R Z7577 u24 24) u64 64),Z1594,Z1594⟩,(R u117 Z2745 117),(R Z4042 u78 78)⟩,⟨⟨Z637,Z6242,Z637,Z637⟩,(R u117 Z1909 117),Z2946,Z4526⟩,⟨⟨Z917,Z6682,Z917,Z917⟩,(R u106 Z2174 106),Z3353,(R Z4787 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5109,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1271 121),(R (R Z7119 u28 28) u31 31),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2504 u80 80) u111 111),Z3784⟩,⟨⟨(R u68 Z379 68),Z5974,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1736 u42 42),(R (R (R Z7659 u24 24) u31 31) u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u117 Z2785 117),Z4118⟩,⟨⟨(R u30 (R u16 Z666 16) 30),Z6394,(R u30 (R u16 Z666 16) 30),(R u30 (R u16 Z666 16) 30)⟩,Z1959,(R u57 Z3003 57),Z4670⟩,⟨⟨(R u68 Z999 68),Z6760,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2210,Z3415,(R Z4815 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z5326 u91 91),Z175,Z175⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z7227 u24 24) u28 28),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,Z2610,Z3861⟩,⟨⟨(R Z462 u42 42),Z6050,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1813,(R (R Z7729 u28 28) u64 64),Z1813,Z1813⟩,(R u117 Z2844 117),Z4266⟩,⟨⟨Z745,(R (R Z6489 u24 24) u64 64),Z745,Z745⟩,Z1984,(R (R Z3078 u28 28) u64 64),(R Z4735 u78 78)⟩,⟨⟨(R u117 Z1059 117),(R Z6852 u31 31),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u106 Z2281 106),Z3472,(R Z4883 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4952 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1127 u94 94),Z6915,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u106 Z2386 106),Z3639⟩,⟨⟨(R Z275 u78 78),(R Z5539 u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u30 Z1509 30),(R Z7349 u28 28),(R u30 Z1509 30),(R u30 Z1509 30)⟩,(R u120 Z2699 120),(R Z3982 u78 78)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z6162,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,(R u68 Z1857 68),(R u120 Z2911 120),Z4378⟩,⟨⟨Z887,Z6630,Z887,Z887⟩,(R Z2054 u56 56),(R (R Z3261 u111 111) u125 125),(R Z4770 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5039 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1181,(R Z7026 u64 64),Z1181,Z1181⟩,(R u16 Z2463 16),Z3729⟩,⟨⟨Z334,Z5723,Z334,Z334⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z7615 u111 111),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R (R u117 Z2752 117) u125 125),Z4050⟩,⟨⟨(R u109 Z641 109),Z6262,(R u109 Z641 109),(R u109 Z641 109)⟩,(R u117 (R u109 Z1917 109) 117),(R u57 Z2951 57),Z4550⟩,⟨⟨Z944,(R Z6702 u111 111),Z944,Z944⟩,(R u106 Z2180 106),Z3373,(R Z4793 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5176,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u30 Z1305 30),(R (R Z7127 u28 28) u64 64),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u121 (R u117 Z2544 117) 121),Z3792⟩,⟨⟨(R u1 Z398 1),Z5998,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u106 Z1752 106),(R (R Z7681 u24 24) u64 64),(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2806,Z4142⟩,⟨⟨(R u30 Z672 30),(R Z6414 u31 31),(R u30 Z672 30),(R u30 Z672 30)⟩,Z1966,(R u57 Z3013 57),Z4688⟩,⟨⟨(R u68 Z1008 68),(R Z6770 u31 31),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R (R Z2236 u105 105) u111 111),Z3422,(R Z4821 u78 78)⟩⟩,⟨⟨⟨(R u1 Z187 1),Z5417,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z7239 u28 28) u31 31),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,Z2635,Z3873⟩,⟨⟨(R Z487 u78 78),Z6086,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1817,(R (R (R Z7795 u31 31) u64 64) u111 111),Z1817,Z1817⟩,(R u117 Z2848 117),Z4286⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R Z6502 u28 28),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,Z2001,Z3158,(R Z4744 u78 78)⟩,⟨⟨(R u117 Z1069 117),(R Z6862 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),Z3493,(R Z4888 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4970,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1151 u24 24) u31 31),(R Z6929 u111 111),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,Z2409,Z3651⟩,⟨⟨(R Z280 u78 78),(R Z5556 u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R (R Z7367 u31 31) u111 111),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,(R u53 Z2729 53),(R Z3994 u78 78)⟩,⟨⟨(R u68 Z586 68),(R Z6190 u28 28),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u68 Z1863 68),(R u57 Z2929 57),Z4470⟩,⟨⟨Z897,Z6646,Z897,Z897⟩,(R u120 Z2059 120),(R u120 Z3298 120),(R Z4777 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5049,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u120 Z1221 120),Z7049,(R u120 Z1221 120),(R u120 Z1221 120)⟩,(R Z2475 u64 64),Z3754⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z5841,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1659,(R (R (R Z7640 u24 24) u28 28) u111 111),Z1659,Z1659⟩,(R u53 Z2761 53),Z4078⟩,⟨⟨(R u16 Z653 16),Z6278,(R u16 Z653 16),(R u16 Z653 16)⟩,Z1937,(R u121 Z2979 121),Z4604⟩,⟨⟨Z966,(R Z6728 u111 111),Z966,Z966⟩,(R u106 (R Z2186 u105 105) 106),Z3380,(R Z4798 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5228,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1335 u94 94),(R Z7167 u111 111),(R Z1335 u94 94),(R Z1335 u94 94)⟩,Z2576,Z3823⟩,⟨⟨(R u65 Z418 65),Z6014,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1782,(R (R (R Z7702 u28 28) u31 31) u111 111),Z1782,Z1782⟩,(R u53 Z2820 53),Z4170⟩,⟨⟨(R u16 Z709 16),Z6430,(R u16 Z709 16),(R u16 Z709 16)⟩,Z1972,(R u121 Z3037 121),Z4708⟩,⟨⟨(R u68 Z1015 68),Z6801,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R (R Z2241 u105 105) u111 111),Z3430,(R Z4840 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5479 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1473 u31 31),(R (R Z7264 u31 31) u64 64),(R Z1473 u31 31),(R Z1473 u31 31)⟩,Z2661,Z3877⟩,⟨⟨Z518,Z6102,Z518,Z518⟩,⟨(R u4 Z1827 4),(R Z7829 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u120 Z2899 120),Z4306⟩,⟨⟨(R u16 Z762 16),(R Z6518 u28 28),(R u16 Z762 16),(R u16 Z762 16)⟩,Z2010,(R (R Z3207 u94 94) u125 125),(R Z4752 u78 78)⟩,⟨⟨(R u30 Z1093 30),(R Z6880 u64 64),(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2348,Z3572,(R Z4896 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19090 ok19090)
