import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s29922 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12080685108) (lf 90117) (lf 90117)) (node (lf 3959791659) (lf 14630764634) (lf 3959791659) (lf 3959791659)) (node (lf 13758980235) (lf 1022421579353014298) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 990893083158052886) (lf 7584194661) (lf 7584194661))) (node (node (lf 1646737) (lf 918829990421299246) (lf 1646737) (lf 1646737)) (node (lf 62125695688721) (lf 837765196658720814) (lf 62125695688721) (lf 62125695688721)) (node (lf 6107586627) (lf 882808887701962812) (lf 6107586627) (lf 6107586627)) (node (lf 16443547829) (lf 990906279042613296) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161240211) (lf 981902375437156438) (lf 14161240211) (lf 14161240211)) (node (lf 11511025036863824265240) (lf 102263037886522) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691760790363645214744) (lf 6051198665889813790732) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3162391)) (node (node (lf 794649) (lf 11677958190) (lf 794649) (lf 794649)) (node (lf 14161584323) (lf 1130488178395004942) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132901) (lf 990895281644470286) (lf 130307766132901) (lf 130307766132901)) (lf 3391835))) (node (node (node (lf 1597573) (lf 14630838362) (lf 1597573) (lf 1597573)) (node (lf 33538124849165) (lf 783720896786710572) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323589) (lf 1022420480512458788) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584210991) (lf 990906277297782806) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476885643) (lf 98962489376775) (lf 11476885643) (lf 11476885643)) (node (lf 3691421747) (lf 7896044232040197341236) (lf 3691421747) (lf 3691421747)) (node (lf 121510330785941) (lf 1044938474623098940) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577667257) (lf 8191210156016643063868) (lf 16577667257) (lf 16577667257))) (node (node (lf 5838921751) (lf 126452763508832) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648923) (lf 1026938369496318038) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610379350227) (lf 990888684440387596) (lf 122610379350227) (lf 122610379350227)) (lf 3457327)) (node (node (lf 88255274414891845003001860) (lf 14227767350) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 1022407285298987028) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805189808295) (lf 8191029990041315360788) (lf 135805189808295) (lf 135805189808295)) (lf 3457383))) (node (node (node (lf 1155205) (lf 1089660) (lf 1155205) (lf 1155205)) (node (lf 130303739076749) (lf 837764097012875308) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730823) (lf 1022424878693253158) (lf 16040730823) (lf 16040730823)) (node (lf 974899) (lf 990906277566218266) (lf 974899) (lf 974899))) (node (node (lf 11745239183) (lf 7516635143) (lf 11745239183) (lf 11745239183)) (node (lf 33538661720085) (lf 98964503232564) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 1022439174357893188) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756268) (lf 7674737355146901635140) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 729113) (lf 125353386295396) (lf 729113) (lf 729113)) (node (lf 1423205656064114732) (lf 125352647983204) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1826911) (lf 990873291411587086) (lf 1826911) (lf 1826911)) (lf 3440955)) (node (node (lf 88859811084653856798556166) (lf 12483166266) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430052551) (lf 1044959918052671508) (lf 14430052551) (lf 14430052551)) (node (lf 15638257865) (lf 990899680093700116) (lf 15638257865) (lf 15638257865)) (lf 3391859))) (node (node (node (lf 335889) (lf 981879285692973100) (lf 335889) (lf 335889)) (node (lf 97318524510375) (lf 6862999539014284247086) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071978770662473870) (lf 1022439173015715888) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1859795) (lf 8560081975002093977638) (lf 1859795) (lf 1859795))) (node (node (lf 14026940559) (lf 981896877879017548) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 125351842578486) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631447) (lf 1044959922079203408) (lf 122609976631447) (lf 122609976631447)) (lf 3211529)) (node (node (lf 119859250946186) (lf 11543511084) (lf 119859250946186) (lf 119859250946186)) (node (lf 8523341879) (lf 846753702403866636) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457315920) (lf 6936669404126758780942) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260743)) (node (node (lf 7046766629) (lf 126458065109076) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 1130517865746268182) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 6494001593950499291158) (lf 1958125) (lf 1958125)) (lf 3359103)))) (node (node (node (node (lf 155655) (lf 1105974) (lf 155655) (lf 155655)) (node (lf 11745468587) (lf 1015904) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 1022431474957811738) (lf 14698504387) (lf 14698504387)) (node (lf 8389501029) (lf 990895282181341206) (lf 8389501029) (lf 8389501029))) (node (node (lf 7379454317793767374980) (lf 95666437881902) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91882494582086001678942224) (lf 1026916379263762478) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916691) (lf 1022425979681292348) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 999920075367235632) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182981044251920580612) (lf 1026938371710943318) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515701) (lf 102262903799866) (lf 1515701) (lf 1515701)) (node (lf 14564384969) (lf 6124994649384040972300) (lf 14564384969) (lf 14564384969)) (lf 3244321)) (node (node (lf 2617548835) (lf 112162266251316) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 1022418280012775438) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229124) (lf 990896381156114446) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3318163))) (node (node (node (lf 1597575) (lf 1106016) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 783720901618548780) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 1022431475628900388) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958119) (lf 1044956069896192022) (lf 1958119) (lf 1958119))) (node (node (lf 9887797105876965343236) (lf 98964972896308) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550840499) (lf 954862083492184116) (lf 12550840499) (lf 12550840499)) (node (lf 119311307415701) (lf 1022431477373730878) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443580633) (lf 8191291220809935880252) (lf 16443580633) (lf 16443580633))) (node (node (lf 963853893275631750) (lf 7516979207) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 102816351084699) (lf 117656200904790) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066955) (lf 7674728317161321299980) (lf 122610245066955) (lf 122610245066955)) (lf 3309873)) (node (node (lf 125906229436579) (lf 15301640246) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 846758100450377748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 6789194534027151147028) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3228009))) (node (node (node (lf 1105927) (lf 1089662) (lf 1105927) (lf 1105927)) (node (lf 8707655931444491223180) (lf 954857686519414828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730767) (lf 124809335062566) (lf 16040730767) (lf 16040730767)) (node (lf 2023669) (lf 990888686051000356) (lf 2023669) (lf 2023669))) (node (node (lf 1140973581) (lf 8456159239) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740197) (lf 112158508154934) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 1130517868967493702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675347516) (lf 8560262135479863541828) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563877015) (lf 8456634373) (lf 14563877015) (lf 14563877015)) (node (lf 103916399665325) (lf 126452293927014) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701911) (lf 6124994650483552600078) (lf 69825498701911) (lf 69825498701911)) (lf 3195197)) (node (node (lf 783718705347707014) (lf 117661435084876) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15503909063) (lf 1022408384944848918) (lf 15503909063) (lf 15503909063)) (node (lf 1049465172316979368) (lf 999920073488187412) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3277173))) (node (node (node (lf 598057) (lf 1026915279751708679) (lf 598057) (lf 598057)) (node (lf 96218744414351) (lf 8486313017503677579310) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192777) (lf 1130506872911527992) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007157) (lf 8191201136722760400934) (lf 2007157) (lf 2007157))) (node (node (lf 936845489248256140) (lf 1035940073541779532) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9002857885867424645268) (lf 8456634422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 1130525566756962392) (lf 135804116066455) (lf 135804116066455)) (lf 3326217)) (node (node (lf 221199) (lf 11543740460) (lf 221199) (lf 221199)) (node (lf 1564861) (lf 1022424876948422668) (lf 1564861) (lf 1564861)) (node (lf 811075) (lf 8191048001141289992206) (lf 811075) (lf 811075)) (lf 3244369)) (node (node (lf 11342766245) (lf 119861129461846) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 1022439171270885398) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 7305658333195195957270) (lf 1941675) (lf 1941675)) (lf 3473791)))) (node (node (node (node (lf 286731) (lf 12483354682) (lf 286731) (lf 286731)) (node (lf 12550791339) (lf 15301836900) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921869) (lf 138003474497562) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389500973) (lf 7969849206241004863510) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812062219) (lf 95665967710213) (lf 1812062219) (lf 1812062219)) (node (lf 11879702701) (lf 1026916381008625710) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 972880880249536572) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 990899682509619256) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136316053) (lf 117656804786262) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515673) (lf 112158508449868) (lf 1515673) (lf 1515673)) (node (lf 977398781112287384) (lf 8191029985643268849676) (lf 977398781112287384) (lf 977398781112287384)) (lf 3260709)) (node (node (lf 11476983971) (lf 12080382004) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 1022424877082640398) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 990906276760911886) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490145))) (node (node (node (lf 1335443) (lf 15301927012) (lf 1335443) (lf 1335443)) (node (lf 103915460059277) (lf 810742499382820908) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117504253868195217548) (lf 1022439172210409508) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510992464) (lf 7969822186842263846938) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 112711552835723) (lf 112159112134710) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550824083) (lf 1026919677798645812) (lf 12550824083) (lf 12550824083)) (node (lf 134705007206549) (lf 1022439173955239998) (lf 134705007206549) (lf 134705007206549)) (node (lf 15638143161) (lf 1044956072446328892) (lf 15638143161) (lf 15638143161))) (node (node (lf 1677910037) (lf 8926511200) (lf 1677910037) (lf 1677910037)) (node (lf 9224218816401005428890) (lf 125352647884896) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675162) (lf 8191291194421656813580) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522871)) (node (node (lf 6641602578041397330052) (lf 1032246) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 1022424877485293588) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 7674674278363839266836) (lf 57731273498665) (lf 57731273498665)) (lf 3457387))) (node (node (node (lf 581639) (lf 810742499852582956) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 963864886713696300) (lf 1433647) (lf 1433647)) (node (lf 14966907023) (lf 1022420481317765168) (lf 14966907023) (lf 14966907023)) (node (lf 2007219) (lf 990893084097576996) (lf 2007219) (lf 2007219))) (node (node (lf 139277) (lf 102261024309255) (lf 139277) (lf 139277)) (node (lf 99517816152213) (lf 116556688949302) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110882003) (lf 1130525565549002822) (lf 122610110882003) (lf 122610110882003)) (node (lf 14093884496544365527102) (lf 990910679236673616) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 972878684850667668) (lf 95669054717996) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 34638576148527) (lf 1022395190134030348) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376087639) (lf 7231799294908138962958) (lf 6376087639) (lf 6376087639)) (lf 3178821)) (node (node (lf 1035923583015338118) (lf 126457528238156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416071) (lf 1022418280549646358) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 6936669408524805292054) (lf 892971) (lf 892971)) (lf 3219847))) (node (node (node (lf 1384583) (lf 94565516541959) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651750) (lf 918829986595913774) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716473473078722576) (lf 1022431476971077688) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7852564565) (lf 999920074696146982) (lf 7852564565) (lf 7852564565))) (node (node (lf 10134659219) (lf 963886877550231636) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 8412670162993851039802) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 127558584336488) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293453)) (node (node (lf 516119) (lf 102266258800686) (lf 516119) (lf 516119)) (node (lf 12685090993) (lf 124809334849548) (lf 12685090993) (lf 12685090993)) (node (lf 1859779) (lf 7674638246268285353998) (lf 1859779) (lf 1859779)) (lf 3490135)) (node (node (lf 11879653541) (lf 14362214486) (lf 11879653541) (lf 11879653541)) (node (lf 14564335817) (lf 1022408385213284378) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 8191102048734865047574) (lf 1958059) (lf 1958059)) (lf 11543814188)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14228185172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 15436071014) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 1022408385884373028) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307430383788) (lf 8191237156723686408214) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 13624254603) (lf 98964972421172) (lf 13624254603) (lf 13624254603)) (node (lf 11879686313) (lf 95665968250926) (lf 11879686313) (lf 11879686313)) (node (lf 12544308436063486623812) (lf 124809335242812) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023657) (lf 8191291218610912624696) (lf 2023657) (lf 2023657))) (node (node (lf 954862087049461892) (lf 1035947769988956250) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124558541550600218) (lf 116556689178708) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696389844703002698) (lf 7305649320498383061004) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3309863)) (node (node (lf 55528357437477) (lf 12080611380) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747289283) (lf 124809334865934) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798886) (lf 8560289127390813863950) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424613))) (node (node (node (lf 106501) (lf 1089648) (lf 106501) (lf 106501)) (node (lf 103915728511117) (lf 7822257251347178405932) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898083468) (lf 846767996055027750) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958563) (lf 8191201130125690634266) (lf 958563) (lf 958563))) (node (node (lf 918828891447050372) (lf 8926265398) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 29140480991253) (lf 98964503003188) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406036) (lf 1022431477776384068) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007707) (lf 8191291221909447508030) (lf 1007707) (lf 1007707))) (node (node (lf 204821) (lf 125351842578439) (lf 204821) (lf 204821)) (node (lf 68723570860085) (lf 8322416736) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510733455565) (lf 5534689832924518449166) (lf 121510733455565) (lf 121510733455565)) (lf 3277113)) (node (node (lf 8412526040113757855876) (lf 119859250413626) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821732469624815622) (lf 1022435872601735188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227497) (lf 7010609506107596963860) (lf 62129454227497) (lf 62129454227497)) (lf 3441009))) (node (node (node (lf 1630343) (lf 918828890909671468) (lf 1630343) (lf 1630343)) (node (lf 61026184060967) (lf 1035922480751755308) (lf 61026184060967) (lf 61026184060967)) (node (lf 999913480043151502) (lf 1022431476434206768) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2023603) (lf 8191210142822503530532) (lf 2023603) (lf 2023603))) (node (node (lf 663569) (lf 102263507894330) (lf 663569) (lf 663569)) (node (lf 134702591025317) (lf 125351037239350) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 124809335406672) (lf 122610110881943) (lf 122610110881943)) (node (lf 3514795) (lf 999920078051590232) (lf 3514795) (lf 3514795))) (node (node (lf 120409073868939) (lf 112161729380396) (lf 120409073868939) (lf 120409073868939)) (node (lf 69823216705583) (lf 1022407284762116108) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967062742) (lf 990874390923231246) (lf 14967062742) (lf 14967062742)) (lf 3342661)) (node (node (lf 3825541159) (lf 117661971955796) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 1022421579084578838) (lf 5973286981) (lf 5973286981)) (node (lf 811083) (lf 990876590483390486) (lf 811083) (lf 811083)) (lf 3441021))) (node (node (node (lf 1384581) (lf 810743599364210734) (lf 1384581) (lf 1384581)) (node (lf 8781505959233624260750) (lf 837765194645454894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1130525564609478712) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 990895283926171696) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 1035944471588290644) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730988573316399126) (lf 8412679170193105797178) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 6493893502061884063756) (lf 53332287348821) (lf 53332287348821)) (lf 3227925)) (node (node (lf 778303) (lf 119858445107246) (lf 778303) (lf 778303)) (node (lf 104466222612656) (lf 1044959917515800588) (lf 104466222612656) (lf 104466222612656)) (node (lf 107598678076773038304280644) (lf 990893082621181966) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277145)) (node (node (lf 15637815465) (lf 125358956118106) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 1130504671874973722) (lf 6107537483) (lf 6107537483)) (node (lf 2056363) (lf 990888685111476246) (lf 2056363) (lf 2056363)) (lf 11678031918))))) (node (node (node (node (node (lf 286725) (lf 12080021511) (lf 286725) (lf 286725)) (node (lf 3020251147) (lf 15301640288) (lf 3020251147) (lf 3020251147)) (node (lf 1663171) (lf 1130507970409906202) (lf 1663171) (lf 1663171)) (node (lf 8389533805) (lf 8191183113528157863958) (lf 8389533805) (lf 8389533805))) (node (node (lf 1384601) (lf 954858787440328750) (lf 1384601) (lf 1384601)) (node (lf 62125695672361) (lf 8412634127599762243630) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430150867) (lf 1022424880169648188) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 8191291214212866113584) (lf 16443416757) (lf 16443416757))) (node (node (lf 7748434236364146507923) (lf 117654187327493) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405154423445192728) (lf 1026922977138868282) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 12691792317210438467608) (lf 7231790286609372577804) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3211543)) (node (node (lf 794641) (lf 11677974574) (lf 794641) (lf 794641)) (node (lf 14161600707) (lf 1022407284896333838) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 8191201123528620867598) (lf 128108474179749) (lf 128108474179749)) (lf 3440987))) (node (node (node (lf 1138823) (lf 786437) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 6862972516317008347180) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 1022421580024102948) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 8191291199919214952470) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624369291) (lf 1026919680013271092) (lf 13624369291) (lf 13624369291)) (node (lf 3959857203) (lf 837768493180338228) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 1044959920737026108) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007273) (lf 990900782289698876) (lf 2007273) (lf 2007273))) (node (node (lf 84023517546404981246148614) (lf 126450683084807) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916399583387) (lf 117656200675414) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610379350219) (lf 8191147079233580695564) (lf 122610379350219) (lf 122610379350219)) (lf 3522863)) (node (node (lf 95119098552483) (lf 14362001462) (lf 95119098552483) (lf 95119098552483)) (node (lf 125908377215173) (lf 1022408384810631188) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266394310) (lf 7010501419716539875348) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539303))) (node (node (node (lf 1220741) (lf 1015815) (lf 1220741) (lf 1220741)) (node (lf 130304812884109) (lf 837764097147093036) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027382927) (lf 1022425978204897318) (lf 14027382927) (lf 14027382927)) (node (lf 811091) (lf 999920073890840602) (lf 811091) (lf 811091))) (node (node (lf 11745222795) (lf 8926494774) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337380) (lf 954865381221548086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587207) (lf 1130525565414785092) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020088513050675347516) (lf 7969930296323065118788) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5973155865) (lf 126452897906790) (lf 5973155865) (lf 5973155865)) (node (lf 1423205656064065580) (lf 125352782200932) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 53332690034775) (lf 8191020979543525720078) (lf 53332690034775) (lf 53332690034775)) (lf 3473723)) (node (node (lf 88859811120682653817520134) (lf 12483264570) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503794375) (lf 1022401787874983958) (lf 15503794375) (lf 15503794375)) (node (lf 15638257833) (lf 8191237155624174780436) (lf 15638257833) (lf 15638257833)) (lf 3424627))) (node (node (node (lf 598033) (lf 94566926254124) (lf 598033) (lf 598033)) (node (lf 105015240155303) (lf 7527082325669036064814) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 1044959919931719728) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 990893084231794726) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 112159112298572) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 125352782102582) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 124809335472216) (lf 118211661586583) (lf 118211661586583)) (lf 3227913)) (node (node (lf 981886983751221386) (lf 125355869110316) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8523341871) (lf 1022420478901846028) (lf 8523341871) (lf 8523341871)) (node (lf 1859683) (lf 7010456380421731205134) (lf 1859683) (lf 1859683)) (lf 3293511)) (node (node (lf 3825606697) (lf 14227996756) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 1022435872735952918) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 6789149499130388987926) (lf 1941731) (lf 1941731)) (lf 3383707)))) (node (node (node (node (lf 286727) (lf 12482723845) (lf 286727) (lf 286727)) (node (lf 11611234467) (lf 1032288) (lf 11611234467) (lf 11611234467)) (node (lf 14698504331) (lf 1130517866014703642) (lf 14698504331) (lf 14698504331)) (node (lf 7315693645) (lf 8191201127926667378710) (lf 7315693645) (lf 7315693645))) (node (node (lf 1138699) (lf 95666572099630) (lf 1138699) (lf 1138699)) (node (lf 11216124826914795094032) (lf 95665028595758) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698602707) (lf 936852083230507068) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 7010609525898806263864) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182981059645284720644) (lf 1026938371845161046) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416622761) (lf 102263038017594) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 7010438364923710062604) (lf 14564384921) (lf 14564384921)) (lf 3178789)) (node (node (lf 11208532131) (lf 116560312827956) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 846754801915494414) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 8191210130727875624974) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375457))) (node (node (node (lf 1204363) (lf 15301640197) (lf 1204363) (lf 1204363)) (node (lf 103915728511147) (lf 810742494550982700) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306960629957) (lf 1022435873675477028) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 8560289131788860375062) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797121270329483268) (lf 98964502642693) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12148170915) (lf 8412670159695316156468) (lf 12148170915) (lf 12148170915)) (node (lf 134704738771093) (lf 1022435875420307518) (lf 134704738771093) (lf 134704738771093)) (node (lf 1908953) (lf 990910677894496316) (lf 1908953) (lf 1908953))) (node (node (lf 117657945956486) (lf 9060614240) (lf 117657945956486) (lf 117657945956486)) (node (lf 9224227824150620029098) (lf 119855223930970) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245066907) (lf 8191237151226128269324) (lf 122610245066907) (lf 122610245066907)) (lf 3326257)) (node (node (lf 99517413531813) (lf 15435874358) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 1022420479438716948) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 990888684977258516) (lf 1908841) (lf 1908841)) (lf 3309929))) (node (node (node (lf 122887) (lf 1032199) (lf 122887) (lf 122887)) (node (lf 8707709976289488486540) (lf 954857687458938924) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13624729743) (lf 1044959919260631078) (lf 13624729743) (lf 13624729743)) (node (lf 2056437) (lf 8560081973902582349860) (lf 2056437) (lf 2056437))) (node (node (lf 139279) (lf 918836587491065914) (lf 139279) (lf 139279)) (node (lf 101716973740181) (lf 112158642372662) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 1022435875957178438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902529118) (lf 7969930297422576746566) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416393365) (lf 8926511216) (lf 12416393365) (lf 12416393365)) (node (lf 12685058221) (lf 8456732784) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 6789077437138304417806) (lf 6510338135) (lf 6510338135)) (lf 3244349)) (node (node (lf 8486285992611741450374) (lf 119860458373196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 1130494776001740822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 8560289130689348747284) (lf 909421) (lf 909421)) (lf 3252619))) (node (node (node (lf 79791760605869320014184452) (lf 1035922481221517356) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015105904783) (lf 810743597954924590) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192721) (lf 1022421581366280248) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389566565) (lf 8191210143922015158310) (lf 8389566565) (lf 8389566565))) (node (node (lf 1204243) (lf 112157702848519) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 8456732726) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 1044959922616074328) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195149)) (node (node (lf 516123) (lf 11543756844) (lf 516123) (lf 516123)) (node (lf 12819308721) (lf 1022425976460066828) (lf 12819308721) (lf 12819308721)) (node (lf 811043) (lf 6936714440123032567822) (lf 811043) (lf 811043)) (lf 3342673)) (node (node (lf 11879653543) (lf 14362083414) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 1130525562327777302) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 7674593214670058078230) (lf 1958115) (lf 1958115)) (lf 3506559)))) (node (node (node (node (lf 548875) (lf 13690830855) (lf 548875) (lf 548875)) (node (lf 11745452171) (lf 15301853284) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 1022439171539320858) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 990896381692985366) (lf 15906676941) (lf 15906676941))) (node (node (lf 9597722763) (lf 95666438127662) (lf 9597722763) (lf 9597722763)) (node (lf 97318524526737) (lf 1035923579323858990) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698569875) (lf 1022435875286089788) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 8191237175415384080440) (lf 2023655) (lf 2023655))) (node (node (lf 810731505810817156) (lf 117656804884566) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1531963) (lf 116555749523540) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 990876589812301836) (lf 1794139) (lf 1794139)) (lf 3309861)) (node (node (lf 12013854883) (lf 125356405981236) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115943860034904068) (lf 1022425976594284558) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 8191327224318187470862) (lf 1892455) (lf 1892455)) (lf 3514795))) (node (node (node (lf 1597587) (lf 15435874309) (lf 1597587) (lf 1597587)) (node (lf 103915728511141) (lf 954857684640120876) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707800064226900869260) (lf 1044959919126413348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992432) (lf 990893083426488346) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 112711552868493) (lf 116557158711350) (lf 112711552868493) (lf 112711552868493)) (node (lf 837768498751226002) (lf 1035926877187604532) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 134704470204565) (lf 1130525565012131902) (lf 134704470204565) (lf 134704470204565)) (node (lf 1108019664322756792) (lf 8191246185913173721150) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 204823) (lf 1035953267547095140) (lf 204823) (lf 204823)) (node (lf 9224227823600260169882) (lf 125352782102624) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 990910674673270796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178809)) (node (node (lf 8412490009117514285188) (lf 112162668904506) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687899719) (lf 1022425976996937748) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 7969822183543728963604) (lf 62129454243913) (lf 62129454243913)) (lf 3285391))) (node (node (node (lf 1171591) (lf 810742494416699399) (lf 1171591) (lf 1171591)) (node (lf 26941189349415) (lf 94566322274348) (lf 26941189349415) (lf 26941189349415)) (node (lf 16040648847) (lf 1022421580829409328) (lf 16040648847) (lf 16040648847)) (node (lf 2056439) (lf 8560118002699601379364) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 1026922978548154426) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447589) (lf 1035945568885194806) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 1044959921408114758) (lf 119311441748119) (lf 119311441748119)) (node (lf 115457101795695841518534718) (lf 8560262142076933308496) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269787) (lf 98967589650476) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 1022398488668962828) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 7305586271203111387150) (lf 8523604059) (lf 8523604059)) (lf 3195205)) (node (node (lf 1384489) (lf 13691125836) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 1130504671606538262) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 7010456384819777716246) (lf 909411) (lf 909411)) (lf 3375485))) (node (node (node (lf 1646727) (lf 94566926483500) (lf 1646727) (lf 1646727)) (node (lf 8781442908838841073806) (lf 95663954509870) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 1022435875017654328) (lf 14027432137) (lf 14027432137)) (node (lf 7852564533) (lf 990893084902883376) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403094675) (lf 116557158809684) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 954865383100809274) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 1044959923018727518) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162383)) (node (node (lf 778263) (lf 112161863598126) (lf 778263) (lf 778263)) (node (lf 1548473) (lf 138003474382860) (lf 1548473) (lf 1548473)) (node (lf 1859747) (lf 7969786151448175050766) (lf 1859747) (lf 1859747)) (lf 3178841)) (node (node (lf 12416524453) (lf 14362312790) (lf 12416524453) (lf 12416524453)) (node (lf 15638077641) (lf 1022413882771505178) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 8560036930209727168534) (lf 1859787) (lf 1859787)) (lf 11543085063)))) (node (node (node (node (lf 1138821) (lf 14362001413) (lf 1138821) (lf 1138821)) (node (lf 33538393350181) (lf 1015920) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301387) (lf 1022413883442593828) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 7674737329858134196246) (lf 1957999) (lf 1957999))) (node (node (lf 10403045515) (lf 98965106638900) (lf 10403045515) (lf 10403045515)) (node (lf 11879686289) (lf 95665968349230) (lf 11879686289) (lf 11879686289)) (node (lf 12544308434414017740820) (lf 138003474776124) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023641) (lf 8191327247407931654200) (lf 2023641) (lf 2023641))) (node (node (lf 954862087250813060) (lf 119855828140122) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 94905178115550791936065562) (lf 116556689277012) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696389844703002650) (lf 990883186882166796) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3326247)) (node (node (lf 55528894341157) (lf 12080627764) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 1022439170734014478) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563297027211302) (lf 5682272796012252938260) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457381))) (node (node (node (lf 172037) (lf 917511) (lf 172037) (lf 172037)) (node (lf 130304812916909) (lf 7896044227642150830124) (lf 130304812916909) (lf 130304812916909)) (node (lf 14966989003) (lf 1022420480646676518) (lf 14966989003) (lf 14966989003)) (node (lf 958547) (lf 7674701303260138422298) (lf 958547) (lf 958547))) (node (node (lf 918828891648401540) (lf 9060483126) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538930286629) (lf 1026919679543509044) (lf 33538930286629) (lf 33538930286629)) (node (lf 9002984002601856041108) (lf 1130517868833275972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007675) (lf 990910678028714046) (lf 1007675) (lf 1007675))) (node (node (lf 3825410069) (lf 125353386180708) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860077) (lf 8456634464) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832845012) (lf 5682263785514463297550) (lf 14832845012) (lf 14832845012)) (lf 3309881)) (node (node (lf 1368103) (lf 12483035194) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858438) (lf 124809334915092) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13282128667113555558440) (lf 990895282047123476) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457393))) (node (node (node (lf 139271) (lf 918828887084204039) (lf 139271) (lf 139271)) (node (lf 91277957943850287122169894) (lf 94566456623148) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074081079438) (lf 1022435874480783408) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056419) (lf 990906278237306916) (lf 2056419) (lf 2056419))) (node (node (lf 5436219409) (lf 954875280114745420) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025301) (lf 8322285622) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 138003474939984) (lf 119311441649815) (lf 119311441649815)) (node (lf 3547567) (lf 1044956074325377112) (lf 3547567) (lf 3547567))) (node (node (lf 102264984453258) (lf 116559775957036) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341883) (lf 1022408384273760268) (lf 8523341883) (lf 8523341883)) (node (lf 6510338137) (lf 8191029986742780477454) (lf 6510338137) (lf 6510338137)) (lf 3162439)) (node (node (lf 7046766631) (lf 119860995244116) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 1022424877619511318) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 8191048005539336503318) (lf 811051) (lf 811051)) (lf 3473789))) (node (node (node (lf 1646725) (lf 810743599498428462) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 8412553062806469427246) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1044959920468590648) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 8191201142220318539824) (lf 2007253) (lf 2007253))) (node (node (lf 12013723795) (lf 116557158940756) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 963872583160873018) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 6936615359831718608908) (lf 53332287348809) (lf 53332287348809)) (lf 3277077)) (node (node (lf 1812127759) (lf 11677728814) (lf 1812127759) (lf 1812127759)) (node (lf 4765294659) (lf 1022399588314824718) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 8191183109130111352846) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293529)) (node (node (lf 15637881001) (lf 126458467762266) (lf 15637881001) (lf 15637881001)) (node (lf 1679563) (lf 846761398985261082) (lf 1679563) (lf 1679563)) (node (lf 1663147) (lf 8191147084731138834454) (lf 1663147) (lf 1663147)) (lf 11677319175))))) (node (node (node (node (node (lf 548869) (lf 12080701492) (lf 548869) (lf 548869)) (node (lf 3959808043) (lf 15435874400) (lf 3959808043) (lf 3959808043)) (node (lf 1794251) (lf 1022424877887946778) (lf 1794251) (lf 1794251)) (node (lf 7584194637) (lf 8560117995003019984918) (lf 7584194637) (lf 7584194637))) (node (node (lf 1646745) (lf 963865986695086126) (lf 1646745) (lf 1646745)) (node (lf 62125695672337) (lf 918829989951537198) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698586323) (lf 1130511271226540092) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 990910677089189936) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 117656670437462) (lf 1220629) (lf 1220629)) (node (lf 1405154423310975000) (lf 1026922977944174650) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12691792317210304249880) (lf 5682272791614206427148) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3490079)) (node (node (lf 158336117047312) (lf 12080037940) (lf 158336117047312) (lf 158336117047312)) (node (lf 8338874188302428700867) (lf 1022408384407977998) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497435301) (lf 7674701296663068655630) (lf 130307497435301) (lf 130307497435301)) (lf 3490139))) (node (node (node (lf 1204359) (lf 1089632) (lf 1204359) (lf 1204359)) (node (lf 90673421184014633310388236) (lf 7527055302971760164908) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960662733) (lf 1022424878559035428) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449927727) (lf 8191327228716233981974) (lf 7449927727) (lf 7449927727))) (node (node (lf 7453250302387237781643) (lf 1026919680147488820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 837768495059386420) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237829) (lf 1022424880303865918) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007257) (lf 7969930291925018607676) (lf 2007257) (lf 2007257))) (node (node (lf 118207768879251) (lf 126452897726560) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911276699) (lf 8486529212276024311894) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350171) (lf 990893082486964236) (lf 122610379350171) (lf 122610379350171)) (lf 3211569)) (node (node (lf 99517413499043) (lf 14630469686) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377247941) (lf 1022413882368851988) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394278) (lf 990882087907393556) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178857))) (node (node (node (lf 1351813) (lf 1106044) (lf 1351813) (lf 1351813)) (node (lf 6936768500368374268044) (lf 918828889500385324) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845521) (lf 1022431475763118118) (lf 16040845521) (lf 16040845521)) (node (lf 679987) (lf 1044956070164627482) (lf 679987) (lf 679987))) (node (node (lf 783705509597364358) (lf 8456159237) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 102261024309302) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232775721031) (lf 1044959921273897028) (lf 52232775721031) (lf 52232775721031)) (node (lf 1711436586065756220) (lf 990906280384790596) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10268893333) (lf 8926494832) (lf 10268893333) (lf 10268893333)) (node (lf 12685107381) (lf 125352782299236) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701915) (lf 8559955861018387841038) (lf 69825498701915) (lf 69825498701915)) (lf 3506491)) (node (node (lf 88859811120685952419553286) (lf 12483280954) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430036163) (lf 1130488178931875862) (lf 14430036163) (lf 14430036163)) (node (lf 15638241481) (lf 990906277163565076) (lf 15638241481) (lf 15638241481)) (lf 3506547))) (node (node (node (lf 335897) (lf 94564442800135) (lf 335897) (lf 335897)) (node (lf 97318524477583) (lf 8043591159733843034158) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 846777891659677752) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 8560118003799113007142) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 112156629106695) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 126452293746742) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068487) (lf 138003475005528) (lf 135804653068487) (lf 135804653068487)) (lf 3260681)) (node (node (lf 981886983751221386) (lf 126455380754476) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819325103) (lf 1130506869958737932) (lf 12819325103) (lf 12819325103)) (node (lf 827491) (lf 7674539167076483022862) (lf 827491) (lf 827491)) (lf 3342663)) (node (node (lf 7046832169) (lf 14228095060) (lf 7046832169) (lf 7046832169)) (node (lf 14027399367) (lf 124809334931478) (lf 14027399367) (lf 14027399367)) (node (lf 2056429) (lf 6936723451720333836310) (lf 2056429) (lf 2056429)) (lf 3408255)))) (node (node (node (node (lf 548871) (lf 12483338298) (lf 548871) (lf 548871)) (node (lf 12550774955) (lf 126459138850916) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 1022435873004388378) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 7305766419586253045782) (lf 7315693613) (lf 7315693613))) (node (node (lf 1006739467) (lf 1026916381478387758) (lf 1006739467) (lf 1006739467)) (node (lf 11216124826914660876304) (lf 95665833902126) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134467) (lf 1022431477239513148) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 990895284463042616) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108257235091) (lf 1035945570965700694) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622745) (lf 102263038115898) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 7969669056758351577100) (lf 14564368585) (lf 14564368585)) (lf 3195173)) (node (node (lf 11476967587) (lf 117659824472116) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 1022420479036063758) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8707908163813707907236) (lf 990899679691046926) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3408225))) (node (node (node (lf 1335435) (lf 15301910628) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 7896017206044386557996) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 124809335046180) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958063) (lf 990888685379911706) (lf 1958063) (lf 1958063))) (node (node (lf 95117487743115) (lf 98964502642695) (lf 95117487743115) (lf 95117487743115)) (node (lf 12148170899) (lf 954862084565925940) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206597) (lf 124809335259198) (lf 134705007206597) (lf 134705007206597)) (node (lf 1908921) (lf 8191327249606954909756) (lf 1908921) (lf 1908921))) (node (node (lf 117657878806662) (lf 8322285575) (lf 117657878806662) (lf 117657878806662)) (node (lf 9224227824150620029082) (lf 1035953265466703968) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245001371) (lf 8560172032700990390284) (lf 122610245001371) (lf 122610245001371)) (lf 3424565)) (node (node (lf 125905692598437) (lf 917558) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 1130506870495608852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243941) (lf 8191147083631627206676) (lf 62129454243941) (lf 62129454243941)) (lf 3359083))) (node (node (node (lf 188423) (lf 1106046) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 963864884700430380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966939791) (lf 1022418282294476848) (lf 14966939791) (lf 14966939791)) (node (lf 2007267) (lf 7010591500505180471332) (lf 2007267) (lf 2007267))) (node (node (lf 3288473615) (lf 954865384510095418) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995749) (lf 116555749425206) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038939215052822) (lf 124809335324742) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14093884496544902529086) (lf 8560226107782356140102) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14563877013) (lf 8456634375) (lf 14563877013) (lf 14563877013)) (node (lf 103916332548268) (lf 138001326563388) (lf 103916332548268) (lf 103916332548268)) (node (lf 8523620447) (lf 6936651389728249266190) (lf 8523620447) (lf 8523620447)) (lf 3350935)) (node (node (lf 1035920284480454790) (lf 13690994764) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1646665) (lf 1022413882503069718) (lf 1646665) (lf 1646665)) (node (lf 893027) (lf 6493947550754970746902) (lf 893027) (lf 893027)) (lf 3449251))) (node (node (node (lf 1187975) (lf 1035922479140667399) (lf 1187975) (lf 1187975)) (node (lf 105015105872015) (lf 810743598894448686) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396644407632368042000) (lf 1022424879901212728) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389566549) (lf 990906278371524646) (lf 8389566549) (lf 8389566549))) (node (node (lf 1543675923) (lf 112159246647372) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930775) (lf 918836586887086138) (lf 34638441930775) (lf 34638441930775)) (node (lf 8191327264458147414166) (lf 124809469722718) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244301)) (node (node (lf 778267) (lf 98967723868206) (lf 778267) (lf 778267)) (node (lf 1564857) (lf 1022431474018287628) (lf 1564857) (lf 1564857)) (node (lf 1876195) (lf 7969732108252646506510) (lf 1876195) (lf 1876195)) (lf 3424597)) (node (node (lf 12416524455) (lf 125358687682646) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 1044959918186889238) (lf 14564270277) (lf 14564270277)) (node (lf 2056431) (lf 7969741119849947774998) (lf 2056431) (lf 2056431)) (lf 3539327)))) (node (node (node (node (lf 286739) (lf 13691314252) (lf 286739) (lf 286739)) (node (lf 12550758563) (lf 15435956326) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386380) (lf 1130525562596212762) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676909) (lf 8191210135125922136086) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403029131) (lf 95665967710215) (lf 10403029131) (lf 10403029131)) (node (lf 11879702697) (lf 1035923580263383086) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 1130522266342981692) (lf 1744981) (lf 1744981)) (node (lf 2023639) (lf 7969930289725995352120) (lf 2023639) (lf 2023639))) (node (node (lf 954846693886673028) (lf 119855693693018) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178124558541550665770) (lf 1026937271729553492) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909840411) (lf 8191048000041778364428) (lf 52232909840411) (lf 52232909840411)) (lf 3162407)) (node (node (lf 8338730055520019054755) (lf 126455917625396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713432342723) (lf 1022431474152505358) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273252903) (lf 999920073085534222) (lf 57731273252903) (lf 57731273252903)) (lf 3375461))) (node (node (node (lf 1597603) (lf 15436144742) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 94564442882092) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 1022413883576811558) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510795824) (lf 7010609509406131847194) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 774698310208405636) (lf 117656670355510) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1482805) (lf 98963563479092) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 1044959920871243838) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1024123) (lf 7969930293024530235454) (lf 1024123) (lf 1024123))) (node (node (lf 3825410071) (lf 1035953267681312868) (lf 3825410071) (lf 3825410071)) (node (lf 1548349) (lf 126452159529056) (lf 1548349) (lf 1548349)) (node (lf 9224362949183415074970) (lf 999920072951316492) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211577)) (node (node (lf 8412526037914533249156) (lf 116560715481146) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027664485213765386246) (lf 1022431474555158548) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129454243881) (lf 990893083023835156) (lf 62129454243881) (lf 62129454243881)) (lf 3375473))) (node (node (node (lf 1237127) (lf 94566925910060) (lf 1237127) (lf 1237127)) (node (lf 34637904994343) (lf 1026915280557473836) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040845455) (lf 1022424879364341808) (lf 16040845455) (lf 16040845455)) (node (lf 2023651) (lf 7010609514903689986084) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 102263507779642) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447573) (lf 117656066375734) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 1022435876628267088) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162371) (lf 999920077514719312) (lf 3162371) (lf 3162371))) (node (node (lf 6107389979) (lf 11543167020) (lf 6107389979) (lf 6107389979)) (node (lf 69823216705591) (lf 1022399588180606988) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523604055) (lf 7674521152677973508110) (lf 8523604055) (lf 8523604055)) (lf 3227973)) (node (node (lf 2751782949) (lf 13691224140) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 846759199962005526) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 7674539171474529533974) (lf 909387) (lf 909387)) (lf 3391869))) (node (node (node (lf 1187973) (lf 94566926499884) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651726) (lf 95665967775790) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432081) (lf 124809335210040) (lf 14027432081) (lf 14027432081)) (node (lf 7852433461) (lf 8191183127821809025072) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013707411) (lf 116554675683335) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 954865383906115642) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1130531064717836382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178773)) (node (node (lf 516111) (lf 116559910174766) (lf 516111) (lf 516111)) (node (lf 1548465) (lf 1022439170599796748) (lf 1548465) (lf 1548465)) (node (lf 1876069) (lf 990888684574605326) (lf 1876069) (lf 1876069)) (lf 3211609)) (node (node (lf 15637749925) (lf 14362329174) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 1130500273828397082) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 6789194535126662774806) (lf 1859755) (lf 1859755)) (lf 11543830572)))) (node (node (node (node (lf 1204357) (lf 14362001415) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 1032304) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 1022418281489170468) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 7969885235038023893014) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476787339) (lf 918833288956182580) (lf 11476787339) (lf 11476787339)) (node (lf 797232803100295312) (lf 98962489393204) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510599237843) (lf 999902478013808700) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023609) (lf 999920075904106552) (lf 2023609) (lf 2023609))) (node (node (lf 1237015) (lf 125353251864672) (lf 1237015) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 981902372954128470) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696389844702937114) (lf 7231916387398939181068) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3457325)) (node (node (lf 88253503491431971867082756) (lf 12482723894) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377182403) (lf 1130525561790906382) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777063) (lf 6789077440436839301140) (lf 131407277777063) (lf 131407277777063)) (lf 3408231))) (node (node (node (lf 303109) (lf 1106032) (lf 303109) (lf 303109)) (node (lf 130304007577741) (lf 837764095133827116) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027415695) (lf 1130506871703568422) (lf 14027415695) (lf 14027415695)) (node (lf 958515) (lf 7969849208440028119066) (lf 958515) (lf 958515))) (node (node (lf 1171471) (lf 125353251864630) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 1035926878798266420) (lf 33538930286613) (lf 33538930286613)) (node (lf 9003002017000365523092) (lf 1022435875822960708) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056411) (lf 8191327250706466537534) (lf 2056411) (lf 2056411))) (node (node (lf 5972893717) (lf 125353252061284) (lf 5972893717) (lf 5972893717)) (node (lf 68723570810925) (lf 8456732768) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832845004) (lf 6493920524759159963662) (lf 14832845004) (lf 14832845004)) (lf 3359035)) (node (node (lf 56628540203047) (lf 125356808634426) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504384708614) (lf 1022439171136667668) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960214593576) (lf 7969849205141493235732) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3482023))) (node (node (node (lf 335879) (lf 954857687928700972) (lf 335879) (lf 335879)) (node (lf 91277957943850287122169870) (lf 94566456721452) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978771065159822) (lf 124809335144496) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2056403) (lf 999920074561929252) (lf 2056403) (lf 2056403))) (node (node (lf 9731956877) (lf 963882479369502796) (lf 9731956877) (lf 9731956877)) (node (lf 103915996881045) (lf 8456503350) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415255) (lf 1022439175163199568) (lf 135804250415255) (lf 135804250415255)) (node (lf 3383707) (lf 1044957174105440350) (lf 3383707) (lf 3383707))) (node (node (lf 119857170497674) (lf 117659287601196) (lf 119857170497674) (lf 119857170497674)) (node (lf 4228309039) (lf 1022413881831981068) (lf 4228309039) (lf 4228309039)) (node (lf 6510338129) (lf 8559964868217642598414) (lf 6510338129) (lf 6510338129)) (lf 3211591)) (node (node (lf 3288670245) (lf 14227865684) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 1022425977131155478) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 990882088041611286) (lf 614443) (lf 614443)) (lf 3506557))) (node (node (node (lf 1253521) (lf 95666437537838) (lf 1253521) (lf 1253521)) (node (lf 62125695688749) (lf 837765195719196718) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107603027) (lf 855787289937690684) (lf 6107603027) (lf 6107603027)) (node (lf 2007221) (lf 8191210149419573297200) (lf 2007221) (lf 2007221))) (node (node (lf 14161207443) (lf 116557293158484) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813337) (lf 963872583295090746) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348761) (lf 7674485122781442850828) (lf 53332287348761) (lf 53332287348761)) (lf 3293461)) (node (node (lf 6375530511) (lf 125356003328046) (lf 6375530511) (lf 6375530511)) (node (lf 5033746499) (lf 1130485979371716622) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076771388835266596) (lf 7010609502809062080526) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342681)) (node (node (lf 1400875) (lf 14630649946) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 1022420479841370138) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 7674674279463350894614) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 11678048302))))) (node (node (node (node (node (lf 90119) (lf 1089590) (lf 90119) (lf 90119)) (node (lf 3959775243) (lf 917600) (lf 3959775243) (lf 3959775243)) (node (lf 1663115) (lf 1022425977399590938) (lf 1663115) (lf 1663115)) (node (lf 7584194605) (lf 7969840199041750106134) (lf 7584194605) (lf 7584194605))) (node (node (lf 1646761) (lf 981880385204600878) (lf 1646761) (lf 1646761)) (node (lf 11215841098488869093392) (lf 8043744282121173909550) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916739) (lf 891816086956720188) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 8191327243009885143088) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182836929063844724740) (lf 117656804655190) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622761) (lf 1026922978078392378) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 6051207673089068548108) (lf 14564384981) (lf 14564384981)) (lf 3211553)) (node (node (lf 1335331) (lf 102266661453876) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1022413881966198798) (lf 1613893) (lf 1613893)) (node (lf 134705543946405) (lf 7969849201842958352398) (lf 134705543946405) (lf 134705543946405)) (lf 3539291))) (node (node (node (lf 1335431) (lf 786439) (lf 1335431) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 8412499018511429255212) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 1022425978070679588) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735087) (lf 999920073622405142) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887652990688889487364) (lf 1035926879402246196) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3691405347) (lf 837768495193604148) (lf 3691405347) (lf 3691405347)) (node (lf 121510599237781) (lf 1022425979815510078) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007225) (lf 990906279847919676) (lf 2007225) (lf 2007225))) (node (node (lf 83573018345606) (lf 7516979205) (lf 83573018345606) (lf 83573018345606)) (node (lf 105015911211163) (lf 117656066588758) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733439131) (lf 8191210129628363997196) (lf 121510733439131) (lf 121510733439131)) (lf 3244337)) (node (node (lf 125905692565667) (lf 786486) (lf 125905692565667) (lf 125905692565667)) (node (lf 7822338331541218279556) (lf 1022418280415428628) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076843046387410583718) (lf 990883187419037716) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211625))) (node (node (node (lf 1613957) (lf 1032197) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486564) (lf 918828890305691692) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966988943) (lf 1022435873809694758) (lf 14966988943) (lf 14966988943)) (node (lf 111830139851395718072385586) (lf 6789194542823244169252) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 8926511158) (lf 1187857) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 102263037575222) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 1022431477910601798) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065690684) (lf 8560226106682844512324) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12416393367) (lf 9060712560) (lf 12416393367) (lf 12416393367)) (node (lf 12685107373) (lf 126452293828710) (lf 12685107373) (lf 12685107373)) (node (lf 6510338139) (lf 5682272792713718054926) (lf 6510338139) (lf 6510338139)) (lf 3522875)) (node (node (lf 127005338443943) (lf 116561923440716) (lf 127005338443943) (lf 127005338443943)) (node (lf 15503777987) (lf 1022407285433204758) (lf 15503777987) (lf 15503777987)) (node (lf 15638241449) (lf 8191291198819703324692) (lf 15638241449) (lf 15638241449)) (lf 3195253))) (node (node (node (lf 598041) (lf 1026915281966759980) (lf 598041) (lf 598041)) (node (lf 105015240155279) (lf 8412526041208705155118) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843418129) (lf 1022420481854636088) (lf 62127843418129) (lf 62127843418129)) (node (lf 9224480056518695862450) (lf 990895283255083046) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027202705) (lf 1026932874152804428) (lf 14027202705) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 8322416694) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 1022439175700070488) (lf 122609976533143) (lf 122609976533143)) (lf 3293449)) (node (node (lf 221207) (lf 11543642156) (lf 221207) (lf 221207)) (node (lf 12819316910) (lf 1022421578413490188) (lf 12819316910) (lf 12819316910)) (node (lf 843875) (lf 990876589946519566) (lf 843875) (lf 843875)) (lf 3457357)) (node (node (lf 7046897705) (lf 14228111444) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 138003474464790) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 7010510428015306260502) (lf 1941707) (lf 1941707)) (lf 3441023)))) (node (node (node (node (lf 155659) (lf 12482723847) (lf 155659) (lf 155659)) (node (lf 11611234443) (lf 15301738596) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921925) (lf 124809334964250) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501005) (lf 7674701301061115166742) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812045835) (lf 95666572230702) (lf 1812045835) (lf 1812045835)) (node (lf 97318524526761) (lf 95665968119854) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 1130517868296405052) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 8191210153817619808312) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136283283) (lf 1035945571099918422) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515689) (lf 1026932873548824652) (lf 1515689) (lf 1515689)) (node (lf 14564368537) (lf 990874390789013516) (lf 14564368537) (lf 14564368537)) (lf 3227941)) (node (node (lf 12013838499) (lf 119858847760436) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 1130506870092955662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003056068993060733092) (lf 8191237152325639897102) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473761))) (node (node (node (lf 1597579) (lf 15301640199) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 810742497369554988) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 138003474579492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454063665) (lf 8191147086930162090010) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112709673787531) (lf 102263507337270) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550824099) (lf 963869283820683316) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 138003474792510) (lf 121510330671253) (lf 121510330671253)) (node (lf 1777849) (lf 999920076172542012) (lf 1777849) (lf 1777849))) (node (node (lf 1253401) (lf 9060712544) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 125351842578528) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675210) (lf 990900779068473356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424567)) (node (node (lf 125906229502117) (lf 1015862) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167501956) (lf 1022421578950361108) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273498697) (lf 7010591491709087449108) (lf 57731273498697) (lf 57731273498697)) (lf 3391851))) (node (node (node (lf 319495) (lf 783720902088310828) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 8412679162496524402732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845511) (lf 846773493613166640) (lf 16040845511) (lf 16040845511)) (node (lf 2007251) (lf 7969822192339821985828) (lf 2007251) (lf 2007251))) (node (node (lf 5435957263) (lf 102263507648570) (lf 5435957263) (lf 5435957263)) (node (lf 103915996995733) (lf 116556554731574) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038389123694614) (lf 1022439174492110918) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902398014) (lf 8560262136579375169606) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14564139161) (lf 8926511228) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 124807724097604) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 7010438366023221690382) (lf 69825364451415) (lf 69825364451415)) (lf 3547567)) (node (node (lf 1035923583082487942) (lf 125358016593996) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4899528773) (lf 1130500273559961622) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 6789095455934860443670) (lf 893003) (lf 893003)) (lf 3187075))) (node (node (node (lf 1253511) (lf 94566926385196) (lf 1253511) (lf 1253511)) (node (lf 7010555477762724118670) (lf 837765192095285294) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716465226405969936) (lf 1022425979412856888) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389566517) (lf 8191291208715307974694) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812111379) (lf 112159112544332) (lf 1812111379) (lf 1812111379)) (node (lf 31339772698647) (lf 918836587021303866) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 138003609256030) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260685)) (node (node (lf 188431) (lf 11677384750) (lf 188431) (lf 188431)) (node (lf 1564849) (lf 1022435872064864268) (lf 1564849) (lf 1564849)) (node (lf 1892579) (lf 8191102044336818536462) (lf 1892579) (lf 1892579)) (lf 3424599)) (node (node (lf 15637749927) (lf 126458199326806) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 1022407285701640218) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 990883187553255446) (lf 1958091) (lf 1958091)) (lf 11543085061)))) (node (node (node (node (lf 548883) (lf 14228168788) (lf 548883) (lf 548883)) (node (lf 12550758539) (lf 15436054630) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531337228) (lf 1044959918455324698) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15906480301) (lf 990899680227917846) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476770955) (lf 95666572345390) (lf 11476770955) (lf 11476770955)) (node (lf 11879702673) (lf 95665834033198) (lf 11879702673) (lf 11879702673)) (node (lf 48933972254741) (lf 120958896332860) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 990906279579484216) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230218758660702340) (lf 1026940570734198874) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94905178124558541550665754) (lf 116556554960980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 50033349713947) (lf 7231862344203410636812) (lf 50033349713947) (lf 50033349713947)) (lf 3260711)) (node (node (lf 1351717) (lf 12080513076) (lf 1351717) (lf 1351717)) (node (lf 117111478853827) (lf 1022435872199081998) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798918) (lf 1044956069359321102) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391845))) (node (node (node (lf 7158066364012550996100) (lf 917509) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 94566456148012) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 1022418281623388198) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974965) (lf 990895282449776666) (lf 974965) (lf 974965))) (node (node (lf 918813498284261508) (lf 6442893317) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538930286643) (lf 98964368785460) (lf 33538930286643) (lf 33538930286643)) (node (lf 8117540287063797563540) (lf 1022425980218163268) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1040507) (lf 990906279982137406) (lf 1040507) (lf 1040507))) (node (node (lf 5972893719) (lf 125353251962980) (lf 5972893719) (lf 5972893719)) (node (lf 33539064504365) (lf 126452293746784) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956382669815962) (lf 1044956069225103372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227961)) (node (node (lf 8412526040113556504708) (lf 117660227125306) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736542807803314182) (lf 1130517865612050452) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129454227529) (lf 8560117993903508357140) (lf 62129454227529) (lf 62129454227529)) (lf 3408241))) (node (node (node (lf 1368199) (lf 837764097616855084) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 1026915281496997932) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978771065159878) (lf 1022425978875985968) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2023635) (lf 990895283120865316) (lf 2023635) (lf 2023635))) (node (node (lf 401425) (lf 102263507877946) (lf 401425) (lf 401425)) (node (lf 101716973625493) (lf 117656200593462) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 1130522267685158992) (lf 135804653084887) (lf 135804653084887)) (node (lf 3416479) (lf 1044956073788506192) (lf 3416479) (lf 3416479))) (node (node (lf 120409073868947) (lf 102266124582956) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341807) (lf 1022401787203895308) (lf 4228341807) (lf 4228341807)) (node (lf 14967070935) (lf 7969669057857863204878) (lf 14967070935) (lf 14967070935)) (lf 3260741)) (node (node (lf 3288670247) (lf 13691240524) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 1022420479572934678) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 7969687076654419230742) (lf 909355) (lf 909355)) (lf 3416479))) (node (node (node (lf 1253509) (lf 94566456066055) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715618958) (lf 7527109347266800336942) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912656949392) (lf 1022439173552586808) (lf 114912656949392) (lf 114912656949392)) (node (lf 13724936101521842143284) (lf 8560118009296671146032) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 14161191059) (lf 1026937272199315540) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 954865384040333370) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 6051171644292049518604) (lf 1777753) (lf 1777753)) (lf 3195157)) (node (node (lf 778255) (lf 117659421818926) (lf 778255) (lf 778255)) (node (lf 1515697) (lf 1130525561656688652) (lf 1515697) (lf 1515697)) (node (lf 57731139018789) (lf 7969822180245194080270) (lf 57731139018789) (lf 57731139018789)) (lf 3227993)) (node (node (lf 12416589993) (lf 14630518874) (lf 12416589993) (lf 12416589993)) (node (lf 5167996995) (lf 1022418280818081818) (lf 5167996995) (lf 5167996995)) (node (lf 2056395) (lf 7969786155846221561878) (lf 2056395) (lf 2056395)) (lf 11677319173)))) (node (node (node (node (lf 1335429) (lf 14362402902) (lf 1335429) (lf 1335429)) (node (lf 33538393350157) (lf 1032316) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301381) (lf 846766896543399972) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523751535) (lf 8191246163922941165590) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624270987) (lf 954862085975212084) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 98964502659124) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 1130525564877914172) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577798361) (lf 8560289150480558047288) (lf 16577798361) (lf 16577798361))) (node (node (lf 47832447000599) (lf 125351037239303) (lf 47832447000599) (lf 47832447000599)) (node (lf 105016045559963) (lf 981902374967394390) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825607806998102042) (lf 7674638245168773726220) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3522861)) (node (node (lf 88255274378863047984037892) (lf 13690830902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747322053) (lf 1044959917650018318) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608413863) (lf 990874391325884436) (lf 128108608413863) (lf 128108608413863)) (lf 3424615))) (node (node (node (lf 565253) (lf 1015813) (lf 565253) (lf 565253)) (node (lf 103915460010125) (lf 837764096207568940) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966988999) (lf 1022421580158320678) (lf 14966988999) (lf 14966988999)) (node (lf 974931) (lf 8191210137324945391642) (lf 974931) (lf 974931))) (node (node (lf 9961448974183116652550) (lf 8926396470) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638464533) (lf 98964503134260) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 124809335308356) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056379) (lf 999920076306759742) (lf 2056379) (lf 2056379))) (node (node (lf 466969) (lf 125353252077668) (lf 466969) (lf 466969)) (node (lf 1423171021246464044) (lf 1035953267077333092) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 14832795852) (lf 7674512145478718750734) (lf 14832795852) (lf 14832795852)) (lf 3391803)) (node (node (lf 88858040197222780681601030) (lf 126456320278586) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512067) (lf 1130525562193559572) (lf 13490512067) (lf 13490512067)) (node (lf 15638257893) (lf 8191210134026410508308) (lf 15638257893) (lf 15638257893)) (lf 3359091))) (node (node (node (lf 204817) (lf 963864887183458348) (lf 204817) (lf 204817)) (node (lf 91277957943849737030778894) (lf 810743594062610478) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071978771065127054) (lf 138003474677808) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056371) (lf 6789194543922755797030) (lf 2056371) (lf 2056371))) (node (node (lf 11879456911) (lf 963882479503720524) (lf 11879456911) (lf 11879456911)) (node (lf 6936804533563976614036) (lf 1035953265466703926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976631495) (lf 1130525566220091472) (lf 122609976631495) (lf 122609976631495)) (lf 3178761)) (node (node (lf 119859250946194) (lf 119858310889516) (lf 119859250946194) (lf 119859250946194)) (node (lf 69823216672815) (lf 1022418279878557708) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510288977) (lf 6789095451536813932558) (lf 6510288977) (lf 6510288977)) (lf 3227975)) (node (node (lf 3825541157) (lf 125358553464916) (lf 3825541157) (lf 3825541157)) (node (lf 7047094345) (lf 1022431474689376278) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 8191093041535610290198) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539325))) (node (node (node (lf 1384593) (lf 837765197128482862) (lf 1384593) (lf 1384593)) (node (lf 62125695688745) (lf 837765196524503086) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107619411) (lf 1022421581634715708) (lf 6107619411) (lf 6107619411)) (node (lf 16443547861) (lf 8191237171017337569328) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013756563) (lf 116557159039060) (lf 12013756563) (lf 12013756563)) (node (lf 11511025036863824265240) (lf 102262903668794) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103971162662587912732344344) (lf 8190993956846249820172) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3326229)) (node (node (lf 10551960982613441822734) (lf 11677859886) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 13356277955) (lf 1022401787338113038) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 7969840194643703595022) (lf 130307766132933) (lf 130307766132933)) (lf 3359067)) (node (node (lf 3154485291) (lf 14630748250) (lf 3154485291) (lf 3154485291)) (node (lf 14698520779) (lf 1130506870898262042) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 7969822184643240591382) (lf 1941613) (lf 1941613)) (lf 12080021509))))))
set_option maxRecDepth 524288 in
private def p29922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x188c2cb46e38f961b8c035447188e22f167f8806a973b19ac304856505ca0b8c0cb83350af61b0c5c0c7990f9a1f625becbc5173a2e04273816716f92f160b78169178a139c60a47018f9e1c023e0c7d70f82191a802d00502121dd437bc7d10ded28f619c8a3ca00f28c419c8a42a00b0f6428250039ff61b823bbc7770f963d7e38481848dd73d7c375500187961182397c7cd0e5d3ffe33987c38f9a1f0c3234ffd8f961dda379c7cf0de51d0e3d087429ff71f443754ff985de3d8a7fbc33b067221427fac5050dcb01ac37287789fe33fc43714ff38eee3fc63e587688e1f1f2c3874941927e25040444161829e02220afc1610056057a360c20106760c6225fceeb0cda173c36044b7896e193c25f4fef9fb214d42fe84930922083c10580369fdb0e0c1bf84b49fd71aec1aa8fc09fab1a447ea476f8f9a1dba7f4c0e701111d1e3a787468f431ef43d04f798d760d547bc47e18d760a941a983148d9b1f8439e86b70d9a190418a4fe78d1215543654fe59e3a1f4a7f1c63304f609c27f0c47f0a8614627efc6bb02aa151c28e4fdd9f2e17f27edc6870c461b2a7ecc5f30cc214d27ebc4050bf93f5609082f89f331e447cc4fd38ca20abc25a8399006d3f4631685fc9f9f0e9421b4fcd87f610ba7e5c3ef01113b8e1ff84850a7214d2770c6bf1dc20cc477182af05623e8a7cfc6e500d53b8635f85fb042a085c77047378f961cda3bdc77b0e771e2439d4f7b88fe132a3eac17b04bd1b7636e86ca8f63187c36545df8f62177a3c0c6bf0cca0abc1588f9f0a6d1b5e36b87d48dbb1ae43f087e50dba1b5c3e987811ef6173c3634f898d720fe43078f889f931afc1088365065d3ed61d2842e8eff1ae43c8877f1f313dbe7da876e8eff1dfc36586dd0c6e3dba7e3c7e30efd3e6635c851d0a3617547cc4f178d7e05642058f171f891b4635b86d09f8b1afc10b815906613f0e0908e149f831a2c36747918d6a1f843f286dd0dae1f4c3c08fc08db31b643c84f6180d63d841824fc18a3a146c2e7863b0d813efe07c812c9f7b187c7924fbb89f2132a7dcc2fb04f60de27d5c6111f561b2a279c487091200da276c4f30cae13b27dbc6270d6e1a2c1af86cc9f6b1f343f34403880e100c01b4fb38d6e1b043918fb18d6e1a1c31186cc8b37159c2cd4faf8ade18a41e486970b513eb61fd8f8c9f571c8c3634fa983de07a42c541cb8ade15cc0e547ad8dba1eb42ef4fa78bbe1f4c3f187ac8f0b1b643c24fa58fae1e027d1c40b1f3d3e8605181571f3f102401b43fd88020ff401b4f199e321e027cec03302b93e6e2d685988f3f1e7c3f34f998c7e1b2a7cbc5710ae600da3b3c7bd0ecd3e563198f938faa1f5c3db4f9183ce07847264f8f9dca1ed27c6c6171e953e2e1fc86b71f131f9436b87810fc21b743e986c10c7614627c3c61f1f0b1adc3664f838c2617f27c0c21104e93dfe2b686151e951c8e7b587e08db71b6c391479f8f9a1e7a7bec1ff04fa096a3d7c7af0bbd3da63698f6904b53dee35c85190c761b127bcc2a506293dde10282a506393dd60a481269ee7180c7b8c6b50d811b2e35b86ca9edf1f4c3604f6d8efe3dae3f187d28e431ef43904f698e421ef43f44f67839218ac0e64f6580ae07243158f2a9ec70c0c0358f618e721b963d986e485d301140f4818b03690b7e16f865105d102d6020823901693d7e3e8870681ef122c29840f581ee03d43334f5d85520caa7adc0430cf619f408d4f598cb2199427544d789a2135c3334f578086052c04444e58b3e0fa42724f55831606ca7a9c67d05c53d4619d8ef69e9f07ac0f482469e9b184c2e44f4b8d7e08342fe4f498c520fec2fe4f3b84123cea272c05709c93d1e02b81ed01113d1607981129e87056c0ae83270a5a17f27a0c0f30296044a79fc2090c2e0ffc2fe44e5839a00d41e544df89ca137c3334f3d86ca290a79dc62b04e53ce602c83e901113cde11f8f2c9e6b03cc16b81129e673cb405b8f318c2e091a797c31f02b53cb602080b48e1b1f44386401f80ae007a795c1e900ae062c0e6426384c63caa00fc1cd003e0222795c05703d6073a000c013000e000403583b50dbe1d6e3e7875a8d931b743e986c89e531ad439e87450dba1b643e987850a36147431d85cf0d913c9e187831101113c9635b868b06c21b4a3a0c3f30111176e3a086c90fa61b7439e87bf062a176c32347418b9a174432383150f861f343a04f2381e20462790c07d0a213c7e31684609e3b1f8c39e4f1b8d6e0a94345831d1df21b32785cf0b0ac13c6636b87e49e2f199429b4edf9dbe14da78ac6bf041a0d1c1974ef38aca19cc3068ef29e270aa41734f1189f215822c4c56d0b113c3e18482e29e1b055418e4f0b9dca1e2a784c39b006d3c1e0d580889e0b1af42458557080a14ba781c6bd0916155c20285369e0306bc77fc56d074a164277ec66f0c220cf43614efb8d6e3bea77bc6b71ded3bee36786d10c6e172c3614ef79dee1b743e986c50c6e18f436783171df31f9439fc7d70e7d3bde35b873d0fc20c5c32086ce9deb0a8c18a4ef3833615f2778c6b70efe1e0436e86d70fa61f9436085cb0d951ebe3eb87ae9ddf0a9418d4eed855e0732775c6b908fa1462774c37f07c619e433d83aa9dcf1ae40aa83189dcb1f8c3f04ee38a6a19941984ee18a6a3b7e2488493006d) (ReplayFast.packedGroup 6 0x12fc77885190fca42327b7cf6f0995424e3c6878b0dae3b94848cf710b961b2a847cee50a3242362ea86ca8b4f16fc2d3508b8d96420e3f286d71ee1169e2d185a70bc218ac7d490830391422624284b4a10f1c8c3615085831e06c2841c18b0b1542060b384caa0ff1b0c7f283168c8f1dc4323507d890612d283dc1ef039141e63ee8f70a0ef3e9428c50758cda4112839c38d0e9a01aa838c485073e14e425a43a18c260e842c4506f81360312836c0f920d7051c093506983f61722833c7290dcd41960a58112a0c708441955061805a056a819c6132065417e07a8112a0bb035c145c6e70e520a2a7d5c60b1f55416e0d782e0a0b31844361505783063d8a82ac4850a720e9425a44bf9f4a1b5c25f5053871613e423d86710931414633f85889f6b184c7da504f81f2056a826c297052a0222825c3f90f89412629c9047890a14ba822c60f1ee140d6309867f20670e942c4502d8c1e40b4817cf6d1ee140b623f901187f21462806c1f1037140260fc85c8a0030a6c14c80889fe303e40934fef8c223eca28ec3f90a393f86373872905193f4e3078fb29f8313b4275848f024d3eae1c585789f17081418e44598bde11627bec37f079521ae09f8f6290af215c4354f7785623f4a7b5c03920212e7635a8b9c9ed31af47f74f358d6e3da2799c6b51f55176e35a85da9dcf0804773409f80a6027a797c56d20653c6e01190009e1b1ad480444bf8d6a12fa76fc6bd1dbd3bd60208f329ddf180c7c547e38d763c323ebc3551e351b5635b86d48fa31adc81a47cf8d7a40b23e6c6bb1de91f2e2b38ff08f931adc7b547c78d2a40ba360c6bb0d811f1635c8fe08f7b18847be47bb86a23dda3d9c6b71f811eae0a58f348f53025479743198d760c622bcc5650af1041e01d81068b2f159c2cb419f807a067a0d0c03d0341067601e819c871f00fc1c7438d807e0e321c8c03f0721029e01c80a6815300e405440ab807202aa091c04d024502fe02580be8383013c0e041c3809e070a0dfc04f037d042e01d810a872700fc1c941c5809e0712084c03b02111e5e35d8eee876f01441db43b980a20ee21dac05107690ef602883bc877701441dd46cf8d6e1b3a2ccc5670b311e4e3eb87968dd31f8c37447578f661d5a38bc7b30e2d1c463d987108ddf1ecc37747618f661d823afc7cb0f511d563e587548df31f2c37c474f8f961d7a398c74f0e611c7e3a7871e8ee31e4c3b847058f261c122efc7bd0bbd1e663de87ba8e5b1f34396476d8f9a1db23acc7cd0f311d363a687588efb1d343be476b8e9a1daa3b2c74d0ec91e263c487aa8e531e2439447198f121c62389c7890e251efe3e887be8ea71f443a947498fa21d2200cc7cf00311c563e787148cef1f2433b47bf8f8e19da323c7c50c8d1ba63df864680d71ba403546e78dce01aa370c6e100d51b7e36f806a9f3718742b38f9a862b1aec18a431d8d760c7218bc6bb062d0c6e35d831a8d8f1ad436346d38d6e1b4a28ec6b90a39147e35c851e8a331ae428c451b8d72146a2bdc5650af515f62b2857c9eeb01547ba4fd98cfa40327b2c1e91ec93d9e02b8f66816b038c05a4fa98ada3ea27dfc0551f7d03de35e80f69ebb1afc7ae4f5583d23d527a0c0431e8113960f784e49e8b010c7a241c980ae07220e6c0570399074602b81d0879701641e541cf80ae073a0d9c04503653bb602b8eec8a671af429945318d7a14c2199c6bf066514de35e85368a5f1af429745358d7a14d205cc041017102de02080b6832b15cc0ca43858ae20e1208cc0430231045602181148227010c08945a98ade16a2791c0431e4504a602a8128825b0154096412b80aa04aa062c053018902ee02080ba822f010c08b412780aa049a08dc0430235162e2b6858a8b1f15b42c745a78ade169a2d2c56f0b49168e2b785a2836301140d841b9808a06e20dac045036906de02281b68753011c1d443a7808e0e9a1d6c04707590eae02383aa875f011c1d7432b8d7e0caa196c6bf06590cbe35f832e86631afc1984efd8d6a3bf22c6c56d0b1916462b685909dc71af47714027808a009a794c6bd1fb1072e02b81ca9dd3011c7744ee7867605547948ee68dab0d8c2aa903480331b5400c409f818a027404f85fca08714940af4383879615c41c18666a083199c081903aa07f17d410b82150cce40f6246848f006d40ee2fa903aa00b04f401f9004a07717cc0528f96a073014c02b8272a06f18340cd8222a06b189434386d2a06715cc2fa81b5049140060178407200140c624184baa05f142c278502d8cf61214333402780e2009c0da502b804600940ae502986120b7a364c6b50d911e567728794918f0d641a888c690af2154427835110ad405e2b386250d1e40a2435c86b10aa213c42b85670c4a1a3c0de8205202d409e1028359204d40a60de8598a04f189c366c6b50d99409609d8f62a04719ac30486c38d6a1b0a38ec7bd0e39408639787d8a03f010c022901d8cfa3c4a362c6b50d893bd61028ef49ed711fc2a7851a8d9b1b0c7b586cc8e7b153c36546c98d921cf2802c4972009403602180452019406e1598666a0331aec10283510629405e2cc8743062940560cd8c20a02707546255003a00601aa808c06b200602aa807c043008e12ec27b8560a01b0c24172500b8a0e13aa3cdc7bd0f3540262a28faa9fe3)) (q (ReplayFast.packedGroup 6 0x3ec33351c18126037479680b7018a46fe1fd862d221146f63158270a377056c86680c4a2f305248bc50ef8bc217bc2194439a1de1722218c4390bce10c28dcc2af042a0cc28dbc10705fe46d639d86fca32b0f3c1bd8109232a0e328d9c595038146c630a858aa35f03643b4846c8e3716540e083bb0eca1c6a8d6c715037e094406251ab8072035436f51a981a200e402680ed234f1b8437b8108a34b0fcc23b51a381de04228d0c4c1098e04a46fd445f8d02164222cc45908bd387e028804d1c3d467e37387290511461e8c3870aa33b039c23b519b884e11da8ccc41d08ed41261ff9048a32f17842f78434a213185c88451958e9a1bfa8c9c0f91ee946468a581150cfa03d27cac6031f29463e1ea86e2a31b179c2fd8246883b107421485fca31704f407684c702454626072842308ed461e38a81c0a30b160c1d5518381fe199a8c0c0ed021145fe333917d831e06d2389c1e9039101a6033806300d2067438986fd0de245ee083800f014d45e626d8128a2ef184c8bac6790b1545ce03f85c8a2e3167c2e4516f898214428b6c0f3022945ae04a80b6a2d31c4c37e41c385de06240e15167811a02fa8b2c4a70229458e7c291619df20c528afc1f103693e567ca8f70a27f100c89f515d83e606ca8adc54521b53f2e0238fca88e30f742af80d908e12f2e027804d17953ab624584ee9d4b3ab42ae8ea4a2b31a0c27984baa2af172c7c246418c820c528a9c3dd19c11e2637387890b793b9e2a38ee69d033a142af8e80a29f40f42774fb18d0e3ec43cf87caa29b196433284eea283081412e4f7d87c63df2899c189033943a611a81b29fdf19ac7d94a4f8c1218445274fc5805e3cb22e1c3610d16437a291c523068e0d1450e91412265148e2e18525135a3fbc29f85210a46287488e87e90fca1e8436b8fc51436274c87489969f8b1a2c7e4867b05520c247ec914d06623f1417182e10d321a4c2f4820d042a043c2578589142a06cc3118071006e0e141d8859b037a25fa7f7c5c30a72453c7f7834522a545561b089aca2a7454c4d64fef8b8614944d6914f0a7214847f79153943628744f889e3132e1ad433683610d16447423d82a121be1f9c2e687c29fdf0aa48a68331065a1a4c106834f1fde28528a8c6110d8d3fbe50d8a1d13c6259c3368feea29f155c2e1514d8d7e0aa433e83310bea199a8a5c14d0235452639186c6a28f19b486f514585620cc28a1c1cd04e545063e98ee5224544fe31485fca27b0e1401b513b812a057289cc09b02b944de06e80ba858b1cb4162513583c23e7a899ca1b12ce3bf44cb51038cda4162305c60b220544c637786faa25f3e7c3bc8500a25b03e4094512b8c7e175428c51298fd61f7436886cf0b9618dc7b8512782420bd2892c6830ccd445e34589ac8f0f1e1c3c287470fd6445a891d11d13593cd63138f34a24318a434b83c90b45447e0cd86730af544761b087b2a237177418e511986c61b3a88bc35b0da21b3c2eb8641063944561b191148f9b0ce43e651158c4e1b42889c6a30b4544461a390a88d8b19b4362510f8672265a886c2090495442e1048274a21308242fe510782aa0c6a522c60f14892956304861114a9441623e851aa2070e2c2be5101835e0b9a81fc2a9207e3d7287fc3210ccd170e2e18a1aa1f706f47ea50f98e4e43ce39b8304a1d319bc822505b8d02416a2e1c5c313f9437e7b887230d9d170e4d68a1d0b860d8486f45c3935a28741b0868b21b6054c87c90e921e6265c33785c321f543ce33d86bf135a43341a282a906120cc417182e10bea1284088810f0cce049c34a86931e5643ca87ed03f066143ce4f8897f21e6285287dc68b1de211fc4f850f3824243ca87cc9ad143a1a2c25f89e2a13718a484d50f78d0216222d3c6790b4d43d62ec8518a1e706f46f850f1812600da877c6930b512a4e3138a92a19b0d9486650cf854219bc86750ed828a049a874ca1b21d227f2875c1af0b1543a62e18558948b184452250e58f3e405a867c5670d1e1f0a2e1c9ad0a76170c86790dd86c22872867d0dd21ca054c8678a1d0c221ecc3f286d71dfa1b1c4cb833521cf0aa419645c38d2a141c33d836d0d660d3c4d685c321bb437487245c38b560d3c34a867b09061afc1b28a1d12fe1ecc3f487a1202e28542b786290792170c33385a9055e0722872c79121c71ecc50e50e186a62c2a86fc68b21b643760aa89c0a1b71e4436750d9842e0cba86bc5ab0b4943561a982a521a7055418e85dd1fbd3c0633f8f00a1a306bc2c850cf82a63c544b350cd8422425a865c16702d63842864c5cd1ee11be63a586f9020d431e0968fbf01f60cb2862c6e90fa5430e1528fd48c8f191c26550c182421a447ddc47b1f753c3e33e8f0ea17f17ec12550bd854a0c5a85dc149025542e60f681ce9fbb05640ab83271fb942de24184b8a16b0e6425a4e25890a3892859c07d08ed42c615482e2a15f0dd41384e25880a14ba6c9ce2502de364a856c1af215718542c84f77890a3b8c29c81591eed42a6106832aa14f0aa43334bc5978a11ba852c609214719ac7b850a1841a425a84fc21709e542760d28246897f11f425f45a78d26169a84dc3c908ad4266314864f0c920f242d186a909d5425e1a28f5ca12b16fc819508b86ca418a778cef10a32173c2ea908aa11b19d43e144bf8cda) (ReplayFast.packedGroup 6 0x496e257842d07594966011806d016d495e16b9240a4ab33842af8ceaa4a7013c0258b84a45318bc9145251a4a2318c0eb8c4aa4a307940ed8c349247013c4918c4a89ab0f9c26a4ce799ce33542ad8cdc99cf157c2ae8ce6a49f2ee42af8bb4a49b03bc802524b99b218bc62e5249826604e45f192011771491e0798118a48b1de428252439e8a01bc9065201828a4802920c56d0ae6484291fcc7118da104c5af523d80a201345ee523b81ae3f8291cc0b70056044a91bc6550cc213c421f84eea46b33642af8ce2a46715b42b9923183ea06d2917c543245b11fc28d522b8ada15c425283aa9e5f01d403f80e501ce3cba26ac56f0ae213541e5522984ae467a400c801100a02223fcc7f90ffa0222913c41f244b0fac1d4520d80864832911cc3317820afc63d52218296046a90fc56d0ade487c4f1439380d61d341c9521f93c216b44ef521d8ada15bc4cb89950b5a264a8c4c3eb2311486e2b6856f00e601c42e4520ba4161aca90ccc1d0aee31b2491c56d0ade247c49185ad1251466e072919aa0cf419c1435217837a269a90ac2e904e1484e38a86dea42307cc0da520f8272076c8d4520d81e602547cb520b8ada15bc904c08501061722903c4a7229543ae34090ea8dcb1b9427f520585d247e4901c6150b1148060788112a3ff0dfc1d544e9880a1172271c4e309d2199a8fec1ed039947ee0788145025147e60c581b0a3ef038c79651f5836a0ba40fa85a4842b0abc10a832aa3e716a483d85a2a3e316440fa8588a3d73b8c29c91eaa3df184c1cd8590a3db185c12651eb80420aa433286511eee0e6425e91e9829a3d12889c6932226199a8f3c69d0d4e199a1fac3f512fd1e063328780a3cb17ec10a82171dbd478e0908e26a3c31a2c7c251df8ade1a5c89251dd897610b425c5125890644928edc68908fe3bc28ebd0870d951ba615086910dd147560a3812aa27b1f6c3cc8630a1a301f409343f587ea260a3c0c53708161e02851c48b09d5427e0d28950a0670f2434b84ea8e7b1a2439e501f8a563b827a4c6e31ebd3c1e30a824a9303118c2d5863087eb25ec851854d0c3e1b2c3f286d707ea2602780c56f1e913bfe3a387ed1f091c9633f8efe8513079406980a70e4a0a22777c0d3050e029c392cffb0e492a1e15680f505cd29ee7c285d7062929de0fa81b894d316fc359497d92f6260c4be898094cf187c30284650c612996100831492fb29943f286d712f9299631b854d0f6225fa531c5ab04f618ca4bec3f512fd25e6123824d053602da4bbc6652372427c19849758c2e3c024b8c1f50b9125be32c82e092db180c363495185523c4c170814b02291fee0d78615048d1fde3c987b68eff3b947c243f58c0647444ba877f208a18dc51386030d8e19bc335863d0cd211941fa91d112f2180c30f833512da25c47c287e90f3218c42d5863503ca1fac36c87e70e5e0aa44be830905c21acc0d7869512a225dc8eb828509f625c40a087f70ff601ac7cf877d0e7225bc2808305224d289e30f85451dde1b2a4bcc33512f225b44be8a77035e18542c88309095e0b7a4bcc96d066a1ff43fc897912fa29dc2428615035e434425c858b073a0e8c1848111021e171c7e582e120020aac43d80ad006d1dfe30191d10efe25d24b9c613085e10dc2c480e50b8e1714044487b849e092c0d2820f006d1dfe33d877f0c061b1c7b8866b0cde25cc43d8a27074a2a1a513ca7b0676289a43dc96d1e0e185c868897c8eff0fd4301861f23aa19ec80f86c7066a3dc431b866b0cde299c531887b10f242541d290552066184c2e38a690b2229942d585450efe1b2c0a987e907f646e43d087990362165c318820d1efe0ec4231833121de199415880b12279474e2d68578a03f180c363833523aa25cc4b8861f203e1fa47c290a38d1625ba80fc2a90cf60c2417082e30ffa407c35f86030c3e1e648e990a312f9476632b86b2a3a7043c33d856d074a40cc30981a90b561a641fe86310cce118c250842e950719bc19c86c287eb25c41fa4a259f1e1b2a4b8c36112dd1276301866f1ee10fd627b91d323aa12744b8861f0da21fac36c86a907ea19ec30186c71ee20cd4335866f144a25f43559032944b19ec53182a9144a127c35782e2944b298c1548a830ada1afc33d869b0ccd1aa62328560893b0fd48ea91d30c06187c3638f710c6e19ac3378f850fd61b6419a849d094e1afc33d84f723ae1194512896d12fa0aa42b686a92065289635f8a8314c615b415486670d420b8a1fad1d50cf6474c27b86030c3e1b1c7b8863b0c6e19ac3378f850fd61b641fa84a5144a11948ebc5610a9225da512ca87144a2a0c8568a62950f25b44be8a770c2643421fac61f1f0a1fac36c84f712e2158423283f492e315042a485451c4a2a1a1fac61f1f0a1fac36c87e51f4a13dc4b885450a3215841fa846312e629dc30b842f1e0f0e944be497192e229dc4bc8f0712e529de4b8833b12a12896512833b14ed3c1e30f8ee302a60cd4286850f1e0e07f43eb896e9e0f185c3fe87f912da4004125824701663c1a8eac60323a225d2875c61521d540fe35f903ea3a7180c8e8850712e947463368f70a39f405c0de87318f461cc417c51cd88ee038423051cb81f603f4354c6a90d3e199a092c031005604948a751c9857e06728e3cf490795471609491c381fa))) (q (q (ReplayFast.packedGroup 6 0x6c283bc73d08fe153c83b87e4a6cb025405c515d85524d940798f1322ba0b8a9b2c2a912a206cc04181f3022a0b8a4b7c64912dd4276105909ca6c71e6c3cc857b043618ca9b0c5ab0c654d7e8ea812b028a0b8a9aec6090cd615ea7d1c665055a3e8c29b535b881600da9acc491081214ba9abc617086d4d561ff8f8ca6a71b0c7f287e0a6a30834123534fa68e46e29a6c1ff206d4d2e361872322394d2677e87232229457e30b91ed22be092a9a3c02d006205729a2c02d041625e23c9c6010b5a1e4c9a1471f867a07fc13e8efd206e1c7c3ef5087a10e3e123e6ca831fca1f329a1c5ad202d2996151833714c94abe09c92ae8ef7050c3bd527f89ee49fa8ccc0e52331468626291a092e719e44b9513f8ade44fa87ec6bf21f93f7635f8fdca107180c841533b8c064cea95dc3cf2575045e0a58116a22715bc88952718bc649c2002c051000946de09d91b688e30504238438380b20e0a77fc68b1dfd4d0603e916ca58b1afc962529b82664a6a949c5e32525049603b8124a35304cc8d450ed81e243b28e7c68f239d407e290901ea67b0a9499e51e18c3e478294ec13b2539025e2138096a5570f6c955530b88124c2a899c1d5226549260a09248821304e408451b383b646ca8e4c1df2391148e2a08522a67f153488e533383ea4cca982c401260945660879158a57307cc95c52e583de4b92797c5e31e5d3fe62f18ff8a2cf03248b350e983e243a2522c6031489425633c909494ab180c52a50558cfe41523e5c6870f951eee35d87ba8f57010c3d552a781264a9a8ffc3e323fd48ae1f6922aa15b1a048564f6583163d927aac0451ea93bfe1aa8eff1ef14cf61008355062935ee0b781731af5420e84191e0a6430ab4990533ba10e478278ccf190da54ce62e585d122c505860fb816085b7052c08d82db05b14bf61d392fd07554cde07280ba896719fc2c744a3894612cc33350f7836243dc0d9419f83b615dc0c4819ea66b18b422d53338b0606d2961c115023600ac96181ab1e591d5601f87550dc600341c6533181c64c22997c0df20dd4cb60bb8d4ca6570394213916aa65317842f88246a64f1a5427a474183f21d02992c0a3014217f2991c0e703f20a72990c2ab006d1c4e0c58712a63f3b7c0ab8036a14f1afc853531d9f2618d213bc4b7096a1a0c7a2426f84ee17c4137531b8c42097298cc7ed0da142f63f2873f21794c5e15483451e1d025e35e8429012a3ca404b5183a30610ba98ac4930a5d4c4e19d89baa6233e5c774837f0cce0abc01b530f8fb61e6c2be530d8ae215b41d551d38c02474a985c02f006612440ad8534a613025479653078c062a0a982c0b12607083c0525301840a1f5a8c1c6171e5a10c28c0c13123011c6e06282510e3504060809182a5ff023497f47258c261c9297fc0c901514bf6309858aa5f708bc2fe52f986f64b4297bc025003a05341f88088a5eb3e7c3bc8502a5e71d9403552f18a4a1562932c0e524c94bbe352869b23854bb615f8304849f041c37e873b0609091612285e9049d45660158025003a00c48ac52eb855a3d4a974c18522f61c1a973c02b1e594a7e1dc929f07214b962cf81cca5c7149429d52e187de0eaa96fc3e907954b760d8920303694b6e21680b6a5b3130409552d787da144296ac0d5082602a2969c08f01514b461e883b4a59f121429a52cd8e0e0612965c09301ba02da964c0f102514b1e04a8ef4a2cb03cc8b2518f80a2463a962c67d0552135a961c01d004a0222960c18f0565006e00d802301110b6607a811485930b641648666a2f73fec8bd52bfa36a042a7adc1131eb603d295ec6950d260f2a95dc05106f641ca95cc2c90369045e08b82cb05b6199a95bcf7d256b18a42d251a38272468a16ac2d51e81025e04b80990bf94ace26c92a8a5630fc40a484d90a214abe01d81850e0e1c2437b86e3001204223bdc5050ef60c128c2c3ef230947e60f491f8a34f00ec8d352ad937a264c19c8a10a5570dec2ca83b6a553052489652a781ba3cb2952c43d089217f2951c3f108ed4a861e7837b076a0e3494fc7530eb9112e22584530bf94a7607782bf020d44d6040807f075600d40da44e1807a04dc02683e1226903f627080fd02514a6e0ef82ed05fd45960a691649e4302047905299805a031294bc1d5031206823b0c4830a0e19ec25d40058ec23e7c00283b48e83039c3a05295807e0f647cf52938bea15b42b98ff9016e01fc07181b5048d4a462638bec8f2715ec3c9879ca51f2db42af8b6e995732ac2af8ca8a51b33ac2ad8cf2a517046408a82d7029a1aca944c09b1f2d4a06606855f18113fe62fa928096cf32d45b38c6b187e2f640f3803901a204fc7fc528798e2157c6395285a4da307463382c1174d4a0e0658b94a5030934939824aa4ff19843268387092e12ec90f527d894e49ba931c2bd0276041a930d261198a0f5c6705013a4c6404c6195133858244ca93dc14102722ee293cc0dd01260312938c5f50cc615b42b9864d0496091c9069270a4ef034493ac08f014d49ce2b6857322bd49c617181b4a4df05140788114a4db49b45d582bb174149b615e82bf184149ae61d82bd174549a604181ab0235499e646855f1925499621380b6a4c707840ed8c18a4c30f7c1ed8cb8a4bb4974370525f81a203645b6517b8dee45ea92ec6f70215) (ReplayFast.packedGroup 6 0x519e5c09074a8cb3b947db546386c22b0a113c22701a6088a847cfc7211d51861fc9076a8bf0cec4da536d9d7e05d46ca44eb86b613aa88ac54d222939e630491d09ccf0d6436847af9cf2360412b8e668c8307fc3d7431984020d6c18c44eb8da21b3c2eb8640893311ec27c849888cf193c324936d09d5105e233841701a618d2a2ec36127e5516e2d687caa8b30d6c7a853c78d124f1aa2bc61f0da1191e23d84f90d760a9409086910c8d51561a58244a8a716b4a1451f3878e47caa28c68b210d4fae31393eaa89f101429b544d8c064742a25c3ff0a6d5126219853e9e330d8c9f9432d868a0cb23e4c54f1e321f22a23cf8f1f09413e04d904e9fcf187c7f3544588ae510e1f383caa81f026c0ad515b8d2a1aca894c4450bf940be307863f0c6e40bc80850799f1244a436787850c7e503a7ccc7911f32456c36887850c6e172c83c416581360592a20c549287f1a243d8543d8cde437a778c6891de140b62a7902c897f151425f47c1854219d43e0543b8906141c2775439805a00c40b1426183d6064413081c8847308e499854378256049c34a91c2a86b0fb4023805301be0582a19c02b00fa044aa18c34f224d4ffe77e833d03364ffc3ec4fd184223f42a17d35d285b2e0485253f181da469a8c3c3f90bbd07560ea9186a7b7198c9ed4f3f8d7a3cfa9cac613272947ae01491eaa3b715148ed412580de04929f0c34b27e1182e338860aa6231a1c9f04fab8ce23eaa587c603161d447e306911ea573063c95c4eeb80b24c4238dc1db0e351fb614887ec8f0704e48d345ef8bde14ba2e6c47d21ea1b0c2e685cf0f861e0c77544e98c5213a23bfc6110efd50ae19b8a5c882b035c20a478d8f1a1582a14c61d0c61509e1a88a6ca84b1b6c12f5019854a4062a11c205062950861bf83a88a3f1cfc7d2851ea83f19fc901541d88ca181431a541b8c3e18c2523c605148d505635e856f0c563cfa7ebc6bd1fad446e2a290de94c70d549f947fba1d6298c3fd46838d0612d425c839f2829147e88d851e8fc71aec31382050bbd190e10087e28a2f190c28b94198d76080430385dea82f0fb425e541582220222a09c387097950464b38337132d1fb610482468e8b1d1c3f687450f0a11fc2a786d30baa147a2fdc5fb04e5503e2a29010a30f06248c381a0a8170804a075087854a0d5499c86c32816421aa07c61f1dfd503611482370bf94c0631393008737184c1fe839b006d3c1e1068f0687370e6c2175087a672421a2e9c47d0ba5502e3e985d71e3a3de2a04c52d1fb9501e3f294058dae4292a01d339210e175c3645401854a0c728abc0fb02591b2636483148eff0cec9a945d3a2ae17342e9877f1ee14cee30f933aa7ff1cb4161538b86ba484a112c60504fa4e2c11250c58aca431485253fd878a0e12162c2c50fb14fc614893f0a7f7080477f53f98062056a9f7c48b0aae4fbc78150f58fb21f4c3e18fc721e94fde8e1812c81ef122c29b93f701ed1d0e3dd8743202d4fde1ff853ea7eb0cf484353f38c3e420a9f8c2090ff54f7e100833b27be3f9418a53ef8d2e0f2481993eda32613d28abc6b50f821f0c3f287d922ad4fae1b18f84a7d30d6c53250818aaa42028b1c3590c4e08148b153e7a64a056a9f2c27d0c6535f60bb8d7ca7ab0cec9ea9102a7c717c41255157a2ae3dc29add35926b614ba9f0c6230b354f7e19d91028f9b0d5c3e653dd83d60a729edc64d0ada3d5417053d985d209ca9ebc9cd0716280a9a9c20126a54f567f286c0859b0b3433353d38a7e3c129e8c04500860b9a9e7c1531e054f361e486970c5247ca9e5c627210d1e1e0aa85530f0e146a58ec55516394f260de859aa78f153c25f477f8efe1f4a9e2ca092787429450153c182b2055c7cb539ba64a4e6a9dfcd8902de384a9dec3fb08654eee1f583ae8f1f1e643c753b9808e01142c844e380b240f42718102a76f17cc33345db854a19b42ed53b587c24bd27d1c2ab1f454ece9908666a76343ac50953af8cda1ad486bc47b21ad4eb620285328bb711ec2ed53ab8d2a3ab29d4c5ab05f61aca9b3c67926cd476632791d8a74f18b422e4a598e761bc252bca570b5a29629d2c6930b454e8e32886590d65176e34885daa42706f43de42f782da05a428c85dd04b90a9e0dd859a83830bd417b82a7009e484c0e0441588ce034431a85d508294e868df83f4a73f184c2c650d78ace435a9cec0f50231406e019803520354e6e080815aa733102c2049321006e069417053978916199a9cac03507364d9a7ebc62d1fad4e4e04a8162a72300ac08a47f78fee18c286bc68d0f85096e390879904b618cc0dd90d6a71f01140208244a71b05544ff538b882218d29c4c02f0066056a9c3c38107de0e9a587c6050c022c3a9c2c3fb0869440601981648d031a048804d759aea05bc6fc532da70a4cb4705538582e605bc6c14d7b9af6380c0bb8d4aa7074d548b55381829645b29bfc20d05520d2419851e5a3ca1e04198458b8d02162a4bcc979012a09329bec7f70c654dee3108632a6f316fc9bbc6930b493c266c0816f1c11162e30985891e12162a7cec02f1f394dd633c85bf0b4e162c2c783e306fe184c1d3537381ca4c225a4c5ad16914dc6051809508694dbe7ac936d9eea13d29b5c431086a011c1fe5369a3ca1e041994f0983523c229b3c59123e2)) (q (ReplayFast.packedGroup 6 0x26c0798036987f17ac2fa8271112e32d25d7c263056a260c5a385eb0bea15bc2b9836904e207347958083175e3d149008c0102ce2f624c1ca3113052f5e10086c895832a440cd8a28912f15bc2b981ef0399098e51894d5112e31fc3318c3f168e198c326826317ae2b0487682e295830dbc62880d7168e319c644826317ae0dbc62881e3158215b455d86090cd62a9c879872726a60a1a879cb4718ce0dbc62881e321da2eac455c13b21e5098e6448b4718ce198c2b6856f0ae6193402682ef026a30ec0e681d104da098c79581d303de2e3462882e1194603344558abb276f52842d7828a99132d1c2b78573056a322461d81cd03a209b47958083171a4a149368bd702f63d145fe526d81e2049a644cb4718ce0ad42b6857305de2f5c6448127010605140da926c99130ad45a38c670caa15b42b9864d01e249b491981b51946021c2ca8c8929561aca44bc8971462198c4c1908b26fb266c938ca1f06722712803d007161a50ac560489794622d1c331864d05c2225c2b1c6630ac6271461fd08b13052fde5e48bed0b2a2f722b1c563143e0cec4b545638ade19345a3866305c23cac0cb82e328da19542f586610bea158c2b685e30ae615c40d58a5d049649c4198898304e6024c01b90ed021e2fdc4e28a1f1426279c335815514023c0c9db89f50a82191c5054bf797e22f0c1778bf694bb15b42b7827b05222a4454d8a99299e1824a518a5c912f15bc79585eb0bea15b42b9807100a6225c0d9829104e529769be935c946353442b7857304a207442b694d5037a30fc1b7836914622c1c5868a5d0cd6065c3c98b0a946330ec61a85f50cc60cc4a6d8a3116b6087c4b54a3198762d1c61b86630ada15cc32694d929ba0b8c0db8a3104363062a6ed20d00da4c22a6dc6630bea0cc45a38c370bc6092ca6c86630bea0cc45a3864d133642c4426920ca9b30ad4921926aa9af17d4331836f06ea0caaa68d4d5062615bc2b9825103a206f4a6854d58ade286252ecc19168e17d4331856d0bc6193461d824705c22972a68c367187d2d1ea61836d29b25344a6a8351168e30faa68d4d10cc60dcc2fa836d065615b42b78b07137e2d262d68b0a968f536433183730bea0db419585eb06ee530c138856f29aa535c63f94d529b206f42b785eb06ee17d4a61836d04e2198c1b9832b29a653445a3830916920ce4a5054d9a9a215b42b78ae315ca16b457454d786a2534aa6ad4d10bd60ddc2fa94c306da09c4a6754d3937e06f454054d18bea0db42f58377298609c43568c4b18c632d412a8982a99f15b42b78a95153216b454854cda4022fb2a65d49f18c5454e8a983e107be33528a9d15319d553261ea83d319d5489e2b68571244d531e670859518894c3e304866b261e4292a62c3db07c232f2a61c56f0ae647f2a60c5771856125c5d054bf96d22dbc24b8b52a93f527c50e4b498ada15bc5a440bf8de602fa5d2cba518b5509ea138aa6a97b2bac54f8339158d52ee4b594b9938a0cec50f401b80363cb2a48c56d0ae65242a5bcc2916b2104c61254b58dae408a52ed00714ba2b02803d007067a0cec55354b396c6320c2098c8c85a706cc169824a96ff2f0c0b78b7e97e72fbc5f9821d16ad52c60ef81e3183552be1c384ba975f308c63582bf175d52b621183a8a95715bc2b884db079552a660c85771881529e2549492a94b0cf480a4b4996922d1252ecb4503362972a50c56d0ade5282a51c6210c3a2a52a50cabb0b5a2af2a4fc56d0ade527650c85ad1425526e1a581b2a93303740444ba5974a125c62a54978ada15bc8b9c08122e552563358f9494af15b42b78a56a9270fb498642338ada15cc119949183e206ca925d24b19e1523e12581b2a91b30b42bb8cbea917003c084528981f24a22a44c13f20ad395e15e82bf1cad40fe33e93d1207d521e27784f10a820ec43cfcfdb0f3e4c42a42c33d10014d6e30a85bf22e90b1616286c2a64f057c0ad8485005a4d6a808c48b264d1e363c68fa50dae404431d9044a90716b44df46418c2219029a2c615034e4d12a40c05500b213d2a3fca1d0a9a281a9b7c65926dd427e9bc86150b7e1c4c8ba50258a0e14fa7bccf970d7a19f43338491090a427c01b473187f60e649fe432d85520cb2161c1472259089e3f2873f0fce1cb43f4871d0f36183410082a3066e19cc0cd911f1ef2088c1618227058e15f41ed81e52049166e398859aa8fb189c36645db86aa176a861c35321854366062906f21b11d160b48d8a8a3f153c23f87450a3e0c743f285d70da54ece1f283ca881719f435e85f308164eca9dbc6bd276e14da846c47d21193e9e2b286091f4e408aa3dc7d30d8d51e607291a4a8cb51943e9460ba0ea2e0430551618e8e1f7c36346cd8d9a51e431e9160a8f33e1431b86cca8ef0cec99e547586aa4782a39c6030d8529ee3458a7a83db19f438981c903da0b82a38c1f503653bc623f854f1de1451608c924722891a061a4937f05521a0482d8975270151be04a80369fdf18247f753978d7a4e5a7f2cfe50d8551b633e804500860b9216dc67d05c20b6c1734fe59fca0c6a75ac55d1d693d3e7a781ce9e6308341a48f30a8d7002c0ce510782aa441c322851aa8d350143db46c186761b047f29022a8cf065ca17542d8c1250b42bc4faba8ce3eaa538c36114e129fe1b1835b14fd) (ReplayFast.packedGroup 6 0x4ec01d86630ada15cc32682e314da0bfc8db873901d6002400780ed1f3e1ea45ed873316d23314053821928e129b62b6856f0ae63cac62082ef17b603e40938083293522ae0a788ab18d929760a78c6d020a08cc62a81e3027600ec2b68573246606dc1748cc5043231048c78287196e095c2218b9094af04ec1824a318276077c976414f829e0db465288c982f205d46608447172122560f2918e91234cac65f447180ee049a1c1c26720dd053e0a78c552986310401d804f03ae32e446484710d5e32f20a7c14f172205d452e41f781de22520a7c14f0e1a530c62081c50dee014c0fb8c2502720e0c02080931f2e03ac05a8c830e070b040834383a98631040a7870d038a07dc6128b6907060dc464141f780a607dc0a78ffb0ada15cc0229241036643a415a821916d245ec93a8131180a4a245ed4383844244ca0e2ccb90ada15cc06d80cf01aa31545c88b69016a43a40e28c83184a0864899414fa98600ec620804f14ae2f6c0988a3111221b840a780d91971053e6208a5717b604c4518803b009e22443708383029e03445b443838eba0fc41f283f3197a32dc66284c70b2a0eea0a7cc4114ae2f6c0988a310076013c38188910dc21954331865b0ade19340a78cbd246e0e0c65b8a6d2315053e6208a5717b604c4518803b009e1c0c44886e1020a1984326814f15221304288919b09792a460768131024629b61788ca506d6035c62a489197b629b444886b1198a0f5465b843f088633040be8b9091230f3432a86630cb615bc3268cbd07a648dc4484a6d99720f7493086b1197929761b58ca4919318bc4644a5798820ddc62a81d7009e00ec3568cc50e6604e406b86e09463076c464c6ad1989231602781db0dc106fe5d889831882198c2b7864d05f606fc11981bd184a0b9415f8994837f04fc0df800317b506fe87681be915b43b45ed41bf85f608cc0df82eb06de3292399c3cd298a0f5438ad4ab196d08ce331864d04660b8c93941bf976204ec0ec8c2503120afc0df87150e660bfa1d9c23f254d071604991f68007000c17781d9060502d604980b480070bbc0ec804f0caa198c32d856f0c9a1ccc39c87010e2a1ee40e28003002a048c260817302de33045c88447197203647cf83cd0765225609c810687670ecc448c383196d1ee60ec82ef037d166606580d7170d158e0b3816916f5098e2b1859904c60d3c2fa85e3112a2244919835306ba1ee454082911192091a448c56d04c6166444a88ad0ac60d3c5a3856f06a60d745408aa7137e22445a488c48f73098c1a78563112a16641ae8353150222442b789bf154e15b44568b471486066c5a487b8915b0d4c58348958ada284c131817104c616641ae85f50cc60d3c199832b0ac62d1c44a8a6d119222b4a508abe919317ac2fa88c8912b098c2cc835d0ae6158c2b68663069e17d41958347036e0ccc5a385eb112a1ee456088ad1193225c85748ad8caa1934359919317d922562b985630ada198c131834f0bea0cac1a381b706662d1c32a864d0b561acc8c98a3103362f1a448c5eb0bea15bc795927304e1158e2b78573115a07445a3859904c60d3c2fa856d212e232452b82eb14ba30d455e8a9511222a4444a8a9b15c622b42b7857303a2098c2cc8a5705d60bb45e48055157a158c61d4ae383c6198c32682dd17462e7409d85af0b5a417255ec59906ba098a52ec1970b32098c2b6856f292229741a88b0d137e2c1c5858abb8cd61e4a52bc56f115a15cc0e88b47186e17d4131834f212e295c2cc48c98bea098c1a790970ade15cc45681d1168e16644648c3714af0d4ca6948c9968e098c2cc864d0cc60b942b78573115a074417682eb21da2f22456c263069e2d1c2f585f50cc615bc2b9864d04a222b481c827104ea0734795889703a60b84172834b18ce4a9c2cc8263168e532ca4f88c89463295c52d48c98f72305c5bc808f043a3bba456c263069e2d1c14883751159231663d922305da5332456c5eb0bea198c32693db05c2524413847b9983a30cc175889718311666574859929ae0dd42b78ae5115a29d4312856d15c62bac304827b168e198c32685ad0c661ee43db87590dae4d74811819705c252f2456c599168e198c3268291146e52441ba94d705c252f42b68ae3168e198c32682e1157516665748aeb146215bc57288c5119215b45718b470caa19342d68c7b18c6078c4568f2b0b322af43468ad70d66141c06b886b294e2b441c48cc4915b28c46318263069e17ac2fa82711896095453a45998ade2b9430e856d15c616b40dd8f2b0b3222b43ce8335296928c657585ab146215b4571866b0c1217ac131834f0bea225c1388a750b560cd481187db0f361e649ae85790ade2b9431288970b5623144648263168e2ba4319863103ba09541eb8add291230da5d7c61d1f292af62b68ae3168e198c3269223173a2a7a131c263136128c651888ad8ada2b8c5a385f50cc6178c32688ac9577405454f4a318ada519c57148ad848e0b8451b94a5153d098e13183751159260e2b7857303d60732456cbaf1306098c5188b4718fe32246358c53187e308c7c8803d027e035c45690cd069632d2456c56d0ade2af455d88ad276d32264c18365191232d650f856d138a284c4b5866b0efd32261318baf0696266a63fc5eb0bea15bc795836904e1319e02185730ae2)))) (q (q (q (ReplayFast.packedGroup 6 0x2f8a1e6cce319b2000c2b685710bc60c042f9843507520f341d68495246a050454d84ff1ffa1c2406c818495373364001856d0ae2178c18085f3086a0ea41f183ef079a021c04283ad092a1ea46788a9b03ce31d42b7857324ae07348094ae396b2495c5af4a9b89822b9c91a856d0ae62b8c01c8a9b24ae06d45af82b50ef52b9e964923c95c7050406c92351fe91ee626084c723f62f7a180c0030e660c04372c0d919b10c065718cf10ada000c330864d0dca12e48ff927b0e662b8c8a992350caa338c5dd8ccd007601441808c0f0e2a13c43dc8b0686030c045a392d900061ccc91a8ae322a61b9493d87a9081a3364573850319c52c1e2b6856f13de2c1c4f64b4782ce2f92583c5b125e91b9600187330bd617cc3728011241a29b602c845a8dcb0c04001873315c6454c91a8b4724ae2c1c924811b2402125453686e5182d29b6001873322a629b45a48ffd0a0a2f8c615804d007a07843714b4982ce158c5ef92cb081a46ba372c56f181a2fbc5e1803d03c2013437284c1098e3df46034b0786122d1a0e2c055038929b600180470ae615c4536805501e22c1a5a3cae314ad2c1e01b8093160d0c06001873315c6454c91a80470cc215b42b985710c9a0214041806f00fa04bc98683a90d06125425c9201036a0c02583c169173d0c066788ce3185a0c045f24ae38ada15c400183ef0752103497084950e6648d42b78ce302822b8c7be84c119b22ba61ee846d1fe613fa571cccd19c6000c399923515c523262b688c895c70f4c02881410ada000c1f787330ade2ba42e481d303ea2b8c6144ae98ada15c400183ef07521034970849507a605042828ae79ffa46ba571c03d1e912b861e98f489583035c0688b5c957f532466583e119a52af6028804f18852a9e09f8c72953700f401c8b58952b03649414a91807600f45d04a6d982e059c5f64a5d99d64a446694a578caa193435948c98ade1722456c4f70d6522ae0fd8f5691230b74919485383ae087c12b8eee826304c49f847b999c6131c5f246c386761b0a24dc47b09351ea6330856d0ae219341d683a907da12e2399c56d0ae20faca5647178cd650b238ac05501f2093a380c5eb0be6116a37ac56d0ade4022378c5eb08b9138632a866100aa0164278425380a643c2001c0031762094c456447186963cb2208c4a70a7d0c06270924484b3109c29f425380062ec40b3816f180a00445c841c581e23e5a0dfd3911e59053e965845a826b0c247a24123826a0bbc3dc83030e2e1ce2067c4f10ab101a62139336802b129c29d401180a6319a004c56f0ae24eca001c003029e31b408281e303be31541198c248007000c65c814f18da04ec0048bdb01da00545b48069020e1bec0088711019d01a60a78c6d0ada15cc15a82bf057a3094641823f036d00560048bdb01da01340018cb9029e31b409d810500762d3c2b6857301aa004408382b5057e0af4612823305d248cc0db8c5518823314930821905de18bc7b58ae1233e2b9c208825904a63e9a008c0ed009a32e40a78c6d027600ec2b785710dea1bec3808f9f079a49841e88cb70796130409182ef112e3102004c0031972053c636813b020a00ec02a801100d21ce437d80d900122e4402586e10e1a071461282bf253a041c60280eb002a06741278b69043a31540df8300849f15cc2b8804128dd07160018cb901b200ec008814f18da04ec0048b9100961b847fd80690df6015408285eb0bea15b42b98571008a08cc62a81c5056a041c075800f01de00dc602809516d2029c10c94711eaa331462082730c5e095c4bf41c5829e04141198c55009631b409d803b0ada15cc1749233036e31046628219245100260018cb901b201a437d801100aa053c636813b007615b42b981c518aa00246128045251230140778107056a0af41749233036e320c6208cc5043208fc4628b691ff60b8a004c0690df6071462a8003197203640088055029e31b409d803b057e4a740838c050012005494486e100821c345b4821d0339071602a814f18da04ec0828233184a0afc94e8107180a03ac238928880d3000c65c871100d2033e06d80cf038a31545c88c41039707ac13281ca80d300ec0018cb90022053c636813b1f3e013c620814f18da15b403482e9184a0afc4014069820a198c2b7864d1e560b92008c3cd07ba0f4438a8cbc8007000c60280ef029e31b400882b500d204ec127401180063014077814f18da04ec00881070dfa1cec034814f14ae31b2171c08f01a6029a008c003180a053c63680690276041401d86550cc2198c32d856d0ae6193415f82bd184a320c02282332466009c0db82e9047e3154662821918822da4069804f24ea1bb4371918f0e6632dc22190408007000c06880cb16d22e440208053088e4a24660817317b5000e0a78c6d00d204ec2b6857300220ad415f82bd184a320c02281b5004e06dc174823f00fe08646208b6905c6029c045808d1f2e2e4407c906f17b6094400142e38dda1bc43948a5c80d315b42b781d303ce33141f985c88023232465288ab0dda1c9c171836f029e0414331864d05ca3094636813b18aa1ea4008937316d1004601d821d014e45ec429801100d21b823d4c5f50bc6224412442e3829e04142b685730466315417181b705d208647978c41050e094412b906f17210b8e0a7810518da) (ReplayFast.packedGroup 6 0x6001800107de15bc2b69009000600041f7856d0ade41a400b8003011e489c2b6857100020fbc1d4842d24be4b8420684af0b5617ac2fa806519aa2ee45b78c73188e316c01d81e3009e02ac673800f07a2332c2288b9704e6095c1fa40ab94061c5c50440658006023c91380010b5615b40558717140601940a740ab8006023c9138a090156053e2af8c5880cb000c04792270ada15c400083ef075210b492f840d25c220bc501882b19ce157c6388b6d03c6003c1e984fb198e01944f640ab8006023c913856d0ae200041f783a9085a497c20692e1108620fc5048ce70abe31c45b681e3001e0f4c27d8cc713e6019622884e7172a05bc5ef4017912e000652b8001002e33ac0ed94c3188d005e0008a57029e000400b81db0156295c001808f244e0c04622855f00c90c06a618a5685a717d42b685e30ae6306c169924080cb019403081d30ada15cca618ba316b6404c92081b3056a0864974401781560004032806103a6295c001808f244e15b42b992551782005c92081b3056a086418092e916f10e0e06f83828603295c000814f802e15b42b990e929864942055c00114ae495c00bd4c32025000652b8003011e000400b84af029645b4606816724de2f8a00bc0010156332c00b8003011e489c66a80d919d649ec5dc803b231e3d7a055c0170006023c913800119aa036452b82fb22a615b42b883e323fe0ea4257840d085a49ec23687730ed2209c37140178002000c047922722a615b42b78ce7029e2dbc00b8f7d23fe139c24a84af17c646a4927401794ae0bec0a7877300022dbc001808f244e335406c91530a0a332c00b840d001e4c340558c0d02ce4b4c5f186ed0dc649bc93d400f8006023c9138495095e49ec92786e11ff602a400791a68157000c047922722a600040a78b6f14ae0bec3b985051996005c2068cd501b215b42b98085010e0e7c8b6927b0dc23fec0558219036630ac110837324cd005e001808f244e335406c856d0ae20eb41d48495095e021493d924f00d646a42708765234e2f8c9408017225a1304968414f8006023c913800119aa036452b91530ada15c492d842d24f6493c1d683a9092a02041f1850509c245ac94040018006023c91383bb0002157c52b8003011e489c8a983010a0a05042b68571029e00ec370806b1ff61bdc3b2877d079a0eb424a87790a010f36001808f244e0c042af8cc7081a10b45b680a9001e004c08484f90769053e000855f14ae000c047922722a60c04282814105f615b42b8924f095e496c0a583ad079a1dcc5b6840d000b1b847fd92d28003295c001808f244e454c180856d0ae2000420683ad000a053c2828141092a0bec3b98ff4829f023c001922722a60c04000840d0bd617cc0a740058006489c54a92cb24bd00060478003244e454c52b83010a0a050417d8003244e011c2b68571000a125498683ad00e610b492f87730dc201ac7fd876b08da331c5b692d3181202a497f8001172a131c9448bde8ee700ec01e803915c62d4a282d4c3157900160a08003244e00143b9877908da1da47fe85048ef313040a08003244e331c02884c717be051c8968c0909c21ee45da47738006489c1ddc0c7152a497c04992da800b050427f87730eb6001406c80d7152a331c62c83bb0396531a002c4ff0ef22ba40028cc68603000c04792270ada15bc2b883e31efa47fc1d484c1092a1034216830124be2972180c08f000615b42b883e3075210b48ff84af244e339c2af924f06022db252ec14109fe2ba43be8b6d0072209c03546eb81d604a2270c0ef234d0f365da916d18110c06001856d0ade3df48ff84e7092a46a45ef408f86022dc418083cd00060fac04786f51582225c54d81410ada15c41d4840d0ade17240e981f509c2156c62e8c49185a33b4027821d087e3dac1e98ccc89c317d42f182490ade1bac2708a048dd730d460c821d12c1138601c8ac1028215b42b8800307d60ea4206930d092a013c7fa83d309c2485c2f585f5088609cc4bd44e198ae309c10e81850dd602aa047c3cd060215bc2b984e100fe039c0e6808e89c32a6c0a0856d0ae2000c1e683eb07521034330864d261a12e4180856f0ae613845608a5d039a074c5b88c5d16d248dc7be8abf247a2d3c0088b4896d30f3400183eb0c9a29742b78573039a020c330930d24da12e252ec4e10602023e5b8925106022b0454d81410ada15c400183cd07d60ea420686610c9a4c3425c80470ade15cc01c8b87246e3df455f8abd0dc23dac7fd821901524bfc045808f14ba3e5c08780f3036e2fca52ec0531731138654d83010ada15bc4c18b6900aa016427088351062207c5fb8a5d098e16c45c88b6a96d3260c00183cd07d64c342b6857107520c040238b6916e22e464c18a9b028215b42b88003079a0fac1d4840d0cc2193498684b90ade00e40688b87246e3df455f8abd0dc23fec05492ff011e2e640088c0e970f034401c81410006011c0e2808b01523fec6788c4907c223125b4c6610ada15cc0e990130d0606d25a7c0390ada3dac3718219043a1bb47aa92d317dd2d2601c856d0dc63dac3768219043a4bfc7aa8b8295cf07940ee81e31866495c63d4a9b80060f341f586610c9a4c3425c8ae7172e05bc54d4ae7879a000c1f586610c9a4c3425c801115ce3032583c1fb1f952b9e0b38a9ba1da)) (q (ReplayFast.packedGroup 6 0x45a494e410b893e12ac33340ab821626dc4e080ab137e42642a08160815719a433e8987138a19ec4da8679137a270c4e080ab0c3e39e43ed87a10f361824326864b0d0e3ecc2d68f9b223e3e544ab8255274105864e189c50cf226f433d89b51cf21f4c7728fbd1339042e4e289bb138251043f286d70cf619e44e189b51cf226f205ac68b133902ae35b89b30716182c7d590450b5616b43ec89bf0eda44844db868908f6126c15c90c480c714fca25853a80c30094089405f808215cc2b88252801f00041c38577295248641778bc680070344065800f24be2d440018b55088e05cc5ba400381a2003c001925f002e2de40658b5103962d6c2218b6b0b2a0184029928900bd0186000856d0ade0114499857716b1017e068800f01962d4492f8b57088e05b45ba400f80060364063800f152a02d4029809303963234622805f00c23024032816b195101862b9856d21d230a49068bb522660864998405f81b2003c2b980030ada43a46148a95039631140c480530082024c7cb80eb016a017c03080c70e161c4437d80ab17be46b403182ef19520dac63840ab991a01040e287031769018e03080c705e246b2007c0010196003c0558b9306f6000c00b8b9f0ae615b48748b830aee010403180c70bd617cc230810b00aa05841f892b102921254044839103d61d445c2875b25550586020800f0ae6000c2b690e901962e0c055810b0e2a2e4c0008017173e15dc2fa86630ade0584a618371170a2e3419892ab0b2a1d744df870d252e0cdc0cf41618006005c52b410b81962e4c0008003002e2e7c2bb86550cc215b45bd810b07e22e5c27884c713d9042e0658b7b0002000c00b8b9f0aee15b42b7810b172e48dc2638b250b2a260c5c2410b81962dec000857700060184063856d0ade260c5c292ab0b2a1d8c49a871902c2070c5c440ab8196003c1f2919b1731003e007932b088e1c545f2817319d9023e34582a50a3d003e0498003002e111c007808f02da305a047c573000615b48748093088e110c00780c702da072c00085f50cc615bc5f88bef180e4aac0c480650b2a1d8c1998c01137e1c6413183592365019613380c4801f000c063800f1825005e1f986f4801f05ac06282671961000e06b80d90b322b0462c809324ca3172000c003002e00040328ac08003000c000922b29261254a5387a9081a003c0558b71029e303c023808f17ca0154959928919da05dc5cc408f80060004915823919e2042c0558b71001e524c24a91a902e60f54047410b80060004915801718ba02ac085817d0d6233c2085c1d303ca079c0f082d31899023e055800f0006000491594a70f521034a498495011e053c5ba84d516d5023e0018001294e48ac05585e30f5217cc21a808f02de000c00083ed0216333ca558be8821713545ee92b3180d02ae001800129261254007873301561c5408591a30df648ac1f694ab199a01440a48055027200ec0238cd907a205a47cf8b9903a65262055c0030e6602ac00781390076005c000922b05fe1bec66c8c5d17ca15740268ced09aa33341e88f9f03ca078c67886ad18e90bfe00780030002524c24a922b23022f92085c003000248ac60740ab801e04e401d80170006000491594a70f521034a49849501561ccc560810b06020eec383870905fe2d7444a8b6a8777000c0558733002e2b04007813903090c060018001292615bc2838f7c8217000c0558733002e2b04007813906020eec96680030002529c91580171582003c09c87a9081a524c24a86f705fe042c5af82b5057e48cc5ac43bb80060004a53922b01561ccc00b8ac1001e04e43d4840d292612545bc82ff25990c0600086b106010bfe7fd86f7291602a20bec1d300060004a4981e303ae31ec61b949700ae143c7e540ab84720c0417f8017015605f40f381e5189902ae1ef80aa82fb05f40018001001e524c24a92ae8603000c000922b19e10bfe357800084731aac000417d802e036406b8c58811f00040478b9309aa2e6a047c443088e333a00bc0170006000491594a70f521034a498495001e2dc4068817d199a08e40478c0e82fb000c000922b002e178ca5387a90be610d41f6844309aa52ac5cc8ced02fa2f9211cc003000248ac00b8b7101a20fb4a5387a90dea33c40078139007610341ea823917324bfc3768ffb231e23140f38c49298631d211cc003000248ac1f680170dea33c45b8800f29261254023805303964a24624920f17c9053e068808fa34644c496940178006000491594a71776005c11c8003000248ac0478b9902d2303a047c139002e08e407180030e660004a49849524560fb4a5380470cc2198c029809303963e5c0758103029252ac0448abd199a074c0fc808f234e0f441ea8ce0802f038c001873300020fb40238017286a053c0b040ab800602ac000414f8be617ac5364017801e04e40018001294e15cc2b690e91522524c24a922b250a042c37d8017011e053c2ae8c2d18ea33b40ef84d5199a01441e88f9e829f000c0008733015748ac66c408f80060196399800124561b9200bc0030002524c24a800f027215cc2b690e9294e4a1408586fd0e76038c399801700c2036454a8c710126072c17f8c4505d603141338ca8802f000c0009493092a003c09c85730ada43a4a53928502161bdc966400f80060004a53922b1775) (ReplayFast.packedGroup 6 0x3edc45c401f803e010c02384b709ee20e433d8761097a1214180822b287e241411c890084571fac7c486d90d52245200fc8390c06010c023801f11c619ec3b084bd11ba1994242944111c21f948ed86d70cde1b1c44e833527a1007e0218047003e150482487610601007e33d8047008210c423180450e4a20e430180430ec2007ca0d85ab0455007e3db87b50dae3b94852801e8457011c02184bd090a19943b08839008210c41fd84370c2e17840228725045612dc2cf86b10cd616b437285a3087e3972358c075003a01e414e8045111a219c13e8e488b3f01d441c801d00f20a74020859f0d622234433827d1a411ac641c8041008e19ac2d685770dca34ac21f85a28b3f20e402180470b3e19ac2d685770dca168c21f86b11b851b96490890d23b62462358c075003a01e414e80471cfe1abc10e8fd91d260afc428459f9072187c48e8909122e219c34482211e1916664428fb71169153e7db88548a0b3fdc8134501803a010c02386890ec22212275c6890a92475a255c20528f9126e19d86cc88a719bc9fa442d8086011419a90291fed0dc602180450cfa0d14789436b8542094a17fc7b105e31c8c7b9401d9082007433688491072187c403836121050ae645c846511610a0e1c58020848701dc03a807900f6200211dcf1d1dca153427541918fd21e64a0d4131808a011c309859080bb187c31940219dfa2e04779401f926e50fc484401d85fe114c00e867b008e010c3b08849008a22f446188b509661c942d588b1117e090c30f82f10fd21e6431884651171007603b801d008e010c2298761025219ec17f884900ea0084022807900f6017449e84b30b2216ac2df89450bc217a42ff8615003e0f2c30f88730262235c1b2827104f60a0a098c61f28ea4fec3f48799026218ca02ec8490d16114c33d82ff05720dc40c88867047601741a588d3066a228c33790868323212430f867b008e010c3b080450e4a164430a885f10b25184430848506d6064443187eb08ca1b648074371808a011c49b85910c2a21ba15cc45305720dc43f2804700861d841b5437190921cfc36b947708590ae63088077003a011c02184530ec204a417f88490042011403d861f093612ac19d82b9096616fc2d583cb02620a0e31983710f6904c60218041008a011c14182850436087c68b8d071a0234641e7804d026112ae424861f0c2219ec03b8075008a011c03c807b27f60ae425987250b7e16442d5801f0bc217a424f86310c6609ec138836511961194467449f8f6e1b5c363449b90920cf433783612675114e17f884900ee01d4022804700f201ec45988f70cf24dd447f88fb0b1e164400f86030c3e16ac2f085e90c2a2174229889f1dfa0cf433787db26761e641a78fe288a7212486688cd28be4fea17fc2ff214a2102216c8d5128a433477e88a8879b19ac82242ff90921f4c77282ff077722cc88e854d11e50bfe17f804700861d843e983719dca0dae424836b0aaa15344824301860224142a2890086d7447442443018a92153c48a42ff808e010c3b087d31dca212445a88bf05e3510445c42d380ee01d403c807b29090ae645190cd11a509a613a8f6704dd099e30f946084cb066ca17426188ca44f212ac3fb086d094e2b28ffe848717fc3048603277224da11dc34700b908e6232878c846f3f7c2ee91068457010c02386490cae12f2114c665097507ae09f8db2839716ac2c788f6838718243088866833b18445eb419190be21d42a4886280bb0a449c7405b86f601ac95d8765092a45bc1da400b809e012c70f8df11ab6016c02e81c31a22072c0c886131eaa07ac6ef8e2b033a37ec10e887110d2002c2bb8e23084238620cec0df27b906460258d5b1c3e06740c88e2b001620ea0c8c1910396070c688805d00b6012c6ad804f1be207bc2bf85811c32377c209885b043a37ec06f829c8323072c0e18d11009e37c470f8f5503d6377c715800b127223ac2bb8191284238620e5c1c31a22016c0278df11c3e185c30a81eb1c56072c1f281911c46002c47541cb80b6185430b804b1ab6387ca108e19033a387c0278df100b618540f58e2b0c2e070c688800b082623aa0e1c05b0096356c0278df11c3e110c71181cb0c2e090430a8ddf03d638ac00581c3127107ae0f783e922e1072e02592a71ab506461f283e31c46104c70c405d8096356c0278df104ca016c2f481911e56072c02e824501ba024c77a405d839608640278df10096356c1328dfb04a2016c003805d04863bbc68841cb809e37c40c88f2b1bbe012c6ad82651bf6072c10e92a71a21072e0c8886d10ee013c028879e838715dc70c819f87c650820c8ce1f009e37c42cf8e2b0096356c1368e1504ca37ec0c8862f033b110c711419191820d844a6405b8096356c02d80c10096356c02d80e11c46037468880df1bf601fc0278df11c3e07240e787130322167c6ef82491c560874438800b801618bc6fd405b9c3e2fac0258d5b00b62fa4229809e80b7012c6ad804f1be2387c5f58be904d2112a005c04f1be2012c6ad8be917d6387c00582610895002e0278df10096356c13281eb01be0a7400583771c05002e11e8d110096356c10c800700b60174005870f0dda029a005ce1f00162fac5f48219033e112c11582290339067e10c823b046e06767058ddf057606720bed1c902c3))) (q (q (ReplayFast.packedGroup 6 0xa6029805908b21504354884d00521564202845b266a18a41d3892b111e244450a83630fa21f9c3f2876d0e5e1b5c4a38363093218f487d89ac893319a482288ed085e3ed41c3849911f90e9e426802900b2014c22c8559080a116c3149335074e1414483888b124a1b543f286d71ee624ba282c3a7109a016402984590a8214147ed87e50dae3dcc4224505909a0e9c014805900a611642ac840508b618a448794410fca1b5c7b98942874f2134014805900a611642ac840508b618a42a08637074e24943d887e50dae250ca26866b0b1a23e449a850511d10e9e31e884d0052016402984590ab2101499a83a7120e222c36a83630fce1cbc87d88ba874f00a41d3859f0b1a237a2cfc63700b2014c22c8541109a1ec43f286d700521564489944d0cd623c4282890a874f0e9c40a858d88ca167a1d3c63700b2014c22c8541109a1ec43f380290ab218f442283a70cd6141441843a790324ebc422402980521b240398501074e3c148159259102a163437a8e410826344a37ac05300aa059c372c1691ab11b26364850189061402364c05900a60fec22d86291e0a213422c8541107a20a441a8fdb0fca1b5c40c944d12361a1c25f88448d63120c28382128d5317842f3845a8cd3251c852893a8be3192432784f08b3f014c02a85999c4205bc6c8458d80a601546c6816f1c2d153e1ad86c08a0b0ffc7da450180b20154283869509e112ce1ad93d48957016402a9010893f014c02a845f82ea05c46ad4453a89a1c8ca20418981f24344837417d831205f2226c455089a17f2172c67d05c910b626c90ba87771a9c34e91c286e3087c17142d3803a3c9a085c14d02164642002c0390009032601c80c90dbd0ae604a852502b9090e2418695201508e635f82a923bd088e34e86a70201084e33d84b883970fc48ce41c3803a4f049cb40c381363c6a03dc291221609bc7b2932880f3181c0ff827d044501de017910080eb19f41a482e0808f007432c866529024ff401b40458426030c052404386da4442020c03f08260f5c839401f8bc217c4126401d80ea010411c80470cd6182400f801d008601141848fd905be0a7c19a834b05a6224c46386c880eb090c00f88d8808f090c4068041003e01dc03a804700f201ec0e190ad1281070e0e18867008221541528045008e19f42c785ab048608e435a801d085a16fc42b41c383860ae411c833b06e2188413e849f008219f400f807700ea01e403d81cb12810dc611c833b057222fc8b090188573007400f8892838708e40208045008e17fc22f81c284870dc40204239803e253a115c27d2699010600f801d1126010446c894f04860c044a5413187f60ae2020c01f1296253c30182430cde00744498621008224c40988875045623bc8228465263904c600f894f0c06007444986211dfa1c7c3ed893f0f3218d431984650b5604c44774041803e0074449827b04fa21d4020804504710c0630187cc85a700741028201109d0ae630b84328397011402393b90b1e17fc9b0401f803e2102098c045008e4e7a00fc2d3003e072c0988839003a0ae443f8a6310f90ae616982b8826319a4336866b026223da169c1cb045600741b887f105a621e419e83010c2612aa169c839039608ac1b887f1003e180c30f82d31166227c345835f08a50b4e41c81cb04560dc43f8827d0c3e0114023866d05a60eec309858d0b563e52169c1cb04560dc416987f08957007403b807500f201ec3fc83bb803e20e41dd91030fa63b947db88990e3e22f21ddc89f0e3e23da180c01f003a0c04441885d113e19bc1dd43019072007403b807500f201ec33694730fa63b9418087f9077720e4a3987d31dca1f6c38e861f008a011c7db81ff04fa22647ca90370b56163445e4301803a153c427422b80820114106834723d9072e0e5836306020dc4115866f10724fcc40341cb803a072c4444301803e20e400e82b91102220c43f90750fa63b941dd42b9803e20e415c88cd115e19b478c42b986b2007c40b88390c3e19b484188068457007c41c8899113e19b49f941cb803e20e430f801d039608ac41c861f003e072c15c8301003a20e443f83bba8ea21f2180c8390c06187c232801f03960c0483a87db0f3218d413d8041008a3edc13e83bb28aa21521ddc8390c06187c232801f03960ae418090750fb61e6431a866d04f6203441c8603008201141ac84ab0a0a0cd41224301803e0eea0e5c603008a011c3f487e50f321b5ca2688db08ca41141e686310cd2072a15cc01f10720074a2082b91102221443e868b144e4f4c44342b99072007c30f8fb70c06010402288b111660ae483a87db0f3218d413d827d10aa08e61a38244803f00742cc82390fa63b9400f822b91023edc458401f84721f4c772801d003e08ac444401f803e14e418082390fa63b9441c801d0a02221c2a287b0860308e43e98ee5107251047db88b50086011c3b042398b3220e4301861f008a3dcc852866f04721fa43cc83010e4a20b2180c01d008a011c44088e7113a12cc85685ab27ca216211cc0470086166441c8f730ec218dc3d885410602412411c944111b9166641288390c3e167ca20801d0086011c3b085988b3f1194301801d008a011c3f487e50f321b5c3188635079a1b1c2d5827b066a12cc9c7888d04fa219a11cc9050d1220e42aa87b08457) (ReplayFast.packedGroup 6 0x178c2f98432895b19f41688666875f161c25683ae94b3296452e81e503ae399252eca591cbe076c73b4a5983b2079c0f18e60949b0af41608e4c948710944604a399cea3a643178e9e90ef1a2443b4a3786c629c251ac69709e121e61b2908b0e36085443c4a239ba605bc6b14a2182d605a40b38d4e92ef05a40b3816d1ab5001e1eb80068f5b08143d6494f8552270c15489bb055227144ce89450cb2194499f87e90fca1e6436b89c1289a26d44a789b314ce11942d583090d6613dc283890b0a9226da4a7c2a9129e26f4332899d138a4cfc3f286d7138251344da8651206a1c941d282d112e71aac25d4951873200da4a7c2a9133a2714a03933e929b1f647b9494b87d611da4a2c94506b6251e1a989b0928b0aa44ce83611389250e408833b10890b2e1658f40811f05540474941841224fe2b686150bf924f68828f6d2205126e100849a92773c7477282a506aa29ea166c67d059924e6100833b1dfd24de8728fb6926b03cc89d493387d646720c6c18d036124c63288665096924be2f685f708b524ae250853a88df0f7c23749178c564de23c7c61f0a921e3a489c02d1225236646c8916924b064c0e646a19e821a8425c4921946a0484526491d82ce05bc6b3478f88ca1e3a45cc085022622e248dc68b0d0e1a2456949198d1625521a8c35106b22b2a48bc8df1485245606f808891f726ec0aa89f68aa323b447d8b230aa22caa489c02b056524462d58a66921f3be4a2b490d80ae07bc044490b9e16515a484c2012801241e070906f06ca057a482c761033e090a47dc553163922366df8ea11cb2223447d4643854a190a480c6710af523fe1af83f491d70d6c47548fd94660d5451c48fb8582254a47cc33713360d544c248f7844223ce2bb896291e31a54a1d48ef8f9235ac10e8cfa91d723ac56e48ed8a9a152c2a38b1e91d70d4c58048db86c20d8c52f48d991b2236a474c03f007a00e468b48e791ce2c0456e8351151d239e4738a7906be2b12473c35906aa29ca471c35706c62b1a470ca8106c229ba179c68b05e51e266ed816f1ad1021e04380830a2110f62bb83db0f1109ae135843d0bf9237e1b18a2291bb0d8c53048db946e0d4451448d986b20d5451048d78cde0ce4a2848d58a9a515a469ce551d160afc6dc440b86b615340aa8f988813102420548cf8cce12d41c38000919b42f4a3a48cb85b619f404181f305b23d4a464c5ad223d231e31293c8872f0e5c28684ba8f5b18843d648c39f520722460c085216507ee0fa81fb05c922fe302846528510bc61789440917b423c3e948bb8546094a45cd417097122d6311861f152522ce10e927687030fbc1c083aa9163509c1aa835f14c122be33f84b8915303b4931458d86721632451c9bd0676284244fc56d0cf2199a3aec3450eb922762a2888f0d9e1b443c2912a913318548ba4897807604e406b86de912b053425492d68d3f40d434f9054912704847dd47c184220d9413a447d8d16223c3c285450d6e11f428c85d50bb21b4c3e087e4911f15143f5888f0d9d09e634982fb06220c3c17981bb0b52169413c827101be1fc2447c5450fd6515c88b488d9a4e088472c478f8ac21e3c318488b9efa116a444c27d26f5221e35c9186910b044c01881b0842f184c35f85fd1f1a085c9ca803691070e949b3488186ca0cca43fc6032292510243ecd2f1a36165469b487b812a056a43cc2b1080521de2aa81211ede21da2fdc5fb266921de2aa8f248d031854106834926fe06bc34089788a0b19b428242e381a6075c80182e2838b075c17782bd236d007600e81c490eb00747bc440b803a102a439c01d26d121c600e93268d070074341439b803a0e6a437c01d23c921b600e940889c700742714869803a4e622c5c01d0b15219e00e8fa290c700749904861803a4c7a42fc01d1dd51d0600e874090bb007443d485b803a25da42cc01d12e51e0600e878090af007480f4855803a44fa428c01d21f9213e00e914e9093007481e4841803a3dda41cc01d209920be00e8fdc905b007481d482b803a4002412c01d1ed1205e00e8ee088070074201480d803a3e821fec01d07f913ce00e84f2900f00747cb4801803a3b7a3fcc01d1e8d1fc600e8f38806f007401b4089803a02223e8c6bf0d7a057a39dc6270e751f3610f8fe08f93087c10d8cf68f73092c107820d02b51ea652c83048f3f1984a0980008f1b198432b865d0c9e4fda3bec01d07e23fa2323c54b0c8d173635a85cc882b181420a47798d7242323b9c35d21f51da60a691908ec75304000412383b2048a3aec2a9207d190635a86408a3f1a2428f47558cca4dba39dc6890f911cce2a290788e6319bc9ff46f58cd61bd22e8c5d100011c6e35f8fd08e330fcc46446c38c221b0a24fc179093d101e077926280eb0aa403a4045880e0112032c0df00c9123624687308e2f19f4858470f8cfa429a170c67d05c10b9e33e82e68017013400542f782d60bda112c5dd04491c2e33e915c8e1318049b1470387aa1c6a37ed3251e851bd635a90c48ba719b42e946d58d7243d2364c689210119a633e935e8ba3041493f40a9807e4aea020c67d150d004e33e8950800f104c3aa86ed0152001c00980408b3f0cf44cd458d8dae1cfc1518a830ba20c52282d4652089126600e83a5091213cc1fe80b1086d0e9e00e93c11e51)) (q (ReplayFast.packedGroup 6 0x8de2a38236858b19bc16245f78cfa21a2247c6bf10bd016e284848f0a161abc3558369000200fc6788c5d18ea32b40f2813f07b617dc00180e108864a8c666840d00b517de0ba8b98891f3c1434a850b0bee111c24784d315bd2fae5f5816d02f2300a5f5ccb302d6305256fc6a519822fac677816d1821123e2fb84431e0a111c34a84f5091e44e461945f78a161a9456f8cdd09b617dca1b4cdd86d24db40bc81731c252fae977812695bf136426886a506d21a5456f8cb914412b7e78284d906d22faa2d9cf630b6e16cc56f431786b60c5a66bc36306b62382664c17302ee3562662c16d02ee359a190c66702020c82660ccb902bd243e2238562862f243c18b45f78bda17dc230405b80a2016a65fc19f08ad32f676a8e890c5e3b7265dc68b13092d5634a864f1dd213d2378c5f30de12d465a88b5499731afc87f42ed85da0bac6f74ba187f6460a3fbc559080a4b3a2bdc7f70af51bce3798ba0996f08fc79b807f0365318666e8c610c5e33ca65acf871f1e0172658c5710ade17cc2f594449907320c720429381b2035c741428f85260a3c0444ca99bf6388c3178e2a994f36b46e5862f1b8d329609f81331c0132366ca816f1c4d322638981d105560b82641ce2d0c5e391263fc32506cd31e66dd8db505763692637c27d1115029e1ea80a6835b06b444c4a87913206b411f8a8698db187c48d8a25944a18d253dc6010c0e258a445ca7b12c510c61fd9197111610c25bfcb7f1b8930ce619816d02e63762635c0e120dd2f0e079816290e32f0c4384c67890a14da62dc09502be4c540ad426b834e164204fc26b013d2b0606b8ac0970f0e9c5c34c578c2e1bf262aceb702ea3642629c09510f64e0c0ae4b7f9d2e04ec72d4b79855e00da190c0950642056a118c0b116f2185c11885fc8b9b19b42e645638ac62dfa623c617086a12942194c458c2e092a621c30905c12a4662181691521310e6b281671aa931060f99084987f07d48424b5b888e388248ec9130f9d1b965ad891d0dc930d6242944e9867390c0b38e26838b044c7ad802b1e5a308a076c0ed0389302e1fd8fb494f716b44b2440194f6302c6ae40a588020292492cf2b124a0b92612c5e30be610ba611c5e30be610da4a8c3fd12a22ec260dc5250a79250e4a187f496f3198c3308b789833218c7a94c17a31a1172609c07300de14425dbcf5305be198c5db4c0d84ae3642540c04d1501302e0b98d98980b296459586e28ddb00fc01c86ec96b724746ec4b5796b605cc0b38e2e96ab2d545ab8e4703c239da600c003247a00047cf80a917661ce46538c2718de2f7415f929a976700045d98ba7027e02a25f8c1f912292fbe4c88a09067226ea5f6c5b70b6628325f5c15f14411c0626a870097d30fec9ab4be1827e3d825edc5e30bea09325ebc3051d2d2f1e2f185f504952f0e011815a8bcf179c85f4bb98bc24f8a21ac61708692cfe2b28567167d2ede12092fa976b244c3334bb1806e13cc1c24ba387b60f5476046f3827204fc3794ba1827204fc6d84a478c06181c5234b9f8cde51ca5cec03b007e00e46814b53a5ba45f45a94b9b834e00da5c8c17102de3612540c05115012e36028804d1c352e260e981cf14b12e065c48b8096ab2d5c5aa4b89826604fc6fa862f1c091bb63768d1c963b035c58e4b87864a199a5c2ca7b173d2d76000824516ba314463188f718351e7e326879e970705c40b58dd4970304cc09f8dfc96f738ec0b38e0e96f3040c4034b758ae2406a5b6d1f9283e0ba2592c04d16492dae0bb8d4696d335540ba8e0e965701345954b5f8c5e34fa563c0d7158d2d6e6e6816d1bf52d660b3817102e638fa565c13915952d5e0f281dd03c62d4472946ed9a5a18bc69440c98096029e04680390dc60324376827d014d2d565a88b4e96a715cc3334b5183a6481452c4b4f83be079c7254b498436258a379cda90c5e36da09dc1df057e04ea1c9c03d0aee0f6c1c940c981921bcc8b3437f833e0dfc8e34b2b80a2013c6f44b25809e012c6a44137809a04dc5364a9b8aba157c7434a2394462a6a591c03b24b929b60f38a6c83d705040f54b1f9bae05c471e491580a62452511c16902ce34e2510ca21144605d40b88d4694eb0d4c53a430783560c1c16f4b1d81a2036468f4ae388063c7a569c0d101b2032c67e4acb827e04cc6ce4ac7819603646b84ac181a2032c67c44c988fe1a442644abf8c3e506c48d944684ab095423b40e9818203a209dc13b257e0c1254dcd3b02de366a54ad0f9050d2a4e1e88ece952305bc6ea4a8781d20222541ced70abe3b6a540c04b1aa523ce10e88f294f705dc0b78e2a94f305dc0b78da094e705bc6884a7181c2252a536c3e11ec1298e1a98ee694c323040934a5f81ca11da2c4c4e70259138630a838d8cf2162200ac6bd002a04e41c6855b0aba297c66b853b0a7a1254252840d19761f4460580ef232a3324270817317c2136c4f4854513e913862a4854314010e3600a86bd0bee179466f855f19d233bc29d853d094a330c2198cdf07ae103424a80d90d7a1afc53086ab0d5e33d463c81e7001a305407c9392801b04e48d184e10df600343ab838c94c31af435f8a6102be3052530c16717d5005635e8a6119be2efc2af8ce9002a33ba530c6bd0ab6157452f8cd7002a2eda52fc55d19b5297635e85588b0f) (ReplayFast.packedGroup 6 0x444c28287c9293a2a965528a1e8f93246c3e487e70fca1dbc36b8893159f28ac7b9489393ca27cc44989ae8a0b278c50d8a1d135a14144e94ac9869e09140cb8367041233741258f530bfe4e8c2d58aa10322191c552d42f142506460c894569543286ca178a0e952f03948b5457d880a2304231834f0d7a121482382130cf62e0c2a08447088a10fc89680f302260e1c4999189244a1bf4122930b0bfe065c1688365170e444c3898699148215f4523d49d19d515f63e48abf0fd21e6c2be83f5135228344f681bd024237ba2bec5ad0afa19ac50b4a41935a29d450a87b30fd21f9c3cd872f141e15f431e866b152e1dcc593497792361b2a1a8c1d11162238c1a8846516b5238e53f89770672238a51dd0e113590ade80682b706b628ac51d833d05e22a8251dc2f114750ade35b8a4106b62a9457d8b0515ea1a24a20847b09f2066c3f38253056e393a520c35b1481191e58d8b4516522c3457585650ce2191a47ecb2711262c5a1a9c291148e09ec48d8c6d0f6211943f286d706a6474447e435395da0d4c5644a6f86a2119462a4a3794fe23644bb833b11c7238c537427598da119451b41d184ea074243ec87d18092b0e3168251087a08641228cdd05d24b042288aaba2262aac34c8a5095572a0c52c8b2b163a2aac1f08e81028221f48334aab963a34cc01c8e81170218bc8338a9f87aa3b2a53acb4b261e2d0a528c6a303ea45fa525c7e70fca1db436b8a4b14563dc2525cb11162e2c9c8298b4094673b447628b7f092e3712144ca7b18d9029e55f8a2d0fd21e6405382888e470d3c391836714ea29ec5198b3f1586292c52893d50d822c52528cafd09f22bda525c9631e7a292c528866b0c8d28ce30f8a330fae2be427c8af09467187c55f87d729051c8e4d68acf155629eca2b8723146529d650a81c31fb6188c3f287d70dae2c245818e7915e523862ad8eba91b729d447048b191b622c454f4acf95a213e456b4ac3963613e4594487d807221f44194a6d828629b2519d1d114663d445614aab95aa13e45674a2d92361b3a515c66d0cd619bc55547c9916a1b42144cd7f02de381a053c1811456029c090816f1ae6337c3e48a2c814f37dc6868d57014e087c0468288945726b430f8635014e05bc66f87c91455029e0f28a811a1a38740538d5699d7365c0b78e2899bf35b415d8d7699bb0a441048245127e4f62664c35d13613306630836307e932f6a2f895a996f0fac1f28384995b0b844b78665081214d247ec8fd0676518a644c35d11c5293e3f586d90fca1b5c8e88f11149d237e19d833d130d237653f835b11ba0cf446f4c619d76157c75b4c278bd209ca608c67f073a4222601d293012a3fe245dc6bb11752f668b991a4979b067c985815b244a026c3544b5b869e05c45ad8a7c974729f42238eb6970b101429a4b838cf64222186cea3098e3822185c30d06152dae9d182e0969f3aac2ad8eae96273aac2af8ea6887b2c4c2ad855d1da107860f0843c9633082c01b4b139daa157c76c4531890a1fdc2984aef834a0b6a566c66b23ad0e4e00083930152309a542c0b112a109d61ad827486a32a141a88aee955b373c0b78d5e950f08047f24a7d94fa05c40b78d8894fb384c0ba8d5894b7388c0b88eb89493035c0688d2291a300041ed83cf19a5174e15085d28dcf1d1c98c45b39b2a05a4721430b861602221abc38700410b3601693f8850f141c02d82cd06ae16cc1a28347050e2b345568a4916261b9c77e4287866a1b143e98ee5050d1ca636286e78fa63b9499f4287850e281a2d9c357059a141c02d833513c619b44e0945113590d5e02d8a1c859b016c50d42878a9a448a13ac36314f9074658583571531070e5a58b0b16324f5452d40dd9992323202dc37506e60b3432a866306d2016c0e88b4f04ea193491586ab22ca1bcc93086610ada15cc283853b0a7e4b8c2c3948118c202540e18cb70de20b9406e906f254e2d441288219050e01345ec8bdf0aba23ac46842878006000401f86e70e5205cc1438bcc84eb48ac38a8587204907461b4837300b60b345a7916523262b2c32a866300061aac1f8919b000200fc2f586610bea15b42b785730c9a141c29d92e304c6520427a81c3088609d40e88b89164a2e141ed8b6712ee16cc6bd497786a60d7c470478981c24a8a255c75b077110964bb878902e62daa07bc0f70a750b3635582cc875707840f38a5905d2391a190c2b5036d0b3602d85070a7e14ec1ff86950d4a122c35e84250a123c0c2ab8cb902020eac1a682cd06424e240ad92fd013643bc22e43ab8aae12ac34a86bd1e0604042458cb907fe142c28385090c2e0c849c4815b0866026c54383aa884b016c283853f169e4b8c29d86bd084a1a9434a848b19724e6c080939708821d525bdc54d143d2d3e02d850715bf3c0c29d488981f244ea091ce211d2e048c736454797062dea268c4d11416154c4fb44d18a8e1534500405b80b61aac9258f0500b61aac34a802906d21a944448c83268e3304269884909a2026c66e488982da05ac0b38cbd09b2384a003c0d5000d21a685c8c8883d704e40f5408f86aa023a321c3530c850e5e24383968e03181c44446f18e021bc242fc3df174517560f18b4e860f0d2c18341ad8b8e06b212dc62104b5138e01884e2882f181420b42258baa0892002c0d10009))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3efc1a7815327462dac88992471596054404481d3014e25ac32389e727aa2712053c34f038629ec5408c6d157e029c5f6888b0e461b7c4778203017d07460a9804108c60d3c0c383650a824e2422281ad038610fc223852b1f7e1af437e8fd701fe07f443691130e46242c52341c3838626b43d9868b0fce1dbc47e8a4f13c506b629586bd04262e0c079922508421bf20c3cfbf080a0d9c0e88717030e411c8b6807d20de03720c3c04118fe0d9c0ab8fbf069e118c35e85410a56111c22286fd087e21b42ff9113030e291c0d683f483a30d9c193815918fe3efc202804103a24d64297904710c2476492383f314ee05440ca84e503de24340e780e10b3a11820e8c36702ae31fc1a784630d7a150429584450dfa10fc43685ff22260fd40c381ad12d6287ca4e859f1d6106b61448c6f157d061e50a8a0f14363fbc50e4123a00e15f453d854d01d3401c0c8857c808303a41bc8291024610f45898c61030e1854295852d0d7a01040ac8157041a3dfc85082152152113c01b839b27460e149998978808318540d688b1035e25bc02093e710f6007a0c3c0e9024610f42968c6116260de4148829905361af48378fbf030e074430b8435085e08b41f78f012011074635186bd0d320404295886d20de14b48b581d102b2428410a8a51006e007c22d87f1078e48220e8c94506a1061e6308b1306f20a4413d93a32222061c21a823516d622c40d6c8e324e1061e63081d1087a15041a88b0f0cfa1acc349827514dd048e0748379024619e414d8fbf030e06b48d2874107fe41540a8852f248e199482d41ada3b2138429783ff1265061e14d86bd0a5a11140c3940d234a46c2091c0e906f21af409183ff0c2e06b4297904923b20e041f99009086e08b478041ad81d20de409183ff0d7a061e30b8fbf088a11cc7c693e7105603cc0a8412386f20a6c46091a5080a44b48ec852f088e29f2074c6bd035a10f41b7852d01d21854076836702b2055c9a88123034e0e6a091c6bd087a185429680ed06de19e41b3820d089a14ac63f886d15064d1409188c308de0fd2091d3450d7a10f429680ed0cf218542ba852b06de08644618c7f06ce21b41068a8314b211345638e81051a1c9c3af85bd07be0f8476840ed8c5a2502074c1ad087a14ac296836f04321af40748617086a46fc9b891c1158e03b407991fb18ae21ec9948629089e0c947b2886d15062964183846f02460ad484e895122da04bc740862f152a3a5a091c0f3248e25440c38e810c5e048a237ce810c5e3034736430794b22a0c0798ac70c2e4dc42068219142a26b418382b5213a25448b6812f1d020a34393872b0e6e1dac182846f1d2d0c1e52c8a8323f62a040798ac7081a044c0978137906e283c4bf89f10b5e06f40908bc51bd503b621e852d0c2e10bc1c386bd086a47048df852b06de1edc8ff845b265231fc7a98c7f10da2a0c7df819706de2c4c17481371d0218bc7108e971b8a03b47364137941e4c3c50d40e9835a10f4295836f04321af407491fb060e0ad433e8599170645b4041807d025e45ac58e824505a20694436866715061a4c0e68a590f721bb4740862f1c423a5c09b8ed08f732c74740828d0e4e1cac39b876b060a3a5c7488d25082611ba2ccc1ad06de10f429580e9060e0ad48fd80f30a822c4c1a782190d7a0e1c0cf8599163a09145dc87b9032e0b442ff8bcd10da444c1898365150621a4520833f17da1d2c652887c8b33067c0d6836f087a14ac0748307056a47ec079852d1626086435e92cb10f6116c3549335064a4d4430d862910da065c2cc8a8317120c4c19f874b0e6e3a04652862f17ad16661c3843d0a8229d44bb87e50dae283c50d83ad879a274a183c0f3248e044c33d8b831172020c03e83a922d600d418340e9835a10f4295854106de0d3c35e87b710be17842ff80e90e2e0d941928fbf075a21b4541859908a2444c3e4459995063a04317859890db1a8c34c8666875b26b452590e281d33efc0744307836a0912074c1ad087a4e2442f85e10f6e14ac296836f0d7a05441d6836701d221b460c8f53060e026c9d187f108b521b61288245162610f410c857d05d23374561845101fe2aaa1d6d389075a178458992cb10f645ac1208bb708b60204436485f835a1edc21e852d0a820dbc1a782190d7a25c40ab8717041a3d2c1b293510f720ba47df844d0c52113c8b58b2515962b1c8b991351506296442f8a330f931f24a4e4a339d023f8401d803f1b8125c64b8824b04120d9a4b8d389075a2c4c965887b22d60254018808100fe30640da932908b621b695e81010d4615f45418e810c5e28ca2bec99714360ce44e041ad8afa18541b78679035a21b482a897101e6491c3dc9189215925c61ff86150d7a25c49ac852f09261ee48c48095173642aa4b8c44508e611d437e808901f20542436c6150d7a2a5c2028bb9128220bc1b3457d8afa0dbc30b83ff10da14ac24991d90f720fcc0728c5b18a64d44314897090db1af42be861707fe14bc222886d237e0d9a3dbc485042515f623186bd118215f48b68a9706de09140cb8ac90c9e199432b852b092647648e28f530f7216ac8d28bd905d217fc55080e11e760fd431086310f6e1b5c6468acf16f52b2654b8245032e23048b6840508c60d3c35e852f0a82111c222843f15921c5c1b2832507ea) (ReplayFast.packedGroup 6 0x3f402088172976039c074819d061232b4a5d819d0cfa150435e8b852616199432b852923b23c3c16c85ab230a01f40d6842f03a22e820d6c0bf039a32f433682f1035a0bfa0e6c9f313ca275427c878e833b048c65e866d05e226dc4ae83371319048e4e18999066e25a2074c0970082048a073c9c114360cec4b34097808203f40738309080a4b3c29a86570cca1af416d88cb0922193c2998f5305b2021403e88c1087e111404b86b3230a10dc7a686131eaa16a2073c041080a14d432b864f259e03f435e939d01ce06cc20285350cae193c40b86b30b5614cc2a092cf08c6111c0ce80bf039a0de41a780e91c6e05a46c041cd8a6a124c3a0812d02a106762be89c113c6286c4b381cf132e19b4151819c812f025c79640e7880a14cc29a88c1088e039a0e1c3092441048e3fb843c81fb010440b80fd1626048c1bb836d06121ab4630857d02d6320a091c0fd087a15045898041102e1af42988b850cca14a424991d90b56070c21a8123195a3c3c82d8197022a2a849048b0f0c5250341bc834f154a187c36881910fd211943cd89c71202273a091c57d26fa187c091834f06f209ec1488a7f06c625f47ca41c3a3b2124c21e85290cae199440b930b0a822c4c35e81cd26fa070c30b842f237e20948c2932906de33020e1c5ab0c9e4e1c0e141cd8d7a32b47878aef20b608bc120811510aa48220e1c57d26fa187c091834f06f209ec148823d046a29fc2c88a2b1f29048e36887e90fca1e6436b8a6713aa26cc983898881fb010420285350a66111422388250c2e2304073c0fd0dc9029e1b0835b13390106053843d0a561af4020869d0d4e199c1b68c61061e1ab418483771626039c0918215065209cc31682711f02073422885a28247070c0c340e7814e10f429586bd00821a74353866706da3184296837704e618b403d894123824ae412240a78082039c05383091e821edc09141b388ea06ca091c3090586055c0ac840508c61af41bb836d0d3a1a9c3568215006e12449ac8cb70cce1504223844505a60ca421f8f8108ea17f42d182730bfe048a053c0e70082029c5a7836d061252ec09b81c3845a070a053c041061214ac35e80a681cf010420280e7051214ac18482751e82084a144c52f0cca010a13ac15702b210142958445087e3dfc7c693bb070a00dc1b68214836711cc16940e780820db4073413791c23afa073c3090d7a039c139807b0136088c0ad40e78d7a238475f852b014f088c34e86a7176a056a050d4111381010605380a118c206cc020815902ae08547df8037182209cc1bc9063219a4e8c92385c502a220e2020c1b3008202840538c6106f210f4295854116261af409b862d01ce04dc31681cf0cf252ec0e1822d128a199c7a9869301e60d4c30993e68367029c0508c61087a14b402081b31f7e09d4139c27307e909d60ac8379052e0a5483190cd10f24e8c30c88412306491c0a88fca84e70d8c664422d91f2261c19e89c28387255c1aa895483670104053843d162602841bc8c610a56073c09b8297052a18b40e194bb056e25147a982e101e641840d941c3a7121af4109867b01e6056c9f3809b0c321aa48388683257a247209bca3729722362050c0a7087a14ac2a08b1300821af41b78fbf014205640ab8365064a21b45418e81026e227c34983f5038618bc13e895d12aa048471041c3935a259c4f881c3142a087c090858b10d206f49b28d08826f0104053843d0a8214ac1a78fbf01420d9419286bd10da2a0c1b78e8107ea04dc3e7870f038618bc13e895b12d625a452794568387259c50d8a1d2692265a09bc1e50d0a1a4c63789ad1076283c4b38a1b143a285433581ff269206f47e98f35132e035c0c08869026d028602080a7087a0dbc1a7852b0a822c4c0a986bd06ce18b405080e72976070c4e0896713c64f5450d40e78cf24e2435e821317060e8c079815b27ce026c354857f257a1aca050c43d0a822c4c0a980a12976039c0e1c1c304071a240d6c68b1345039e4e08a0f12ce1b0450d40a18c5a084c33d80f310f6056c9f380a10136186435482730862168427286b2814f029c1bc80e7080a010435e8fbf035a14bc8238665092647643a09323234a05443169063248e056c9f382e103a300b43099470839f455451d41ad814e111c7df8a7c817f180c3038968814f0dbc0538fbf00824dcc20280bf26b214bc24991d90b7e171c96f81ad06ca056c016809b15c506b61f984050a5e19949ac8367039e05641938861032a16042c1825501c2037205fc0a71f7e0d3c02081530a8214ac2238445087e169c05f8365035a074448d8a2d03861f944d689c112ce1cfc48441d1a9763c220e1c8d50fce1f943b786d71126513465e8ef7136906b682a8213170603cc4a5815b00fe00b40509142817f10fc2d38445088e14ac2a08fbf069e1014231836718fe20bc2ff8613118202fc8b68f5302470fd42828f090246061e50f859f12d5048e46a8c6d0fca09f436b895912b641d44b440bf84262e0c7a2858505c1029e1b7834f080a118c020818706ca029c5a7852f0cca124c8ec815b0b5600b4a3882e10245029e020815308c60d3c0c383650a824e2422281ad038629ec21f84470a56094435e81d10bd21864210842904e611d42398f5511d2029c2d5886d03220a7c4b5864713ce4f7c4e240a79582)) (q (ReplayFast.packedGroup 6 0x16a624184f08aff3a942ad857e86670da4199459d89da01644274585888613b21edc59d0b0a3b4c1ed8ec28b3b0f742ce45a3a652305a2d0c085022516761eb83df1d9116161ec83e11d8d11b61ee846d1fe616122ccc03b007e370a284c50b0a1202221c6c5bf07190aee5268da3057636ba2c8d2210236452c905939c8b0f480490384ee824b046c08c914b024916161ee85028aff157c754454388fe150c36a4407880e11fc45e454fa14a258a29ad0351302302a203c4070db914ce9a781b4874306ec24340bb8cf217141d040b9817250cc05d4531805a00ac24981188a531a343488ae48a3f1a441b545198b561c021e1c629078617049d245058cae12ea274c249069913960cb879289c306bc9ad44b392764ce4a3d44998c2e1262249c6131105040e0878102890f18a49bb432d869e0cb2237c48721691156151851e86531954194443d8b5624da21ac66f0cd62ac2218c6930cf229a2217c691054a1f0a0e3c1c7237910a60f18a94880f172c3634403874a216204bcef9012d0fbe3a387df12d90eae287850d10710e8e74783a31c290e9e4d3930113750266824916b016e026463343a385de39aa1cdc40317610d4e2ea83531ca6077473b433386660d321b8c08d10a50d663268661295e00021a9c1e507550d4600083870b0d0cde5e384ad04890ca632686630cc2233a186c1f303610c1e4a0820924290bde0f18eee8587078c3e642b787de243213ace7b1b06095c734425f809e012c6b741d183a205ac3a241d19c7e05d46b441ad835a2d646ed81791ba506b60b581671c2906760b481671a9901068658b1e803f29e46a140138026007c2a8855919d9007e009801f0ada0c1a00fc0131e5200041c38263003e010461293731845010664c83a70cc61934330865b0caa233c2b6856f246a2f6407386b30612067200fcf2900020e1c32685e30caa17d4331801f184a308c05984730e2a48341698f0f035a1acc1b79233048d007e79486630c9a198432d8655119e300c7878309241645b2009c041061a007c0e880410026205c7e48a0b13d6209c41189a713ee0fd4344847f0c4e0d7c36987e90fce1f94390876f1f4a390c76c851902821774090816905ee133c12f80d703ae2b82009c01f03a201040a98eaf066e0b0c15b8275058603cc0ac9359209247ec01b80132702389c0c58e9d1ce20bbc4d342b781e608b4923820d20924d3c1fe8935056d0b0e7578dc905860ca219bc33706a20b0a13ac2750d020c1a1a8d1fb1c4e27ac09089a685871c5c16189a6866f3abc11683371e8a01f48b5823507ea281c5048a0b13d627344c889a706be1814344943c866f3abc6e483299322269c15e8e9d058727ac16191e2856f185c7e7915e845b08b4504428d94e633fa144cd8b02de385211ac6bf06ca0a448458379048a179c5dc89412571007e0e8801f046a4eb42a8423583a23abc020801f03a22fbc7218c3311f647ec8ea88671ea5007e00f815e818702545e1401f83a2010400f82b7080a14bc33284931e1e47ec146815b01364cb200fc1d126b20a2415b8309046a007c202852f0cca124c8ec83811e1e056c5f4916d013623042749208803f43ac82d81af0b7e1714431801f01850ade02082b7061b282c2aa89ea856f01040e88bef1d5d0a263db80f310e1074602081d105120adc1468559137627ac5058a090a6227742ed89a68513156402081d1056e0a242a08531170a14a422a88251412282c4f589bb13ba17fc344835b228d0ade40b8558851307442ac8b85092604b437241d19f7e01040e883290ab214ac2288289061a282450589eb134e08b41b08121219a0adc709428985120a34186c9eb061a3aaa13aca09141627ac4fb89a7045a433413a897a86533efc02081d1065229f41b282b7869e15642958541056e2822194c5590a560a241468f088513054c8fd82891412282c4dd8961096627720e8c1d10ab214b422a8fbf00820ca47bf83068653026c0ad80ff01e627ac4d381211c123c3c5f741d19f7e074213ac35f0e7507462a080410ab214b413a82db0552010c02085410ab214b4295827505b61a04850834f0e1e1a148668329066e01d40cb835116762a3c599869303a10d463d987e70fca1a4c39786d7214a2cbc5448b21165a517431e8772866f2b744d68ad90c060b62194c6850a822cf456d8a8d16722cc488c87e90f424d0c3498b34860f282450589a7140e280c335945c85b7282450589a71322281c337945c84eb010413a87d1277e0d9c31682091fae25042ff8a091416269c501868b05b319ac86f426b8c2a09aa15bca0b13d6258450389a707ea1a2413e81ff26923cd44c881bd0e1e1a4c502428d94124c4c4b04289915e282450589611376153c501427591d62c041b08ac4847b1084894423590f603fc0798f0e845b264419e896083a32aec59b41cd83a2073419e8a3c83a32adc551833b145d0736529833715fd03f609f81331bfd010602081d1039a03f41b7813711da05ac72140fd83a20734020822d23aa23b48fd8b4f01fa390c6778dc91d3a101c37d86ef02d20dc46ca91c11a69084e1098cda845b07340e88c328427157c67241d19f7e01040e685511c4e07440b8813683a310f448380dc839b01042ac41ad86f2054441540fd9d12156c74240e98cae12d204bc3591f15010604b8b13087a) (ReplayFast.packedGroup 6 0x30b4624926f02fa2eea00ec00d0cb60ca400083870aed00360898a570bea198c2f1800d00e20cc400e8719002e1d7c0f781f50496070c089866314ae1c640fa82e1002e118c2d5856d0ade4804050923714f60de41a78abf04c5007600e8093250205ac1b78caa8127044c049801c820f280ca178a088127295c13d85ab0ada15bc5018a05140e180430e863328d2282200ec5f50cc601c4006811314ae15b42f18573026a0074125947105c2052a00ec135001a4a040b38107003a024c0f9413580e2044c2b6856f140628141bc8a09069e3fbc1314071801a044c52b85ab0f9a00042fa86630ada178c2b78335112204d42318719002e1d7c03881d317b2000c124840d066607340ef8495021e02a441684470886333c2ad8cca83bf003409a866124de243c03141cd941225845028a070c22454430e913c826b0dd409a419983be48fa09ac113001a295c44887cd00020e1c2f985f50cc6178c0018741026a0ccc15a8199086614fc24a810f01164a3c0038c2918e2302462c87a91165022e41388291072022c4034199826a4a9c0cc884102d24a020ccc113001a295c448874100061f3441387c30fbd04d61a587c3000600340898a5711221d0409a814ba4024a040b3810797be157c5f1400d82261f3452b8001070e17d4331856d0bc615bc1ac814b1ea648cc942800d0e32005c3af81d317b2091c20689531326262c4018bf307120014a5f400d8226295c3318f532466041c0068198820f044c3318f53020e0dbc0e68cab02d64a02083c11314ae09ec3318f5324664a141ac85ab0f9a086411087c3000200fc001924f2502096407781070df61bdc388823f03be4a1a11fd46b0dc108862b6856f15622acc5548ab5156e19c45d7400d8f86044c52b86631ea648cc94285f50bc6000c1238741001a22843fb400d8006044c0069281081a44dc0f9c169108107362fa866306620734411414b8226295c2fa85e302961c6400b875f03ea09240898a570cc607ec2fa86630665052e1ac8001070e17cc2f1814b28910666089866305ca17d42f1800304921d040cc928f00020e1c006924f2502096491f8413253a316437d86ef116506660018001070e17cc2f184330f860d642b687f711ea2194496891f11ca0a0c450414b82260d6452b856d0ae614fc2068375047e044c00187c30e8204d4006c7410f860004927928104b2003424b8c73253a46d4518413582261f34000803f104e3d22089c1f3029604d40cc81f306ee052c2f585f50612530c1b681132402158c138802b01c203120e1c001007e324c5fe883716c630846288c3b07b2087402782e2833307cc0e180110ade15cc0a591fd24a603cc16a9257000215b48b684950e8a2f6c5698199251e499c35685d083332f6c00083870be6178c219856d0ae615c44e68a0310522584a5b94b3006e0664110808b16de050441c4745a41a1e3c67388288ba3495447b82588b630ca42bbcc2505cf48d442941c38d5a17d433183730662000c3e181f324ae00042b681c324ce495412c857706124ab212ccc2b0abe30a20e1c56d0ade280c4138a050386125412c830917dd0966000803f192620dc65185b11fe9070e0e181f38d5a174400083870caa198432d856d0c9a0dcc12c8cf103e61ab42b682e706ee2d72173cbdb0cc60b9c35683590bea15b4417836d243e0cac3b14259904a1d1412c41f383e60c245a947638ec64ab2417c0010ada2d8c61088f3194517461bb882504b20dcc99585f50bc6092c33186ad10760b9c1ac85f50ada4b8c1b6882f06562fbc956928d0ec6487a12cc2590d5a338c5dd85d119e109661ac882504b217d4331853f081a0c241b98331109e3fe44a181b2909f00046498bab17fa2d8c24b814e904b209491a882500020e1c612835910a520961ac884f104a4b8c673482586120dcc1ac882910a64b8c29d83510e76093c5f780eb1049213e1bb884e90a700042b693d713b9213e3e185eb0bea198c2f180030d5a0c24a61837306da4904928833104e2098c123884f24ce2374655484f92461fda420cb950abe2e5a41dc001070e178c2b981f321ed20e63e18001007e1b847fa8ffb19aa4b545b748378282324a417cc93194617445d548258002324c8028baa904700046498bab249a2ff23fbd27b0fbf000401f8f488e831d04a5881dd18391f360a08aa68f9301440258b928f8700041eb83d919a908fe11f94708f7307d41708f448f1f03cc32d920d0e560ae4194476b968e303a3afc42728f113a62fa86630bc6005c38c921b03f607d439d84e88e8f00041c385f30bc651223a2c0e50bea0c24920837306ee4b1a3a0d4b118991cee2f985730ae205644304737809e01345e445fb8c5a17ea395c02500de0452393c36d14f91c8e099813f17a11b76028804d171a157c70e46d5892e02a2290c03914d912e627984b889631484495411b823612c482f46d3977209142f38f7f03691b060b8816b1b9d14b6556816902ce352a051c0a30a5a0572354c22f127e0ba2327c3df07ba2a4a07ec14101f9191e03f80832471141632485048bff13cc2d745c18c2e11d42e093848bbb06347c181b88bb72ee42f3845a8bab0f2451a45cb9ac205bc6e845af874a19fc25d409980fa02622c3c5af0b0d170625793bc8b7b046c08c807d25cd049634a920111e204922d7c4830249))) (q (q (ReplayFast.packedGroup 6 0x2d440088003026a009a00bc0110012198c00b800d003a3d4c25383f1029a14448b28ade803b0024903808b002e109c00885f50bc6092c00486ab0ae615b40db8001070e00343268b51000610342b78571250a007403884950ec202a4a21921d19a501c60068573002217d42f1808b002e109c125856d036e4a1400083870c9a00243558b510006009e000856d0126264c1c4898a802f022c2068011001200041c386630ada15bc2b985710c9a000c1a88071092a129c3b09443002e00347a986ab16a2024c94281b7004e2db45428abd01d61e0c5d9407180120034043866300221aac7a9927d22ca0ad4330856d0ade018c26a923d00e2286c50a8a0f13c60de4336817c80e301c40508ae703ce318a043c08b06a2000c008800900020e1c2f585f30cb615b42b785730c9a0034355926116a202b40db81b50d52021c90380930982052c50d8a15141e0de4515817d8c120d3c7d98262829700041c380090d564984008800309ee00fc2b6856f0de601c4935804f1e921b7c435875b05d6098c2a688d512161fa43f287a10dae4be424e8a110277516c50b40ad80020e1c006864d00121aac5a892610bc60044001808b0bea091c0569285012502b62de8350814300041c39261000600fc5f080708127000401f921d10062f8463d408b8022002433186af012604ec050808b0f3e00442b685730296002405080110d5617d42f1824700020e1c2b68c9918ba33c4616948d1691024e00486ab0ade15c4045850728862344287850d01421e7c00886af0cc6000c04982b505c2043c05693db24a22af4089c001007e044a056cbc70356496404480ad100d024e050808b0f3e00442b685730126052e0db81b50c8e2f1a049c0090d561abc2b785710116141ca2180a1012502e605c879e8127000c000803f19e231d49258ccd185a04fc02881e08117004405080090d5e198c0458093229604ee17083f10bea15b42f185732546297c03f948e8127004400486ab0d5e198c7a98092826b326463a82bd1775024e1f8856d2546297c03f8f2f0372024c64c411397c231d2045c0090d56022c050c0090a7e129c35780110cc63d4c05083f10ada15cc08981b723362f1a089c001070e0024355864d0d5e0044331853f094e3d4c5a8856f0ae21d84a218495014200243578011250a1aac4688001007e4a8c3c480c70f922f8400e8b23174d02860048411001200041c380110d5e198c2b685731ea614fc3b0850f014206dc0da8bc700fe45ac3318f5325264b2c01581078252158a050c0090d561abc00886631ea64a144c48997132248742328ce0812700042b68cf1185a23dc5b8401780020f3c1eb8cc680230dd4008801700120a1c85d8be502e605bc6768447173100460088001070e498400180170ade15c40048287288600fc2b68573199a31749258cf100a207943578c75027e3e7c0f0923b0e7230b410c83210609022e92580010ada278c507838b13a5005e0048287002e0024903814d094e04540158f21010e4bdc208847106a1005e1ba80090d5615bc2b88017050e510c1f884630bd617cc04980a10a82154404591cd0a72021a050c4f704c615b4050856f1fb6283450289ef142e1584344866b212502863f287eb0dae1b642b093c4812715bc2b88009002e0a1ca2186ab11a20fc400680010bd617cc2fa86630ada178c172835306d2466c124800306660d3400e8093239a103405084950a7202a42a88cce8143304c39d853a81270074000803f18364acc971840d092a300200bc375002d01c66388c4d0c5e31ea00ec1390039005e00b85eb002200342fa8369011607a41388009050e00041c3926100e20ecc2b785710012510c55e90bb04e62d9a045c001070e1954330865b0ada15cc326949b16a5005e00b8009050e4bc465840178cc600342fa82e50666002414385f30cc2005c24a808b0a6e154463b8c3102762ef2045c0090bea178c124828700e24b2c771855880e31bc4004401d827e2e9a00bc5f50bc609242f585f30cb6304c29f90bb046100463558008801b1abc004c001070e196c0898a57001a002400b801d0e3200442d8401d8cc6020c3dc4017801200340898a5700020e1c2f9865b0bc6005c194916d0e56020c906871908660b9a00bc0090226295c00685f50ada15bc008871901062f647a2916d0a720da484b815e8023044c004800d002203cc52b85ab0f9a00041c385f30ada178c3a2843315a6306c29f8ce7092a041c4e6819901150026006811314ae00041c385f50cc6178c00e80091ea648cc03892350e320fcc00b807f258e0952038c1130012295c3318f5324664a142d585f50bc601c423180170ebe091c1ac8001070e15b42b78993132a262c4cb89530ce22e94a5f8a7b0c3a08742bd4071801a0074673852506b214ea004c01d001a044c3e68a5700020e1c2b685e30ade01c491a871907e601fc0e98bd904aa103438a8003246e00246668ce30daa2eea038c35925c614fc29d8ce7084e13a200ec11314ae198c00e8f5324664a144c8401d8226295c2d5837506b21f34000803f0ada041c501882713ba065c1c4874100063d22006c11314ae003400e871903de07d40388001070e178c03f83f304aa020c32d8329037e044c52b801d0e3207d4006800119c631d46168bbb092e04ea038c65b0652086463a8c0f0ed6) (ReplayFast.packedGroup 6 0x1a6c13b405980da20a441e805300aa01cc771881508ee00962328a908047213441e861f032203241a786d10fca1b5c0368059004a008c02980731022056c006858d0fea20141a5882908165134410881906de3b8c05b84770bb503260c880250046014c02a80c902b628820c8c84d0a9a20a2064c05300aa032424f82888193213441e861f0c0601b402c80570046014c02a8a212056149441485d10052118c22288090aae0e5c0df8361103e3cb43f4819102421e640c181811a9e379c7068d0b0c6a076c1ea80c88cc31a3c463465b89161af434a889e81ff03fc5bc815a8cab05dc0b98d508c9b1aac890459b8c4a166a324c67d10c60882105c617041608c22d3c3c90b4d0fbe100833b07de0c522a1c6910a85191e39092128507185c14146238cfa083c31181b88b371a3c0de859a8c67253c172462381ea30622fec67521ad17d62a68fda8be7363c0b78e188bd72e445b445e38c5a1f0204ec09d089513760b38e0a85c70b8c26e90ba865319f4194915a8b070d141548c428703160c16884ad06a60e022eed0ed25d6049a21dc43b14861114118411781e2045c09440e98c9203a22e8c06d00e611dc01445c1939605544d9418b84da062c83d45a1a4ca466c01585a089a726442a6899a860f09145dc85e7060d045e26e84d3022d16f61f9890c8b634b2c13192a6833314940cc458f8abe3a6a2bdc55d0ab63a522bbc1d9225d15ce0ff827d04b515c6345911a850f0a1c8ad42ef9c463a641778e6e85c70b8c7ba456f9a2a05ac693456da0d64e8a164c89f0cf2163c90193a3059231022b1c2e3025914a634a83f0855713e4155435f86be1a2c9e5423b8a9a0d6c19c823b0b1a1f4c3f28efa8a231a5433d848304410aae3c28771245e059c7bd41a585560692210c66509423d4a0dcc20f1631048e0dc81228833108420c823089d301fc83741c593c64f1c4fe41ad99ae0712050c1ad02f202820d2c1a505c1138e34a884906a1137e77284d7837e3f9c4d140018002177208dc00102351356000905e895b0004256423d800208f2255c00110d9128e0008aee893700048f34471800232e204fc001013d0dfe000837e889b000443c42178002085a111c00104450eee00083ba88970004226441d80021c6a085c00102151046000876887e300049cb43b3800250da1cbc0011f590e4e00084e28717000479f4389800246fa1bdc0011fad0d66000935486a70004251435180021c3a194c00125890c8600092a4860700047ad410180020402175c00108950b9e00092ee8593000416441178002045a172c00122490b8e00091c285ab00048e042838002471a13cc0012331098e000910884bb00048e5425980021072127c0010f9d03d600080f4849300047c6423f8002137a11ac00109ad08ce00086fc846300042fe42218002199a0f9c603283507a64b58efd133507861bd83b883bf09f412e41d18c06183c4e941cd8c6e3dca0e5d0eb035e1ab416f41c59912236a0e1c3450e2d06fe1b091e08373237c4ab833912a5035606a8ae8836f04440a841b58ca219642c39030833303cc89c417d80021afc387905e829b029c86682728297364c0bb81731aad04d604d91ba822707948334107880a4e9a05cc16d02e63742056c86f06d221ca050c1ad02da2d646e94093812605e40e8409383a205b40bb8d62808f101478b82af008d022e4a389c4810f455c334407181661702030c3470469017e2a590c080931a2429440278cf60e5a00ecf89205e1ec200bc62b04f100461548874801f195c350400d8c22126a004c4ab0dbd000e4df89650676285a000c017001a004401382b500121aac00e8057010e01644688001007e012402a80030e461b8437b800f00a6158c8b28112804f004400b800d00121aac00e8057010e01644688001007e012402a80030e461b8437b800f00de0182007c05900ae0154331856d0ade08cc172928511362294453800f17ee31ec65188a91781007600b800d0cc6004401382e12922002400e814d03e21df42b6857321d2017c355807122da1434415407180020e1c93085f30bc610dc6788c7519b22dc4607813f03ce104c4098004804f002400e814d002e01c40e5877d081a074c00b927300121aac006914b24021c8c0134071803a00240a68f450116007490080708117005c02f8001070e309400e8009029a490c045850d105602e2045cf230ed5017e004801d001a005c008805e810f021c0f381db186d021e63d81d9189501c600b800d13061cdc93980090d56404c3918003000200fc1c392611f3e1ce41b78b6704c61b041b0830280bf129c0a686630ada15cc90382e121d207c43be8746803b003400b823300224a1433182e504f6098c2b6856f132626544cc921d132e188ca4a4017811600041c38017184a308c07280090022198c006801d1ea605341f882e1032e01c4961810f00be141c127810680e317ac2fa856d0ade40e44188845101220d43fe866b0f2620f200ec00d00020e1c045801718461034004856d0ade15cc2b8864d0d562d4400e924300e206dc0da92692402125428380030e4602a4a218c0702ce2f72038c01700020e1c0458c23003a00240a68c2501ca00442f186550bea196c12381c4804f000c000856f0ae2125428380a92886334c91e8392803b005c3cf800900020e1c006864d0d56)) (q (ReplayFast.packedGroup 6 0x51c63281e301ae019c0258b8b01c6321c0288009098a03c62238c9c81c7012c046c4431715012e01e8c4f07d600640328091028e31940f180d700ce012c071812d09820024643843f011900262b4856707a60022048c0891fe203845fd81691715019601d803917522d840a280e5011100660e9808300fe0fac01e8c4f0ad615a47f88127025643b45fd802b01d603ec2608ba900ca00ec63286910ff2328461c83e1009e03c444b8b8b01220062078c56b08861c0c6434065975200ac0e985670aca019465081f50b7a307c61c82bf03aa094412b80c5171501965d4802b09820fac5a685690ace0f8416d87a50f4e1d6c38683b90342321c64b8c1f0726107c1d7403d807a325c20f8932807b00f403284c1191632442af83dd01b2324403387770a0501960788b8b025a3efc0158bfb00ca0e72078c12d01c703e40b48bfa807b0ddc6328c8b169a05241f6803d19422fc45c580e304ba04a2071c4d9011b05dc64e403d82920364033856b0ad2079c1ef803d183e07c4044891501c62e2c5b0804b007246ac04680f10dd6006201ec1e7007a03c495491fb17f62ea40b081a0873b05ac63e41a18ad6159415f81a085db07e42c642db8ace15940f383e10b75045e2b48565092e0e42078c4db190e014403380f107aa4bca078c5690ace130426d8c8707aa0ee2033c13317aa04e45d480f1027e31940a08c9100ce04bc5a685690ace15948fd811722f2130424a84a9190e4a7c64042c5858a05cc0bb8d0b05aa353a162c28905aa349a0ffc04d10d6048497a41df934e077c1fa8a071416187c16d82c51376282449c896103fe4f8450141ff940e282c16289bb28ea1f9436b90a51411077e50582db04a207fc4f582ed03be269a176ca0b058a0e9a0ffc2c51376282c0ff9301134d07fe0ff82c5940e28244d382c5132219bc17642c594160b144f5873712c2269c5038a090c3e3f9ca2e83610fd218ec33590cd06121c8443b8a0307ea484c27b843114090b1650482c513ba19b44d38a0705db517450542c58d2a1cdc4b086bf141219ec24185110e220d441578991058a0bb43b083870042280c1d2839d0a7a00dc0ac8f0285db0b14504873712c21a54241835113223bf43e98ee5134e281c2c385411f7a282a162ca090e6e258434a848306a2264477e87d31dca08b435f8511055e0a7c33d87110a0e269c50386030d620e7c082812520ca13c416285410d664b94176945714150e7e34a84830d620d44900417d8cf61afc34a84830a22141c358907d0e220d440be920120ca0e941cf80830baa17249d147379412281c505873721422644337945d134d1cde4d38a0b0d16281c30f8a09069e3e143f286d70e6e12744c8473b82b2008a39bca0b140e187c4d3868b069e3e143f286d714121a049e141ff82a63c0c47d41df87ea3edc3f2873f0fce1cbc3f487210c4e1a2c0a9816902420fd41ae873726fe25840ff81df140d1cde1fa835d13760d9c152942322820bd419a8fb8851f0a3c1048617188a091c05981ab011107363ed87e9039a1ec2395c61308391c8e8908a168e3727d44f884df13d51c6685681af0ff60e7431ac96f0c4717e431144df8c3e27cc26f895d09ae1fa43f287210f321b5c77e898d0c6a26dc86683f5134609cc38092130f7a16ac1d089ee8c6b0d6c00644df93e6137c4e486170c0618d44db8397083a268c26b862907ea1fa43f289ef0f421b5c9a1901723a227b42d5903513b118d6301854d04760d6c4c694570fca1b5c8e889d912ea42944f644df8a9a206c40e84df0c0b1194302861f0f161ed43e985610c6a18c483a83e10282035c0f2912e8e2b0e640dc471189120ac4110441d87f610720e3c3650422071a373d3e906b61b9a319c987136e18cc4da466382b2198a36fc0b10bf5025e04b86de813b0274982470f8c5247ca37ec35b11a9027e070809e8c8b1e1c322835b21a51bce1ee83e11d991bc61b290cd052201ec16a83068dbf189c73340ff9dc605648f58023804603fa324c0230c91188e01186228dab008c3ae41b9804606e2271c02309c502b601180ac8bff008c2ff44b9804612e2284c0230a110eae01183aa8737008c1cd44038046100a368c023150906ce01181b28617008c18540138046004a147c023051d1b06011936a8d53008c60c46a180462ec2226c02308991a460118b06842f008c10b449980461262341c0231155004601180108813008c204467580461a0a334c02310dd17de01185f68b17008c2c546678046218a331c02310c117ee011885c8bb7008c42d45d180461e022c7c02310ad16360118fca8af7008c428450180462122279c0231055127e011881687fb008c40642d380460ff213bc02309e508f601188008417008c7ab4037804600da044c0230111076e01182d283232a6c741410b8af6163c74c40c9816e3af42af8eb8816f156c75a40738a7a093c29f406f80460fec780820b23e606e2036c10b1ea5016630f8a2480af1804a2940559e161b2a029c27b0bf5008e011884480533ebc2ac40238322213441e861f00da015c02a807301920d3c36887e50dae008c014902b101220a4a26881906da412440a847708ca0bba014c05300aa1092011c0c9004620f4426861f03220d3c36887e50dae513440c86bf00de14042ac8405090a01642928327064a1744014823d049e) (ReplayFast.packedGroup 6 0x19ac4c58535132504f60a0898f1336151409e41419332266c0a28f05131a1a242aa89971fce1fa43f387e50fd63b943b387990e5e1b5c36c81df0282262423290450ac218f427d814882830514202899703be05044c59047259e19ec242899b1e0a26347f387e90f36180c30f86bd026604a42758993066a004c8f484bd070e474c2bc89950b561a4c31493a5020204fc21f887b188e048a0a2c999132e266c0ef8141131614e44c48465028a1fa43f387e50fd63b943b387990e5e1b5c36c8a67208a18dc31e854d02920f842b041499336299c30f941d03ca1ffc401854d0c0a10545f0898506c2449a0a2c1df133651044c693ef132a134c7ed41419332180c4cd91d108a61f4c4c68ee527de17d44ca413f81fe093a09eccbb05fd04a61ff812882670ffc33589930253100c2879054822f114c0ef4109854a081431281bd202e1d0c8e787a302f6509207dc491070903c618a87e10546261200dc55f0035027630b809c81d71aec21740e58d761eb2071c355119900461a4801081b30ff433140d5806a1c3a069c3d30de5033e14a81c681871afc38840af8c9a40ca054d1211f5e07bc1e4864d0c52118413681c90d2e3f0403e9298814b034c161400f8cf6003a04fc2d3042d024635f83b2811b0f8c1bf40778a1a143c044406f933a26bc19d895480d726744c28339135d01a6328822880cf0aec469403d8c2e01ba019c6670c920b942518500805f112404f401b828203642364019855a0b82002c64b0d7e19740028019069a048c64a801b005e12ec20f803d03bd00be35f8123069a00bc35e865d0ca6179490084af00664ef421f80ce80671af435f92a701862e3c0b48bfe805f325435e865d0ca6192c2068495193e1544260858723ba12ec5d68b65083e04f400a80d5191d006e35f801902460d3464d4019800a197c32e86530bf217b4325800106121acc9049173003212d433a82b703f207d4170836904e2006c62f8caf0d7e23646178213043a46245b9401b8d7e239c65740198002192c329800506121acc8b992090d7a197c32e85f90bca1afc1fd801906ea0da400d802f097645649de82dd007616f40ca81d300661a840b18443087e024a019c5e5277a1af42fc840d092a1f4405284470886090c2a88cd119d2330c5248141015100be25781fb0b19006e8b985ed00d24a9c9848f2d08b61174017854116fa4b7a00cc65f0bca3c3c62184af03ea51c401d802d1e5a4ef2002c5070d7a17b42f283fb003200cc00284a7086e4a9c00d4051827e04cc5e940058066001432e864b081a125425e842714ba0142019c019000a0fec2068495084612a4019844700a31af43e88551182a2ddc0a78bbe80671af42f6801b8ab2118200cc00508e61af435f8443087e0f2c019807722f21092002c0050bca00641f38f7d07963f149de40198bca24bc95393bd094a4e12002c4750d7a1afc2838005002a23ec3e88551182900162838a5c800340d4002867f074a000432e89728003000400d808500fa40d433f83a50616001428786990ec2158c0db4001803601f400280190a72184c33f83a523e240d439283fb031a124c61f91f9000200b430d862d1e5a0a743b0850f277a16bc21d832108f20fd42a8805102a60ccc8dc812304e9006e00280190a72184c33f83a523e240d401d93bd254e006c9ca876125be156422c405180a21f4c03289770fca3e9428d89ff12be3bf44c7406583d2287a028cfc71dca146c4bb8a0080370e9430990350cfe47c400d803b87e611d4044401ba06a17141d28613277a1c940d480050cfe47c481a8089015e1aac2ff40058032129c29c86130cfe0e948f890350e4a103400d83f308ea109c1058089025e04440a2849323f200ec35f8bcb069a50e40918c9518d230f46428bff16ca07641ec800480771c9481a83f30c2619fc1d291f108ea02240888c3f094212aa00dc3a50032129c39286130cfe47c49de803b110a45640d4903505a2006c057839b006e0f1495384a10a720fec25585ed0ab2117201ec55f191d006e2e2801a807701f408885311e590066309867f074a47c481a83fb086e3f340728f2d07e6006c016850f26ce044425b400980ce01946408b4d0ace00f46488009007620cc5d484a90d261042004c00917aa05cc64e806b192e149400c8c8b0ad2159c2ac84510982321c1e883bd0eca014200cc00900322f52035c00900d62f5201ecc8b07ba00245ea80e3175200f401d800917aa05bc0288b8b0eca023404840e380122f540b3816f02e62fec5c58c9d0332325a048c451190d02362b48567098e0ee2032c06500ce322a032c5690aca01941eb838f08262d84206800917aa4b2c00c406b82ce2fea033c00917aa05bc0b980f11715019603283d7079e322c643800917aa05bc04640658e9a00fc028c00917aa0134033816702de05c45fd8b8b18fa0e0c62780d700d6075c0f281dd187232840c58c1e807b05cc64e401982de2e2a004c03d003243b45d480091902019c1ec8497022e1d4c3a687750dfe13fc8d184c11f7e2fea00cd0ed175200246408567003232441ec855b092e045c64e87510e9a1d6c37f91a302122fec0758fbf0b1213040f08c8680970b9c7ba40098012322c0ef855f0aba32442168c9c8013002401ecc910033464c2168bfb02da3272004c03d189e0fac00c80650122)))) (q (q (q (ReplayFast.packedGroup 6 0x258c4b4866b12ce246417f4005800a41242ab800d002e0014094896312ce25ac0ef895d12d219ac17840218b5a32d2006c005002e04a4771815320921504010806500a603fc0068a13137a038c4d440ff8d7a03fc09f85110d36004a006c6070d7a050428881050406187c099800d135d0506303829f0282287c4e2866b150d050614f8133062e2672099c61f0d16502c00689c280a7181c77181532092150409981412976048c0378fbd0fd21f943d087990e7e014c127894f128a2422029c12300de1a2c184861f002e04a477186590d2625bc78780031eaa043c2d685972686015ca07805d07620fd42318052828304cc824854101fe093c34286930282287c0c389b1143219ac8458c4309ca0fd20a0c7b10fd21f9439086d7214a26bc50b908b06c2484c1fa4133802e04a435e8a13114603fc288824f211609cc4d484d70d260fd43f48647141901960028021002e019419a860703be001477181532092150435e801702520d34082861f029a23543f281330e7e080c18c89c3001a26f2099c511059e1ac2082ca1f142626c44e2866b054a2a1a04ec27318c10196094833500ca284c50f90230fb61e6c3d0813f0d2626c450c934311920fd4866801c80cb03fc09483350c0e077c82485410d7a187c288813f09be1a1434994410fd21f943cd86d700ca28442758efd068a04ca032c61f066a003450b834511920072010c0052092005c010833500ca04a450740659436184450e85410cd64d2c4d64021800a287477181532092150450d802128b22702010c005143a005c78289f10d1241242a080ff00ca04a409f86932116283c45a802080cb286c3088005143a27c434490490a82121419e801d06a2433434f827305b2283a010ca1d143600363068acc800b28040a2867b13fa257c00b861f13fe077c0329441004227a412188f102fa1ac42838695079226e4900907d000a00344a2835280cb27e44af89ff0cd6187c3f487e50dae3bf4811801d066a1c2419d894f188616ac2d68f55090e27ea010c54113fa3ef44d240178a72005c5008017013a0c4c010894f0d7e25ac28889f503be26c48668309068a4c5c2c1806507ea1084256879d0f461a4c7d286db143a2864917921302a60cb2032c0171362027401086bf219a0c241a293170b060fd421084ad0d26287450c9343028a284a010c141003a19bc35c801703be01943e98fc7004227d423f87c50bb21ba44d84021802e02740a0801d12d6167c03287d90e5a19bc35f8511053e0abc2498a130042066c1c382c7020a1d8204ec09d0283005c50f409d802e25ac04e899d03be005c0a28a130cd60cec36187d31f8e3c7411b409d828a077c04e8a631379027600b866b0efe271200bc1df0282005c0a4868b02c2151404e8145137a19ac17f89c0813b05840a481df002e02740a28a5502c6258a04ec14503be005c0a481610c22058c2a2868b0a7205a44f691db013a19bc19a801d0b064d3c866871328e20fd447f84871f6e283450786470fd105a6241869506a2007433782ff141d058e33583610ae105860a4868b002e050429c89b912be1afc0b085410aa2051424186950a0e14444fc8351036a0d5c00e41618a72058479986cb067a1fa43f2801d0f321b5c86690a507ea27e481a851913f9058630f89fc829314e44d281df002e15140a481610d7e05144d4866b214a3bc43e989a31dca14447ed82af279a26aa0b0c141133905260a0899d03be151400b841d028a10ac4d489ad0cd60bfc3438203219a26ac24185070ec248042ea40178282270c0b1821112d214e44ff81df02c222743f3872f0fd21e6c35f867b143643341b2801d135e1a2c150814913e6144428382af0926284488f88c90b56285c00b915a82c725a429c89ff03be058444e87e907ea189c0b189f320ee173c4d7872102d2285c34986290ae6286a0b4d2131435058e0a0896902c2270c29c89ff03be22743f487a10f361afc20684950982120c34a8511135e0d44157801d09262844779911f0b564a84330872282c30d844d741498d6e11fc129872b142105060a08149135d053e44e87e50e7e223c3c28644829305041aa81df0a7227fc2a28feb0fca1cfc447878521a905060ef853902820d540a3833b12be22743f286d7028a153a0a3c355054a1a2c259414183be14e420589a4815f3f6c4d5409d8d12101a048c67d08de185c33e909d0122083c0dc810f0971024630b909d048e092c0d580b1016609dc33a401d8282007429d80af07ea266404e8987133605044c781df0a8a02444c6847f003a1a2484787d3214a14f43958992815f266c0a0898f03be1514048898d08fe1a2484787d30c4e41dc39e83f90fd226243d08999214a264c84a9035132a16ac80b8984813b266c0a0898f0122263423f87868123077c0a0898f133602444c3840b133102460ef899b0282263c2a28999012218ec31f82ff132d0246057801d028214f424689990d7e02440ef899b131e151434a867b0a22030c14f82af130a00dc345836121b61bd40a98993013a051684a8000815f050429d801c8123050400e853b03be266c0a0898f0a8a120c05789951fb61fa43f287a11f4a1cfc47882430a0e19ec1d887cb0b56456c0a380910c8a261a09ec39f11e100764cc899b0282263c4cb81df0a8a187c301801d131207343cc813d0cda) (ReplayFast.packedGroup 6 0xad405090ed011638fc6df80d103ee04e437d86f70dde1c1c93b8219010e06141718f03026a04da0b7c0a701ee02840438f0309a1029e053817902da38d207bcbeb01260b5407b8fc902460a4418340f797d6024c05080f700fa037c09383bb06f103de5f58093014209cc86c80c50056244c7ba812d0a2203dc09b81de814f3a840b58e3880cb077c0ea816f014e118c032855f18c2306c9718d8703b2005a053c1df014e2e8c09b40a783aa05cc0e9828914b63af405384431d66131c38d41d3a086306c971801703b2074c2f541d99836185c821820d0fa2112a0e9c41b03a507560ef8e110abe156c7098e0f1c2a410c60d92e30836005c0e9c44504910726a2687d90ede017a026c04d18f1071e04a831f001506c62a4818a835311a42db8630820b447c4d440f5820a256201ac9f509be27c2019c0f525820882016c035005a00ca0d0c5572755067e2af8546833711ec33880ea81ab1a4c06a41298a7204a2010c68700410656a2087eb0d121514155418d8d0e23243ca87b083170d5499e8ef90f6500c6018802b020208f20bdc693143105a653684cc82c7055422a407b86ca0d1c03d41619fda0f2a0a4c609141d050612c8a96826b14f400b853a82671a6c036c6af00d90466100851706350416006895a81ff05cc68240a7888e1612045c0a7011503e632985110025038e87690b681531f643f39090814b17846134073842a1b4a030c1c91ece1f02026ce571ca20b0474640399b56369c12b8d40801700e4005820d188a14f2005c03901ba002c78382450d7e4d3c90886d301061a9434d84d509a200740268eae8073083462285e71e0e091401c80ff0a5d00e63348f07048a00e419292b906f100e6005820d188a1a6c039400b9e0e09140528039041a31142f38f07048a1afc0548061064a03740058fbf01f2049c288808301c614ca030c245042a428403090a88153091410691b926fe0cc4030c6d303ea4e8a01cc039041a311408c91d927460cc4030869509de03e45304061977200e41228f07023247640549377041a4e8c1988c450bce03740308c6b08c20f941e5810508ed02a61748f2b0d260d42052d2b9008501366e482bd1d3900e6783824503ea0fcc10685c9188a179c06e917d06561a4c03980a90025002e1bc8325041a31142f38f07048a002c0fa869900e6004c27683e921361722005c061048a3c1c06e82e917724ddc8ec800b0296179c5dc906f010201fc22b86d3006a4af427783ca801708341228f0701ba0ba410c8bb90bce3114030813326ee0de41a781410016296458e80fd009a042c2ad855f1a620bbc01c9056809b29640268173026a029451c8121116e07fa09ac9ad151628544938b3b02424ed449b404d94b2013409a89ad151606f450a4135814a04d4654414187b6067c0694135898a155456e8a8f166e0a842cd40a5a5ea240c3768b5522b501366f28de31bd637846f98d0907be18bc01c80a48017013c026800b1bd637b46f08df30ab618bc494413385d204cc027804d1142002c2ad8dec82670ba452c8b1d06f20c9407e834f062604cc65f8b9d07b61b8c7cf874b0e720c140858ab9156a2adc21a8a9d067e4cea099c6bf248e2c742888013095e3d1403e906f026903761068c450bce3c1c122831304320ad49bf8309262e433409990ed028203f406e86990d2a2964009853f092a12bc0a483db02c2058c2bf810b060a1cd43a4833e82c70f6c58e80fd02c63e7c7fa8739060a3a6c0b98dfe82c71bb44934161809e01340058de31bda156c3bd414998d62c9456081358802052c6bd8a6d026a00fc32a40dda6fe03cc154835100e603720a0c2a90d7e1a6c03641358802052c290828c826743343894119841a3c1c12292b906da0caa082c07f006a1b4a06ec0ff02ba026c06e40ff890a038a00fca791a7205cc00f40e3832e14fc297848b01c627644f989ed0c162722071c1df0a96122c29f878d23c626a44d789a10c16267a066c2150599019623180c880a71be419f4007893e014c0328383000d019624f805300ca4cbc148813480cb08547098be700a60b54687849f1c1237e40b0821f00ca367c0a480cd128a007418682c11bb9033683183f506c625aa032c49f1c260de4165906304e5014e53e836f00a637e40a0810480a701940298df91b3e127c1928d591c12007416081331bb901960298d59093e055c08c8f4500fa0d940b180ff22d5014e0328df91ab240741b2805280cb37e424f82b504323564066836502c6038c1ac8f311eca1eac6f78e01194a0192071c49f22d6038c9a041639c1237e4687824506e21c4c6f740e381c60db465240e39ab237e41b6849f02ae0ad406683270bee01d412080e3208d001e6fc8be705aa343c24f836520de31ac03e8e211e0a0db47008ca50292078c8b68495000e004c44a8e1682c3428410a830709d21b4a09ac49f02ae38241b78e1314fa08540bc80df20de389c09a82950aae00740d880131bba47a41608d9e829338047048d9f0e2e0af400e4141893e382410d821f1bba343c9538a7d1ab20c94099d08b00a70fd43898052820b1c9c24f8df91ab229f40bb817506ca0c944aa83f512d6447412b868b0fce37bc397871305f20b84150801c81c708640798be712f208cc3d58e011eca37bc032c2570851014e12b8dee801b25ac0028553028a)) (q (ReplayFast.packedGroup 6 0x152436787e50dae1fa43cc88d7003a19f40b490a5139d05a630f8a6708ca16ac4568054824702ac46b801d054a048c1fa88b51f6e1fa43f387990e5e05a43b9827b13a22854a0e81de82d30c24001834b06ce0de2091c0030156235c00e93e106aa155488e81210fd21f9c3f287990e5e1dbc36b90c303be074434490df214a18ec4e78a0d141e133c2ca8a6681d719ac33689de816b159433580ea800702ac001820103be02d4091883f1086287c50d86890a92187ca2087e90fce1f9439087990e5e1dbc39f89af054a0d54a0587d714ca054c0bd83f500be0484861938d13ca0bd40dd8ee30302275450b8a67283a1654142816883170eac1bc41818c561a4c48b85a5142216ac384417b8e02484c3de85ab0742285a091c0ab000602d40bd833b20b21f4c77281df28a251044d640b58006077c05580b502460cec335818e824702d431b80ab0006077c41f8843143e286c50885490c3e510411386710fd21f9c3f289e50ece1e643978fa50e7e26bc1aa90d5000a27542328a67283a015402b84150b6e16e413e8121030229b40e040b58156000c10080b5143e286c30f818b03be02d450f8a1b288202fc05586bb0c72000c100861f0fd2177c0c98123281626ba0c9d4410fce1dbc3f487990ece02fc30f8549108620fc2ba86370c760ad418481931f76132c26789e50f7e19dc27b84fd09f60df43ab84310722285c00089d514ce105c2da86e083270c2415a94410fd21e842a4883f0aea18ec26081930f7e067c27b84fd09f6131c2188a1726221f2c462828508d631b20cfd4410fce1dbc3644193a8821f9c3b7863b09f21b220c5c7d7135d02d631e80ab0006077c19d80b50a92062c43f89ac816b02ac0018a1d00b3022c1f7400383be25a44b387f30fde25ac229861f0c065104344854901ea1fa43f387e508ca1d9c3cc872f0dae0bc443f805500b218c405a84150c7a048c27b84fd09f60794184843120ce25543b98002831f284c0d889a882f71dfc4d841738c7243220b7c5ab0b5a43ac508414993aa099c4ff40d78c06052205ac963079a03d2055c1df138a27044e180b5137a05ec4df8687015626e40b98a27136502ae30f89c30c0605bc24a80ab0d7a04a44d980d70e36141c34a80ff0c6616ac337816c81af270c232861f0c06203c405854928820bc443f81cd00aa01643f3863d0cde035c19a879904f61cbc00e81f3061229b41bc9431133905ee05a89bd0c3e05bc05590950d2616fc4d9912108ca1c6c2a4868928c201544dc84f701fd02d64e1866b016a26e40bd89bf27de0616178871a82f702d44dc86bd138605bc01e85ad136600141c483f5126e26720b9c16f138626e44e080b5137a184c1d2838d028a26fc8568687003a19bc08140b59386151433580b505fd05be05a89b5138619b44e0854d05fd05b61309044826f19fc1d2826b093212d207bc0e5214a283a072d3e109c243ac1fa843d1429034e32780f701a63b4a01ec5ad0079006650e81df02361af42028019004a05ea00cca1d02361af44d881df069619f450f8405004a286400c93ef0c520f0c2d589f501fe4ad49d2806d03760f1c14f82ad128a06e414189d71faa40841e64025943e16b4012862d04c6275c01ec8bf1f260f32012c5ad0c3a26c4184834b143e19ac1fa8793202e06f40cb879d0f4601d4621873f0db627140d6829f040a1eec3ea91ce8033287450f866b129a287408d93ef13ea0f0c31484050d7a26c4184834b143e182433585650eb24d742bc819700ea310c16f8019138a19948fd80eb08f6279c08884f3066e00941fa803d01ca41144eb4025878618a40ef8a1d0412098c2d8827910f600944eb40e58fb61e643e98629143e18242b282510c42039401e8631081e275a08dc9b103be0c2433e8a1f140242943ec87d30ede3f1c78e811b285e065c03a90d51389046e50085ab0b5a2864349862922421acc9d289f50aa213dc1d884c88207151417f4101855a040a07fc0630d6503e632c869b01f103ee29d91dd0a79033632a85f2817302e426e8e3880c70c2401140618d6a433a011c37300450106020816d01fd010668881671a2900c6158803680470db401186af0d4e0c4435e83b30342004c29281df14420104223819e80470c441b686bd0d3a1a9c35783b31d5a004c01185270141009e6de855b1b7d008e357869d0d7a0c4435383b31d5a004c1b6849b0062046c01180ad042a03641fe80270a7e0e541df80fa80631af424d869d0d4e0c3c1bb836d03b6018c06086bd04de064c030840500620aca031c1db0d7a126c357869d06221a9c1d98ead00260c3c1bb86ad00c6063c842871325ba4adc0668459080a466c20f8bb92399033693c80e11772179c22b40638d7a1abc34e83110d4e0ecc75680130236018c066853f03be06cc2bf40cd8d5e1af418886a70766412425d932d14e215fc0ef4023826e244c011944e80c71abc34e86bd06221a9c1d98ead00261ab41b683770936076c08d830f00c6412425d80cd026e048c44c83a8819b1abc34e86bd06221a9c1d98ead0026046c187837706da02b410a816f26ca4cac16a85a280c714fc0318101019a0acc0b7932b016608b413980c882df1b4c0c3822d0a9a09cc44641378d7a12445ba40f787be0f8454f40d1962614942bf40a797d6024c16a816f0ade029c07b90e70cfa) (ReplayFast.packedGroup 6 0xe001871a803733142d940198036006450e401b81560c2400d802100462554100835b135e26b4301861f0d99008e184801b00de00860ef854d01560d6c001871b0d2a19f4345933f00421fa43f280e70f321cfc36b80230676242432193cf13fd008e05f896923a205a407a402183be4cfc3f2873f267a051c4b4401b8036077c50d89ad267e03943f29405141d006e001871b03be0c241a586950432006430f867d056a02ac0a6854d0dfa1fa43f587990e0a008412893e1005a00f40af8025004604742ee817f025e142c06586b30b56299c02e8631003610a4718403d80424f84001871b0d2a19f435e83f1055a3c0c0a9802307660b8c2b693ef241100b630186011421008e00c802100460a44001871b03be02ac37e87e50e7e0534184834b0d2a19f4016848b07e20ab4781938910f6056c2fd8245066e026c05281ab27de2492016c20905220944184834b0156057c0168f0f053e0c74103803d05aa011201ec219188a14f47168d1305ee38ca016c0030e361a540af834b005a014416a803c80a3057c022c3890a7a1b9201ec29106961a5419b80450a01008e148825103be0c2410c82b50d7a1f44011802517f201440c18428804b4f840ef80ab0dfa1f9436b8155271a27e4a2683cd13b603dc2e04023979e059c5fa40218696008c32f8f0f21da0082011c3090696000c38d86950cfa00b401083b321da0b8c042808303961acc9e685c880430fd4001871b03be0064055854d0d2a19f401083f1053e4f3c04b402181560fd4102836703be006437e87e90e4205340af802104f64c6c05e8a2080430d9c184834b06f1006605589b1054a00841fa81ad004a008c00c85ab142604242708a18804b015c50f4021815626c415280030e36287c301867d004228642b3861d0d1e00f43cc802512d652ec10083ef283245444a287d30a523c74500813502321e5c44385150dea275c2e68a130a6a279a012c1df0d2a4f84509811b0d7a122c2048024807b1f6c02c8a1e804300f40104059a14a25b450993e1297500f605589b1054a000c38d8a1f128a00f402bc3ef12d500f69f08a1327de046a010c0ab13620a94001871b061219f429480210696416c08d8a128043287c055805912d5000e0108a1f000602ac0ef8a1d0c06152c02b801d26fa19bc180930707ea1f643e987dd0c5a1db47e38f1d0db208dc50086bd00c60e2c20280ed13ae284c232803d20a6158450c89e709ee1a4c33d808b01e21acc2eb85ab02d9015e0108003015600640118a130b564f8427083f51362022c0848a18804700649d84021800601ac4d78023004228449f090eb09c202d41fa402180460ad403589af0156286ca3a87e70e5e1fa43cc87a106aa0a94421883f0d12000c10c8601011e285c010816f00ae4d0c7cd81d71f62036c1e89067023e2f8417a408f80d602ac4d78a1b28ea1f9c39787e90f32000c31481df01220fd404790c313fe06eca0a937712222752048c02300d602ac4d78a1b28ea1f9c04889e503be152431486930b2618042b2830900060d2c33e82b50ede1fa43cc8355054a210c41f86890432094410291630fc6035412d83430c4609ec13f82810e961d3c05889d514ce0fdc2d585b70d661b8c1db84f7023e1332058c617188a4274058810e812315940cd4023803a01ac4d780ab143651d43f382a50d12000c35d809107ea4c040a98023022627fc77189e508f617f445d8a17142218a484f4113815602441fa806b135e286ca3a87e70d1211fc45d8a1103be06544f2909501af40d405ac43d142d008e34480ab00d626bc152801d01220fd48b18335143651d43f487990c3e05244ea81df283a0d9c13d802306f1024603589af0156286ca3a87eb0e0a1f9c39787e90f32187c1aa82a5108620fc34480030432094414882090c5a15540b18121218627fc17a81bb07160dec17e80a513aa185405e92cb142205fc45d815308f2513c22381df163a299ca0e85b7022501ae34480ab012202d400e806b054619bc0459402816b024400180b5135a035c08b89a081af26b44ba89a90cd60bc40ef40b58612000c1a580910d12267c30789ad0c3e022c7c387e90fca1e6436b907513421c641e689a88123000c055835511ae007404880d703a2048c05a89d301ca27f4507866b205902d605588d7003a0c24001834b06aa1a2430f8f870fd21f9c3f287990dae1c6405a90a513f102d623f9461016a273a091c1c527e6187c33689db28c2271a06bc0910156235c00e830900060d2c1aa868901ae071430f8f870c061fa43cc818f06aa03ac9f940d7800602ac46b801d01220d5434489750246035c4fe8a0f03be19ac88d412381561a241aa80911f0e1f9436b90a50245060630b909d0dbe00da091c0ab11ae0074001897503be102c4fc410f806e043c35440f78c2e0d2c33e8291221a1fb484e80b3016206ac03b827723ba043c08886d1006e0efc14740918156235c00e830900060d2c1aa86890246185c07b861f1f0e180c3f487e50f321cfc0c781811dc614e40a987bb07ea0a4488687ed012202cc0d58076830306040ef418f8cfa06bc3fd91ef0c6906062a4868901d60bfa07bc1df01560d5434485490d9e1f9436b88d7003a03dc00141238156235c00e830906aa1a24001812309c21a4c0ef85490d9e1f9436b8181075a283a0c0c3550d12))) (q (q (ReplayFast.packedGroup 6 0x8347ae802700c60ddc187815d012a1b4a013c037004e444432c8651041a025c7ae86bf06f21acc14d80670156453400f81790aa216440ef9049234a02da033c09706f20a6c14c91110ca200dc32c86b3004e0ac41068f5d0d7e019c2c88f4514fa149429e843b057212bc09840678cca19640a882ed0fe201a427892e3002500de013820d012e3d7435791e906f20a6414d8077003e4b8c53e401f803e0072013d1110562199404b807b0d7e43b47df8127009641b42b6802709ce08541068f5d014601bc01b83852666019a037c21520f608347ae8159012a00a490486151efe093422293330ec214ec04e81de804f3efc10a820d1eba01bc7ac80b302b2134401340b385620f1401b4027a0da43b40ef801d04e6009c15e8e8e8157117c14440999112122c047404da28a3d1404c89348073007401c8713009900e600e803907e9025e1a580968033006402b4097868e015a049cbb9048a24fc918408f82824cac2f7408b86d2024a02bc00100ae022c50f86bd03be02ac00e82a30006153430f86e712d2155c7818f05080a054c092809707ea0e24076808e8117007405580570672180c337800305463c0c0a9808b20fd015e0ef801d0156015c19c823b173e1f4c7e38f1d046e280202bc0ab03be27fc02b8a1e81630fd413e89688153122c9f690a2814b04144aa409f846a1562018c2af0061024614f86510e624ea4132402b825604b403e802a81130d1406e4073a14201ca02bc35b029d00ce35f803280a31224080404f836a24c2000c0011439003e28393a2800f154c3c89114800302444d680070aa6286c88e87e51f121b5c4e990a50002283a003c09113fa12140448007170a148c61a4007800e029404489fd013e003c33d848502ae22e402b8323063e0d1c1ba86930cb226b40278fbf0d7a12ac34d87b701d203f40b08f4500fa4c24712805103be02a42228419118102a606986dd18c23a04541836106ba07944a4828a813f022402b8347066a27f44d6947f143614e452286c70fa63b9488e8a1c80af015c1a780070d2628544fe80f90a72022432c908b0d260294a3f804f135a286c50e809f145a3ecc3f3863d0cde1cbc53590fb155d015e04480070cb2422c4d6804f1f7e51fc02b852301f1015e02b90dd0511001e04489fd049e0c944d6804f1f7e51fc0038523143a0d8470a812113e1001e04489fd090a19ec23889ad009e3efc4f88121000d029602789f1011227f424290cd07ea02241a88693219a27f4a3f89ad024228542c18713009e4c5c8fd8345037a37c429180068113000c027c9fd009e02244f14091809e278a044c9ad0aae02240e793ef142a3c0c82486bd0d2a19ec127850711e2090c07f83b3053e047482783b10b5623042cd81071f622a62044cf0309161a5433d824f08e2011a027ca1d009e286c0ef89ad0e52443c02783130031013e4d6804f143a286c0ef868b097e27f2027c04f1436077c336947f0112287434580a90ede017c4f840899436077c04487291439022634a848b06a2286c33680910112027c2e18a1c813f074450d4091943619b40c3868b06c2437c308896681130cd434a848b06a21afc24a820d0066451404480710c2e0d6410682190d2a122c35f81df1e9e155c78180471e2e055c88883f108ce0dbc24783c1078a110417593511772166406c829304be02cc0d181db0b9214240f58b8907b63f840c840898c520d62038c65b008f0ac434a848b0aae1d5478b848f008d013e50d81df0cda2c2c0e7854d267e1a2c3f290df0dae184430486c5147e2c0c072857c807f11ec374403b91fe3eca019c3470de1000601980010e4a40d40fa83a50c2619fc05d81450076143c28285af0cba013c2b1803e809f01f40ed403b811200ec05993bc807f143c0a8403380660004392903503ea0e94309867f007e48040948145034e01c4044810d009e4ef411786d1126a000c0d386130d7e027c175844f0849013e0a28725206a07d40388077026e00fc044810d0d06069c09490950066480400083a50c2619fc027815f0d7e083404f841d0876110479589ad0aa20e6c0488273074502461b781c6809f0514392903503ea01c403b8137084e00fc044810d034e0fec00083a5009e0e5c001404f88821124981839a807f171481a403392ea0512000c033007e25d411c8000807f00cc35f8483074a19fc34a87610a220c0c09280c324020abc3e3844f013d00ce01f8483074a1c9433f86950a0e1d84094907d2402161c01985a90a82057c2288b7c807f120c1d28725007e1a542568760807f25d41d2861301ce0e343928f2b09821c9481a81f5074a125428387610176044416b82dd011231a46428c95187a031c01f814307b2013c2bb408f920a14fa041c18317c101be0378d8302ea3a82037c1791af9019e1398066803f4cb46bd82bd003d019e03382df003901ae0dc8c4480bb0da4050405780ae32cc35f81ac80af015c86c80df06f2029c04d92790016038410a818900ba01ac13982c5043e39f2035c95500d63854357869d01921674490406b86c20d745144057814e4cbc02b837880bb382c0b88ea0805700ac06240398f5e00e415e8d791cc6095c73940598e76174202bc06304460592028cb1d088e2b02022c2970182178a01ec19d0b9500961228bb91e0e47d2011c54b1f85008633e83810d65) (ReplayFast.packedGroup 6 0x2e7c3ed879b03be00b4268854b005627d2016c62d00ae00a41b2896b04220074006800f173e1f4c7e3802d026a280401786950062054c197833306ea0dcc02d8091274609c450985c70b7e3bb2018c93d0a3a279c0be89d6805f28042ac89f50016054c916402d80ae00a4022862d03be0d944b58211003a00340078b9f0fba1b643ed87990f421e6c3ec851300c60dec01589f5005a286406789b10392279c002807708621862016c0570422007430e868d1192284c30989d713625074232806104f6158426182a704e100ae02b86bf003a1a542458f0327de155c50c80a911920f145098059113d00a600e800d001e2e7c3e98ee50fb61e6c0148fe7037e268c89085a70b560292014c01d001a2e7c3e98ee503be153499f80ae801f287c0ef800f267e26ba007c00f12d200743f4879b0052284488f88c90b561c8a014c7e90f3200a402b8a1f03be00ac2d58a670e562752015c67900ae00a41b28211001e1a540ef800d0d7e0074015800921160854332802d06ee1abc031830f061a0b2409a826922ee29c4589402d943e26bc345908b053e1f9c8ad850713ca1de402389fe80570dcc1434029943e0fd4013c0290fd21c843cc802680533edc4d7400f943e077c30f8969001a00744f994410fd21c743cc800f07ea02c411580790e02507450881970b5645dc4ea400f80ae287c0ef89f328821f9c3b783650052015c50f837503be27cca2087e706ca0844397801d0c5a09c40dd89af05420d847ea400d80ae0cd4007800d030e00544f981df28821fa43f387210f321dbc0138365005326bc014802386c2431c01140299f9226bc1b281df13e63efc2ac836100be018c4f2818b00c9009e4b483f5004e23fc4d7402782f626ba006c057001a004478a400d80ae00cc1fa8621001e077c01a820d066a1afc00e836d06de00442a5800b23720cc42ac8659080a00341228093188a3c1c01281972746012427b8029143e19bc0134029801e005402a846513a9009e4d88a190f26284a006c057001e083419a80110662455c32c800b0ab200341b681df0d7e007416a852d057a288c8a285a1027e2a4423289d5002a275a00bc011093d003e0ef8057066a007400b801f269e003c301866f00660fd49e6801b1402269401d89fa8037007424e87d31dca1f6c3d087d90cde1a5402b86bf004e0a847db8a190ace1a3c9a187791426279c33c80c30035009e4d889ab0d0e040a00dc507090614443e98ee50fb61e8434a8fb71432198480b83b10b5615b4278400f80ae086419a86bf0626007450f8341135e1d2c150874f13fe151400d8fbd0c2a169c3f3844d142e1cbc1fa88ff126e06f423e82f30b56279417d800f0a21007e0088f0280370074508802d00ae287c4d7868b0c3e1adc26085130a8a4d3c7de87e90fce1e843cc836b035212041da813b00664f3200bc1df066a00740c3861f002e25a400d813513fe151400f8a17224216ac2df8a11135e19cc38487e91f79007e0ef801b13fe151400e86871fb606343f487e714221c8433c89af0ace27fc02b8695003a0a849c5877907ea27941b28fc9073e030c89c8a7c8037007402b93ef142e15340c680711421005e0c381df003a0cf4337849d0fa63b9400b895f27de17d44b240179232040a00ac01d0cde06140ef400d8022002c24f855880170064005808b002a003401591570422220200ac00b012e007c09a813d0016007c29d84d11c8605ac1b48ebe80170c4c006801521da007c053834f06de009c00b853b0036134416a8e891b92390c757800b1a6a04e4077821f12aa25a44ad895f12d6014c34585d2804f003400f915721760cc4009820d0269005e053836d014e0dbc006801521da070c28885db001a0054876801f0ca20ac417180e3009e14f407d839900d6005a00ac6bf00310036013802900ae014400f80a100620dbc00a8369084a0b545ab80a1001a185c2f38bb9005e00da00ac4250052194c32e81df002a110c27a8002801b109416a80410172087c006403788661c5411840318a7a30ca014c6bf003e0174053836f084a0b5400581351865009e00f853b1865007e05684050a6e122c00140118d7e025c0088029003e1abc352837906ca0c9493c80370016163c04f401f803e4c5c0088029012e009c1b2906f031249e403f800b0da64d3c0d085250025009e00880290136025c88883790062018c7ce401f802200a400f8325004d00a6148932e804f025c1bc8063061e24d4039401fa1da004404b91112116010c1b7906f24f2020403f800b1e0e2ee4122819908a21c4c00985f10872456a008c097041a1afc03d802706de0db4192802902ae056400f82b50d024c5c09981a500ea00440f684e321da195c34c8a59164a004c07e8525001635ec0a5808f04820c1456384590e72023494a80cc803f00a40138325012e1afc00f852b0a4a00dc2ab8012806f1a6c3528220803f00a4013832500020db41b78097041a1afc005804d003e3efc02580990d2a0fc4351801d006e077c06882bd021500de65381771a8a2d7c69e4029804e0db41b7807b012e083401480370016222449a801e806f0c941b6836f0d7e1564288914525c600e2014cf9d012e4d3c013832506da0dbc03d86bf0cfa1a0498b81ed01e624d40c080890bce2ee42ac823f0052116c5ec8328804f44441588097042a)) (q (ReplayFast.packedGroup 4 0x37b46f981e709f6020a00ac009001e000c15486bf068a04cc009400f801a002433e869503be006418486bf055243341a293170b061b54288852900da0fd4139934f0af643b4079893500420454945836f0a76138c008870b010a01f404d85811aea0954360827d12b225ac399895e801b006450f800d07ea009c004801126fd0036866800980120fd402b8033001d002600e800d004a2e7c3ec872f0fa619bc30186b5001e015c0ef834700121884128801b002a00d44d8803f0542279c2a18a01002e09cc29c8fd50ee6275c0dd8a1902da16ac243401b803a00943378603001e015c0ef834704a2003400f934f279a006c500835f13490096006800f00ae077c1a3800904a2083435f801d143e26bc1508fb70d161f9c01289ff269e1de44f2867b005227cc34a8511279a120c28380c3142e24dc0de85ab0ada521a014cfb70fca3e943f386b708fe412c28f89d51422185c78080d6804b015c50f800f135e3edc3f3872f068e08340068011065e0dbc7818057041a0cc41588659237200744d782a10d7e27cc0968773007a285c16a8024801f00a41fa801d001a003c5cf87d31dca00ac88a81de805700a41fa8621003a00340078b9f0fb61e6438e896b0e3e09f43808079142616ac0cb917703be50744eb4029805225ac00e800d001e) (q (ReplayFast.packedGroup 3 0x4cc0cb801305e205cc31d863d002e002c0a9801101e6001c09a81590a4e12ac00c81b7000a006c090802310ee3f540bf84cf06de095c8d0401b8c4200344aa899f044a190200cc53f0b1603aa00bc00d001e000c00490cd07ea005410193eb0fca1b5c1a282a90d7e04cc00990a502e6160c0cb93170c0647443f487990e421c7431082730d6a156425885250a260d44255937f06621a4c0fe85e90bbe005c4d0895b2426278200bc005095e41444b18225139d0056004800f000626c44fa81211096211c86683f5068a021c15486bf001a0ad40ef83090392160c09989e70e260054210835109561a4c50c81bd1bc6) (ReplayFast.packedGroup 1 0x4004800f00060aa435f800d219a0d1404383f504e6188400a820327d61fa43f387e50fd61c743cc872f0ede1b5c38281df0612137c2a593170b06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29922 : (runProg 6 (evenMask 217) (s29922,get4 s29922 0) p29922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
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
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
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
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h16 h46 h64 h78 h79 h91 h96 h103 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s29922 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3986 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1032 53),(R (R (R Z4882 u14 14) u78 78) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1907 117),Z6258,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),(R Z7244 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z170 68),Z4206,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1192,(R Z5234 u127 127),Z1192,Z1192⟩,⟨(R u57 Z2100 57),Z6537,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2981 121),(R Z7674 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4590,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1418 u60 60),(R (R Z5571 u112 112) u127 127),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2266 u60 60),Z6734,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3422⟩,⟨⟨(R u16 (R u15 Z765 15) 16),(R (R (R Z4782 u14 14) u78 78) u126 126),(R u16 (R u15 Z765 15) 16),(R u16 (R u15 Z765 15) 16)⟩,⟨(R u65 Z1694 65),Z6040,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2599,(R Z6997 u46 46),Z2599,Z2599⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4020 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1093,(R Z5058 u91 91),Z1093,Z1093⟩,⟨Z1962,Z6362,Z1962,Z1962⟩,⟨(R u53 Z2810 53),(R Z7279 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4287 u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1239 57),Z5331,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2169,Z6561,Z2169,Z2169⟩,⟨(R u124 Z3088 124),Z7738,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4654 u112 112),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1479,(R Z5796 u112 112),Z1479,Z1479⟩,⟨Z2322,(R Z6825 u46 46),Z2322,Z2322⟩,Z3540⟩,⟨⟨Z888,(R (R (R Z4803 u14 14) u78 78) u91 91),Z888,Z888⟩,⟨Z1750,Z6114,Z1750,Z1750⟩,⟨Z2659,Z7050,Z2659,Z2659⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4042 u14 14) u78 78) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1121,(R Z5113 u126 126),Z1121,Z1121⟩,⟨(R u103 Z2009 103),Z6418,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z2922 57),(R Z7384 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u103 Z317 103),(R (R Z4355 u91 91) u120 120),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1305,(R (R Z5417 u126 126) u127 127),Z1305,Z1305⟩,⟨Z2189,Z6618,Z2189,Z2189⟩,⟨(R (R Z3179 u46 46) u64 64),Z7797,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4692 u127 127),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z5858 u120 120) u126 126),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2401,(R Z6897 u46 46),Z2401,Z2401⟩,Z3593⟩,⟨⟨Z940,(R (R (R Z4822 u14 14) u78 78) u120 120),Z940,Z940⟩,⟨(R u103 Z1796 103),Z6162,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2700 124),(R Z7148 u46 46),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4158,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1156,Z5194,Z1156,Z1156⟩,⟨(R u103 Z2029 103),Z6482,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u121 Z2942 121),Z7576,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4482,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1336,(R (R Z5495 u91 91) u120 120),Z1336,Z1336⟩,⟨Z2228,Z6666,Z2228,Z2228⟩,Z3352⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z4761 u14 14) u78 78) u112 112),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u15 Z1572 15),Z5989,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6922,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3647⟩,⟨⟨(R u4 Z986 4),(R (R Z4863 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),Z6212,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z7215,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1053 117),(R (R (R (R Z4887 u14 14) u78 78) u112 112) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),Z6270,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2758 53),(R Z7253 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4226 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1205,(R Z5292 u112 112),Z1205,Z1205⟩,⟨(R u121 Z2119 121),Z6542,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3011 57),(R Z7682 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4598,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u124 (R u96 Z1433 96) 124),(R (R Z5582 u120 120) u126 126),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨(R u124 Z2276 124),Z6751,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3471⟩,⟨⟨(R u1 Z814 1),(R (R Z4787 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,Z6058,Z1726,Z1726⟩,⟨Z2607,(R Z7005 u46 46),Z2607,Z2607⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4024 u14 14) u78 78) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1103,(R Z5072 u127 127),Z1103,Z1103⟩,⟨Z1966,Z6378,Z1966,Z1966⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7288 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4298 u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1268 121),(R Z5375 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2177,Z6578,Z2177,Z2177⟩,⟨(R u124 Z3092 124),Z7756,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4659 u112 112) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1490,(R (R Z5816 u126 126) u127 127),Z1490,Z1490⟩,⟨Z2332,Z6857,Z2332,Z2332⟩,Z3550⟩,⟨⟨Z899,(R (R (R Z4807 u14 14) u78 78) u91 91),Z899,Z899⟩,⟨Z1761,Z6129,Z1761,Z1761⟩,⟨Z2665,Z7107,Z2665,Z2665⟩,Z3795⟩⟩,⟨⟨⟨Z88,(R (R (R Z4046 u14 14) u78 78) u127 127),Z88,Z88⟩,⟨Z1125,(R Z5153 u120 120),Z1125,Z1125⟩,⟨(R u103 Z2013 103),(R Z6434 u46 46),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u121 Z2930 121),(R Z7508 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4367 u91 91) u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1316,(R (R Z5452 u91 91) u126 126),Z1316,Z1316⟩,⟨Z2210,Z6632,Z2210,Z2210⟩,⟨(R Z3183 u46 46),Z7810,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4717 u120 120) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1531,(R (R Z5868 u126 126) u127 127),Z1531,Z1531⟩,⟨Z2407,Z6904,Z2407,Z2407⟩,Z3599⟩,⟨⟨(R Z964 u91 91),(R (R Z4840 u14 14) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z1808 103),Z6182,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2715 u120 120),(R Z7167 u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3847⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4167,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1167,Z5203,Z1167,Z1167⟩,⟨Z2047,Z6496,Z2047,Z2047⟩,⟨Z2946,Z7594,Z2946,Z2946⟩⟩,⟨⟨(R Z384 u80 80),Z4496,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1340,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1340,Z1340⟩,⟨Z2235,Z6680,Z2235,Z2235⟩,Z3359⟩,⟨⟨(R u16 (R u15 Z707 15) 16),(R (R (R Z4766 u14 14) u78 78) u126 126),(R u16 (R u15 Z707 15) 16),(R u16 (R u15 Z707 15) 16)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5998,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6929,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3691⟩,⟨⟨(R u68 Z999 68),(R (R Z4868 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),Z6222,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),Z7220,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3996 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1064 117),(R (R (R Z4892 u14 14) u78 78) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1928,(R Z6280 u46 46),Z1928,Z1928⟩,⟨(R u53 Z2762 53),Z7260,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4249 u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1210 96),(R Z5302 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2126 121),Z6549,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3015 57),(R Z7708 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z482,(R Z4608 u120 120),Z482,Z482⟩,⟨(R u124 (R u96 Z1439 96) 124),(R (R Z5703 u120 120) u126 126),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R Z2290 u112 112),Z6761,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3493⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4792 u14 14) u78 78) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1736,Z6070,Z1736,Z1736⟩,⟨Z2611,(R Z7023 u46 46),Z2611,Z2611⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4028 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,(R Z5087 u127 127),Z1110,Z1110⟩,⟨Z1972,Z6390,Z1972,Z1972⟩,⟨(R Z2880 u64 64),Z7348,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z264,(R Z4322 u91 91),Z264,Z264⟩,⟨(R u121 Z1280 121),(R Z5397 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2181,Z6590,Z2181,Z2181⟩,⟨(R u124 Z3098 124),(R Z7764 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4670 u112 112) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1498,(R (R Z5841 u112 112) u126 126),Z1498,Z1498⟩,⟨Z2344,Z6871,Z2344,Z2344⟩,Z3579⟩,⟨⟨Z911,(R (R (R (R Z4812 u14 14) u78 78) u91 91) u127 127),Z911,Z911⟩,⟨Z1765,Z6138,Z1765,Z1765⟩,⟨Z2670,Z7122,Z2670,Z2670⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4126,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,(R Z5164 u127 127),Z1129,Z1129⟩,⟨(R u103 Z2021 103),Z6454,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u121 Z2934 121),(R Z7518 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4395 u112 112),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1322,(R (R Z5472 u91 91) u127 127),Z1322,Z1322⟩,⟨Z2216,Z6644,Z2216,Z2216⟩,⟨(R Z3235 u64 64),(R Z7833 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4751 u14 14) u78 78),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1564,Z5954,Z1564,Z1564⟩,⟨(R u15 Z2414 15),Z6909,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3632⟩,⟨⟨(R Z969 u91 91),(R (R Z4844 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1825 4),Z6190,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),Z7178,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4175 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1177,(R Z5210 u91 91),Z1177,Z1177⟩,⟨(R Z2055 u39 39),Z6510,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2954 57),(R Z7627 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4556,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z5545,Z1358,Z1358⟩,⟨Z2239,(R Z6694 u46 46),Z2239,Z2239⟩,Z3378⟩,⟨⟨(R u16 (R u15 Z711 15) 16),(R (R Z4770 u14 14) u78 78),(R u16 (R u15 Z711 15) 16),(R u16 (R u15 Z711 15) 16)⟩,⟨(R u96 Z1643 96),(R Z6014 u46 46),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6976,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3722⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4872 u14 14) u78 78) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1862 68),Z6242,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),Z7224,(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R (R Z3978 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4012 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R (R (R Z4897 u14 14) u78 78) u127 127),Z1076,Z1076⟩,⟨Z1951,Z6350,Z1951,Z1951⟩,⟨(R (R Z2805 u120 120) u126 126),Z7269,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4254 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1219 96),(R (R Z5309 u120 120) u127 127),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2157 u46 46),(R Z6554 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7720,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z491 u78 78),Z4630,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1471,(R (R Z5785 u120 120) u127 127),Z1471,Z1471⟩,⟨(R Z2316 u46 46),Z6799,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3505⟩,⟨⟨Z877,(R (R (R Z4797 u14 14) u78 78) u126 126),Z877,Z877⟩,⟨Z1743,(R Z6086 u46 46),Z1743,Z1743⟩,⟨Z2635,Z7034,Z2635,Z2635⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1116,Z5105,Z1116,Z1116⟩,⟨Z1976,Z6409,Z1976,Z1976⟩,⟨(R u57 Z2916 57),Z7359,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4342 u91 91) u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1296,(R (R Z5402 u112 112) u127 127),Z1296,Z1296⟩,⟨Z2185,Z6606,Z2185,Z2185⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7784,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4679 u120 120),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1507,(R (R (R Z5848 u112 112) u120 120) u126 126),Z1507,Z1507⟩,⟨Z2379,Z6884,Z2379,Z2379⟩,Z3585⟩,⟨⟨Z916,(R (R Z4818 u14 14) u78 78),Z916,Z916⟩,⟨Z1789,Z6150,Z1789,Z1789⟩,⟨Z2679,Z7128,Z2679,Z2679⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4142,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1136,(R Z5186 u127 127),Z1136,Z1136⟩,⟨(R u103 Z2025 103),Z6470,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u121 Z2938 121),Z7536,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4418 u127 127),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1329,(R (R Z5488 u91 91) u112 112),Z1329,Z1329⟩,⟨Z2222,(R Z6658 u46 46),Z2222,Z2222⟩,⟨Z3337,(R Z7843 u46 46),Z3337,Z3337⟩⟩,⟨⟨Z645,(R (R Z4756 u14 14) u78 78),Z645,Z645⟩,⟨Z1568,Z5974,Z1568,Z1568⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),(R Z6913 u46 46),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3641⟩,⟨⟨(R u4 Z978 4),(R (R Z4859 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),Z6198,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2731 53),(R Z7184 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4190,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1181,(R Z5228 u112 112),Z1181,Z1181⟩,⟨Z2083,Z6524,Z2083,Z2083⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7648 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4572,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1367,Z5553,Z1367,Z1367⟩,⟨Z2243,Z6719,Z2243,Z2243⟩,Z3415⟩,⟨⟨(R u16 (R u15 Z715 15) 16),(R (R Z4776 u14 14) u78 78),(R u16 (R u15 Z715 15) 16),(R u16 (R u15 Z715 15) 16)⟩,⟨(R u96 (R Z1653 u80 80) 96),Z6022,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2581,(R Z6988 u46 46),Z2581,Z2581⟩,Z3729⟩,⟨⟨(R u68 Z1015 68),(R (R Z4877 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),Z6252,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2750 117),(R Z7234 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R (R Z3982 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3987 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u53 Z1033 53),(R (R (R Z4883 u14 14) u78 78) u112 112),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6260,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2755 53),Z7245,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z171 68),Z4214,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1195,Z5252,Z1195,Z1195⟩,⟨(R u121 Z2112 121),Z6538,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2982 121),Z7675,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z436,(R Z4593 u112 112),Z436,Z436⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5573 u120 120),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2267 u60 60),Z6740,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3424⟩,⟨⟨(R u16 (R u15 Z767 15) 16),(R (R (R Z4783 u14 14) u78 78) u127 127),(R u16 (R u15 Z767 15) 16),(R u16 (R u15 Z767 15) 16)⟩,⟨(R u65 Z1700 65),Z6046,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,Z6998,Z2602,Z2602⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4021 u14 14) u78 78) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1098,Z5059,Z1098,Z1098⟩,⟨Z1963,Z6366,Z1963,Z1963⟩,⟨(R u53 Z2817 53),Z7280,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4290,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1242 57),(R Z5333 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z6562,Z2171,Z2171⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7750 u46 46),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z517,(R Z4655 u112 112),Z517,Z517⟩,⟨Z1481,(R (R Z5801 u112 112) u127 127),Z1481,Z1481⟩,⟨Z2323,Z6826,Z2323,Z2323⟩,Z3543⟩,⟨⟨Z891,(R (R (R Z4804 u14 14) u78 78) u91 91),Z891,Z891⟩,⟨Z1752,Z6118,Z1752,Z1752⟩,⟨Z2660,Z7086,Z2660,Z2660⟩,Z3792⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4043 u14 14) u78 78) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1122,(R Z5114 u127 127),Z1122,Z1122⟩,⟨(R u103 Z2010 103),Z6422,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2926 57),(R Z7392 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4362 u91 91) u126 126),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1310,(R Z5421 u91 91),Z1310,Z1310⟩,⟨Z2191,Z6620,Z2191,Z2191⟩,⟨(R Z3180 u64 64),Z7803,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4704 u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5859 u120 120) u127 127),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2402,Z6898,Z2402,Z2402⟩,Z3594⟩,⟨⟨Z941,(R (R (R Z4824 u14 14) u78 78) u126 126),Z941,Z941⟩,⟨(R u103 Z1797 103),Z6170,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2701 124),Z7149,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4162 u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1160,Z5196,Z1160,Z1160⟩,⟨Z2030,Z6486,Z2030,Z2030⟩,⟨(R u121 Z2943 121),(R Z7584 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4486 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1337,(R (R Z5498 u91 91) u127 127),Z1337,Z1337⟩,⟨Z2230,(R Z6674 u46 46),Z2230,Z2230⟩,Z3353⟩,⟨⟨(R Z650 u78 78),(R (R Z4762 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u15 Z1573 15),Z5990,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2507,Z6923,Z2507,Z2507⟩,Z3649⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4864 u14 14) u78 78) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),Z6214,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),Z7216,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3993 u14 14) u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 Z1056 117),(R (R (R (R Z4888 u14 14) u78 78) u112 112) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1917 117),Z6272,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2759 53),Z7254,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z175,(R Z4228 u112 112),Z175,Z175⟩,⟨(R Z1207 u32 32),(R (R Z5294 u112 112) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2121 121),Z6545,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3012 57),Z7688,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4600,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u124 Z1435 124),(R (R Z5583 u120 120) u127 127),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 Z2278 124),Z6755,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3488⟩,⟨⟨(R u65 Z840 65),(R (R Z4789 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z6061,Z1729,Z1729⟩,⟨Z2608,Z7006,Z2608,Z2608⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4025 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1104,(R Z5073 u91 91),Z1104,Z1104⟩,⟨Z1967,Z6382,Z1967,Z1967⟩,⟨(R u117 Z2845 117),Z7290,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4309 u127 127),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1270 121),Z5376,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2178,Z6582,Z2178,Z2178⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7759 u46 46),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4660 u112 112) u120 120),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1495,(R (R Z5822 u112 112) u127 127),Z1495,Z1495⟩,⟨Z2334,Z6860,Z2334,Z2334⟩,Z3551⟩,⟨⟨Z901,(R (R (R Z4808 u14 14) u78 78) u91 91),Z901,Z901⟩,⟨Z1762,Z6130,Z1762,Z1762⟩,⟨Z2666,(R Z7114 u46 46),Z2666,Z2666⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4047 u14 14) u78 78) u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1126,(R Z5156 u127 127),Z1126,Z1126⟩,⟨(R u103 Z2016 103),Z6442,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u121 Z2931 121),Z7510,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4374,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1317,(R (R Z5453 u91 91) u127 127),Z1317,Z1317⟩,⟨Z2212,Z6634,Z2212,Z2212⟩,⟨(R Z3232 u64 64),Z7818,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4718 u120 120) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1537 96),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u15 Z2408 15),Z6906,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3601⟩,⟨⟨Z966,(R (R Z4841 u14 14) u78 78),Z966,Z966⟩,⟨Z1815,Z6184,Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z7170,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4170,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1169,(R Z5204 u120 120),Z1169,Z1169⟩,⟨Z2050,Z6498,Z2050,Z2050⟩,⟨(R u57 Z2951 57),Z7602,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z387,(R Z4499 u120 120),Z387,Z387⟩,⟨Z1346,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1346,Z1346⟩,⟨Z2236,Z6682,Z2236,Z2236⟩,Z3373⟩,⟨⟨(R u16 (R u15 Z708 15) 16),(R (R (R Z4767 u14 14) u78 78) u127 127),(R u16 (R u15 Z708 15) 16),(R u16 (R u15 Z708 15) 16)⟩,⟨(R u96 Z1637 96),Z6002,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6949,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3696⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4869 u14 14) u78 78) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),Z6224,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),Z7221,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4003 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1065 117),(R (R (R Z4893 u14 14) u78 78) u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1937,Z6282,Z1937,Z1937⟩,⟨(R u117 Z2785 117),(R Z7261 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4250 u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1211,(R Z5303 u120 120),Z1211,Z1211⟩,⟨(R u121 Z2128 121),Z6550,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7709,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4616 u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1447,(R (R Z5770 u112 112) u120 120),Z1447,Z1447⟩,⟨Z2295,(R Z6775 u46 46),Z2295,Z2295⟩,Z3495⟩,⟨⟨(R u65 Z851 65),(R (R Z4793 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1738,Z6074,Z1738,Z1738⟩,⟨Z2613,Z7028,Z2613,Z2613⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4029 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1113,(R Z5092 u91 91),Z1113,Z1113⟩,⟨Z1973,Z6394,Z1973,Z1973⟩,⟨(R Z2881 u64 64),(R Z7349 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z270,(R Z4330 u91 91),Z270,Z270⟩,⟨(R Z1282 u91 91),(R Z5398 u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2182,Z6592,Z2182,Z2182⟩,⟨(R u124 Z3102 124),Z7779,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z4674,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1499,(R (R Z5842 u112 112) u127 127),Z1499,Z1499⟩,⟨Z2345,(R Z6874 u46 46),Z2345,Z2345⟩,Z3581⟩,⟨⟨Z913,(R (R Z4814 u14 14) u78 78),Z913,Z913⟩,⟨Z1773,Z6142,Z1773,Z1773⟩,⟨Z2672,Z7123,Z2672,Z2672⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4127,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1130,(R (R Z5176 u112 112) u126 126),Z1130,Z1130⟩,⟨(R u103 Z2022 103),Z6458,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u121 Z2935 121),Z7520,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4398,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1325,(R Z5476 u91 91),Z1325,Z1325⟩,⟨Z2219,Z6646,Z2219,Z2219⟩,⟨Z3237,Z7835,Z3237,Z3237⟩⟩,⟨⟨Z599,(R (R Z4752 u14 14) u78 78),Z599,Z599⟩,⟨(R u15 Z1565 15),Z5958,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2417 15),Z6910,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3633⟩,⟨⟨Z970,(R (R (R Z4845 u14 14) u78 78) u120 120),Z970,Z970⟩,⟨(R u4 Z1827 4),Z6192,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),Z7179,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4182 u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1178,(R (R Z5215 u91 91) u112 112),Z1178,Z1178⟩,⟨(R u103 Z2057 103),Z6514,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2955 57),(R Z7639 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4562 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1363,(R Z5547 u120 120),Z1363,Z1363⟩,⟨Z2240,Z6702,Z2240,Z2240⟩,Z3382⟩,⟨⟨(R u16 (R u15 Z712 15) 16),(R (R Z4772 u14 14) u78 78),(R u16 (R u15 Z712 15) 16),(R u16 (R u15 Z712 15) 16)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z6016 u46 46),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6977,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3725⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4874 u14 14) u78 78) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1863 68),Z6246,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),Z7225,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R Z3979 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4013 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1087,(R (R (R (R Z4899 u14 14) u78 78) u120 120) u126 126),Z1087,Z1087⟩,⟨Z1952,Z6354,Z1952,Z1952⟩,⟨Z2806,Z7272,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z212 65),(R Z4256 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1222 96),(R (R Z5312 u126 126) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2161 u46 46),(R Z6556 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7724,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4644 u126 126),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1472,(R (R Z5788 u126 126) u127 127),Z1472,Z1472⟩,⟨(R Z2318 u46 46),(R Z6814 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3506⟩,⟨⟨Z882,(R (R (R Z4798 u14 14) u78 78) u127 127),Z882,Z882⟩,⟨Z1744,Z6090,Z1744,Z1744⟩,⟨Z2639,Z7037,Z2639,Z2639⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4035 u14 14) u78 78) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1117,Z5106,Z1117,Z1117⟩,⟨(R u103 Z2005 103),Z6410,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u57 Z2917 57),Z7364,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4344 u91 91) u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1299,(R Z5407 u127 127),Z1299,Z1299⟩,⟨Z2186,Z6608,Z2186,Z2186⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7787 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4680 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1509,(R (R (R Z5849 u112 112) u120 120) u127 127),Z1509,Z1509⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),Z6885,(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,Z3586⟩,⟨⟨Z917,(R (R (R Z4819 u14 14) u78 78) u112 112),Z917,Z917⟩,⟨(R Z1790 u39 39),(R Z6154 u46 46),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2690 u60 60),(R Z7133 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4143,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1151,(R (R Z5189 u120 120) u127 127),Z1151,Z1151⟩,⟨(R u103 Z2026 103),Z6474,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u121 Z2939 121),(R Z7553 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4474,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1330,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1330,Z1330⟩,⟨Z2224,(R Z6660 u46 46),Z2224,Z2224⟩,⟨Z3339,(R Z7844 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4758 u14 14) u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u15 Z1569 15),Z5978,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u16 Z2461 16),Z6914,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3642⟩,⟨⟨(R u4 Z980 4),(R (R Z4860 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),Z6202,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),Z7185,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4192,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,Z5229,Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6526,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7649,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4574 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R Z5557 u126 126),Z1394,Z1394⟩,⟨Z2247,Z6721,Z2247,Z2247⟩,Z3417⟩,⟨⟨(R u15 Z716 15),(R (R (R Z4777 u14 14) u78 78) u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u1 Z1663 1),Z6034,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,Z6989,Z2582,Z2582⟩,Z3730⟩,⟨⟨(R u68 Z1016 68),(R (R Z4878 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6253,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2751 117),Z7235,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R (R Z3983 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3988 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z4884 u14 14) u78 78) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6262,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2756 53),Z7246,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z172 68),Z4218,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1198,(R Z5257 u127 127),Z1198,Z1198⟩,⟨(R u121 Z2115 121),Z6540,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2999,(R Z7678 u46 46),Z2999,Z2999⟩⟩,⟨⟨Z440,(R Z4594 u112 112),Z440,Z440⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5575 u126 126),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2268 u60 60),Z6748,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3465⟩,⟨⟨(R (R u16 (R Z784 u14 14) 16) u32 32),(R (R (R Z4784 u14 14) u78 78) u91 91),(R (R u16 (R Z784 u14 14) 16) u32 32),(R (R u16 (R Z784 u14 14) 16) u32 32)⟩,⟨Z1706,Z6050,Z1706,Z1706⟩,⟨Z2605,Z7003,Z2605,Z2605⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4022 u14 14) u78 78) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1099,Z5061,Z1099,Z1099⟩,⟨Z1964,Z6370,Z1964,Z1964⟩,⟨(R u53 Z2819 53),Z7284,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z225,Z4292,Z225,Z225⟩,⟨(R u57 Z1248 57),(R Z5338 u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2173,Z6570,Z2173,Z2173⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7754,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z523,(R Z4656 u112 112),Z523,Z523⟩,⟨Z1485,Z5802,Z1485,Z1485⟩,⟨Z2325,(R Z6835 u46 46),Z2325,Z2325⟩,Z3546⟩,⟨⟨Z895,(R (R (R Z4805 u14 14) u78 78) u91 91),Z895,Z895⟩,⟨Z1755,Z6122,Z1755,Z1755⟩,⟨Z2661,(R Z7091 u46 46),Z2661,Z2661⟩,Z3793⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4044 u14 14) u78 78) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1123,(R Z5134 u120 120),Z1123,Z1123⟩,⟨(R u103 Z2011 103),Z6426,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u57 Z2928 57),(R Z7393 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4365 u91 91) u127 127),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1311,(R (R Z5424 u91 91) u112 112),Z1311,Z1311⟩,⟨Z2194,Z6622,Z2194,Z2194⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7804 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4714 u120 120) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1527 96),(R (R Z5862 u126 126) u127 127),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2404,Z6899,Z2404,Z2404⟩,Z3595⟩,⟨⟨Z942,(R (R (R Z4825 u14 14) u78 78) u127 127),Z942,Z942⟩,⟨(R u103 Z1802 103),Z6172,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u124 Z2706 124),(R Z7159 u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4163 u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1161,Z5200,Z1161,Z1161⟩,⟨Z2044,Z6493,Z2044,Z2044⟩,⟨(R u121 Z2944 121),Z7586,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4487 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,(R (R Z5502 u91 91) u127 127),Z1338,Z1338⟩,⟨Z2232,(R Z6676 u46 46),Z2232,Z2232⟩,Z3355⟩,⟨⟨(R Z651 u79 79),(R (R Z4763 u14 14) u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1581 96),Z5992,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6926,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3651⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4866 u14 14) u78 78) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1851 68),(R Z6218 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2739 117),Z7217,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3994 u14 14) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1058 117),(R (R Z4889 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,Z6274,Z1924,Z1924⟩,⟨(R u53 Z2760 53),Z7258,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4230,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1208 u32 32),(R (R Z5296 u112 112) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2123 121),Z6546,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),(R Z7693 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z470,Z4602,Z470,Z470⟩,⟨(R u124 Z1436 124),(R (R Z5586 u126 126) u127 127),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 Z2282 124),Z6759,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3489⟩,⟨⟨(R u65 Z843 65),(R (R Z4790 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,Z6062,Z1734,Z1734⟩,⟨Z2609,(R Z7012 u46 46),Z2609,Z2609⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4026 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,Z5079,Z1105,Z1105⟩,⟨Z1968,(R Z6386 u46 46),Z1968,Z1968⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7339 u46 46),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z257,(R Z4311 u127 127),Z257,Z257⟩,⟨(R u121 Z1271 121),(R Z5378 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2179,(R Z6586 u46 46),Z2179,Z2179⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7760,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4667 u112 112) u126 126),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1496,(R Z5838 u112 112),Z1496,Z1496⟩,⟨Z2336,Z6861,Z2336,Z2336⟩,Z3566⟩,⟨⟨Z903,(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),Z903,Z903⟩,⟨Z1763,Z6132,Z1763,Z1763⟩,⟨Z2667,Z7115,Z2667,Z2667⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4048 u14 14) u78 78) u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1127,(R Z5158 u112 112),Z1127,Z1127⟩,⟨(R u103 Z2018 103),Z6450,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u121 Z2932 121),Z7513,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4382,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1319,(R (R Z5469 u91 91) u120 120),Z1319,Z1319⟩,⟨Z2214,(R Z6638 u46 46),Z2214,Z2214⟩,⟨(R Z3233 u64 64),Z7821,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4719 u120 120) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1551 u78 78) u126 126),Z5914,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u15 Z2411 15),Z6907,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3613⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4842 u14 14) u78 78) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1818,Z6186,Z1818,Z1818⟩,⟨(R u53 Z2722 53),Z7176,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4171,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1172,(R Z5207 u127 127),Z1172,Z1172⟩,⟨(R Z2052 u39 39),Z6502,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2952 57),(R Z7619 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4500 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1347,(R Z5530 u126 126),Z1347,Z1347⟩,⟨Z2237,(R Z6690 u46 46),Z2237,Z2237⟩,Z3375⟩,⟨⟨(R u16 (R u15 Z709 15) 16),(R (R Z4768 u14 14) u78 78),(R u16 (R u15 Z709 15) 16),(R u16 (R u15 Z709 15) 16)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6006,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6954,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3710⟩,⟨⟨(R u68 Z1004 68),(R (R Z4870 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),Z6226,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2743 117),Z7222,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4004 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1948 u46 46),Z6284,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2786 117),Z7262,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4251 u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1213 96),(R Z5306 u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2136,Z6552,Z2136,Z2136⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7718,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4622 u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1469,(R Z5778 u127 127),Z1469,Z1469⟩,⟨Z2310,Z6776,Z2310,Z2310⟩,Z3498⟩,⟨⟨Z859,(R (R Z4794 u14 14) u78 78),Z859,Z859⟩,⟨Z1739,Z6078,Z1739,Z1739⟩,⟨Z2623,(R Z7031 u46 46),Z2623,Z2623⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4032 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R (R Z5095 u91 91) u112 112),Z1114,Z1114⟩,⟨Z1974,Z6402,Z1974,Z1974⟩,⟨(R Z2883 u64 64),Z7353,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4334 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1288,(R (R Z5399 u112 112) u120 120),Z1288,Z1288⟩,⟨Z2183,Z6594,Z2183,Z2183⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7782,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4676,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1500,(R (R Z5845 u112 112) u126 126),Z1500,Z1500⟩,⟨Z2346,(R Z6878 u46 46),Z2346,Z2346⟩,Z3582⟩,⟨⟨Z914,(R (R Z4816 u14 14) u78 78),Z914,Z914⟩,⟨(R Z1787 u39 39),Z6146,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2673,(R Z7124 u46 46),Z2673,Z2673⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4130 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,(R Z5179 u120 120),Z1134,Z1134⟩,⟨(R u103 Z2023 103),Z6462,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u121 Z2936 121),Z7522,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4406 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1326,(R (R Z5479 u91 91) u126 126),Z1326,Z1326⟩,⟨Z2220,Z6654,Z2220,Z2220⟩,⟨Z3317,(R Z7837 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1566,Z5962,Z1566,Z1566⟩,⟨(R u15 Z2420 15),Z6911,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3635⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4847 u14 14) u78 78) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z6193,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),Z7182,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4186 u127 127),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1179,(R (R Z5221 u91 91) u127 127),Z1179,Z1179⟩,⟨(R u103 Z2060 103),(R Z6518 u46 46),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2956 57),Z7640,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4563 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1364,(R Z5549 u126 126),Z1364,Z1364⟩,⟨Z2241,Z6704,Z2241,Z2241⟩,Z3412⟩,⟨⟨(R u16 (R u15 Z713 15) 16),(R (R Z4774 u14 14) u78 78),(R u16 (R u15 Z713 15) 16),(R u16 (R u15 Z713 15) 16)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6018,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2560,(R Z6978 u46 46),Z2560,Z2560⟩,Z3726⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z4875 u14 14) u78 78) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,Z6248,Z1871,Z1871⟩,⟨(R u117 Z2748 117),Z7227,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R (R Z3980 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4015 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R (R (R (R Z4900 u14 14) u78 78) u120 120) u127 127),Z1088,Z1088⟩,⟨Z1954,Z6358,Z1954,Z1954⟩,⟨(R u53 Z2807 53),Z7273,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4266,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1231 u120 120),(R (R Z5320 u91 91) u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2163,Z6557,Z2163,Z2163⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7727 u46 46),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z493,(R Z4650 u112 112),Z493,Z493⟩,⟨Z1473,(R Z5789 u112 112),Z1473,Z1473⟩,⟨(R Z2319 u46 46),Z6821,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3531⟩,⟨⟨Z885,(R (R (R Z4799 u14 14) u78 78) u91 91),Z885,Z885⟩,⟨Z1746,Z6092,Z1746,Z1746⟩,⟨Z2646,Z7042,Z2646,Z2646⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4036 u14 14) u78 78) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1118,(R Z5108 u112 112),Z1118,Z1118⟩,⟨(R u103 Z2007 103),Z6412,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2918 57),Z7365,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z281,(R Z4346 u91 91),Z281,Z281⟩,⟨Z1300,(R Z5411 u127 127),Z1300,Z1300⟩,⟨Z2187,Z6610,Z2187,Z2187⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7788,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4686 u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1518,(R (R (R Z5852 u112 112) u126 126) u127 127),Z1518,Z1518⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6889,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,Z3589⟩,⟨⟨Z935,(R (R Z4820 u14 14) u78 78),Z935,Z935⟩,⟨(R Z1791 u39 39),Z6158,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2692 u60 60),Z7140,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4150,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1153,(R (R Z5192 u126 126) u127 127),Z1153,Z1153⟩,⟨(R u103 Z2027 103),(R Z6478 u46 46),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u121 Z2940 121),(R Z7561 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4478,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1331,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1331,Z1331⟩,⟨Z2225,Z6662,Z2225,Z2225⟩,⟨Z3341,(R Z7849 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4759 u14 14) u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u15 Z1570 15),Z5982,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u16 Z2463 16),Z6915,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3644⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4861 u14 14) u78 78) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),Z6206,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),(R Z7211 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4194 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1186,(R Z5231 u120 120),Z1186,Z1186⟩,⟨(R u57 Z2089 57),Z6533,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7657,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4576 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1397,(R Z5558 u127 127),Z1397,Z1397⟩,⟨Z2249,Z6725,Z2249,Z2249⟩,Z3418⟩,⟨⟨(R u15 Z723 15),(R (R Z4778 u14 14) u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u1 Z1672 1),Z6036,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2585,Z6992,Z2585,Z2585⟩,Z3732⟩,⟨⟨Z1023,(R (R (R Z4879 u14 14) u78 78) u120 120),Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z6254,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),Z7242,(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R (R Z3984 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1043 53),(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6266,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2757 53),Z7252,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4222,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1203 u32 32),Z5277,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2117 121),Z6541,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3010 57),Z7679,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4596 u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1431 96),(R Z5576 u127 127),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u124 Z2271 124),Z6750,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3470⟩,⟨⟨Z811,(R (R Z4785 u14 14) u78 78),Z811,Z811⟩,⟨Z1712,Z6054,Z1712,Z1712⟩,⟨Z2606,Z7004,Z2606,Z2606⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4023 u14 14) u78 78) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,Z5067,Z1101,Z1101⟩,⟨Z1965,Z6374,Z1965,Z1965⟩,⟨(R u53 Z2821 53),(R Z7287 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4296,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1250 57),(R Z5339 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2175,Z6574,Z2175,Z2175⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7755 u46 46),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4657 u112 112) u120 120),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1487,(R (R Z5812 u120 120) u126 126),Z1487,Z1487⟩,⟨Z2328,Z6853,Z2328,Z2328⟩,Z3547⟩,⟨⟨Z897,(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),Z897,Z897⟩,⟨Z1760,Z6126,Z1760,Z1760⟩,⟨Z2663,(R Z7103 u46 46),Z2663,Z2663⟩,Z3794⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4045 u14 14) u78 78) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1124,(R Z5136 u126 126),Z1124,Z1124⟩,⟨(R u103 Z2012 103),Z6430,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z2929 57),Z7501,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z334,(R (R Z4366 u91 91) u127 127),Z334,Z334⟩,⟨Z1313,(R (R Z5430 u91 91) u127 127),Z1313,Z1313⟩,⟨Z2198,Z6630,Z2198,Z2198⟩,⟨(R (R Z3182 u46 46) u64 64),Z7806,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4716 u120 120) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1528 96),(R (R Z5865 u120 120) u127 127),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u15 Z2405 15),Z6901,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3596⟩,⟨⟨Z950,(R (R Z4839 u14 14) u78 78),Z950,Z950⟩,⟨(R u103 Z1803 103),Z6178,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u124 Z2707 124),Z7160,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3843⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4166,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1163,Z5202,Z1163,Z1163⟩,⟨Z2046,Z6494,Z2046,Z2046⟩,⟨(R u121 Z2945 121),(R Z7593 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4490,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1339,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1339,Z1339⟩,⟨Z2233,Z6678,Z2233,Z2233⟩,Z3357⟩,⟨⟨(R u16 (R u15 Z706 15) 16),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u16 (R u15 Z706 15) 16),(R u16 (R u15 Z706 15) 16)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),Z5994,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6928 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3675⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4867 u14 14) u78 78) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),(R Z6220 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),Z7218,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3995 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1059 117),(R (R (R Z4890 u14 14) u78 78) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1925,(R Z6278 u46 46),Z1925,Z1925⟩,⟨(R u53 Z2761 53),Z7259,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4240 u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1209,(R (R Z5297 u112 112) u127 127),Z1209,Z1209⟩,⟨(R u121 Z2125 121),Z6548,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3014 57),Z7702,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z476,Z4604,Z476,Z476⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z5696 u126 126),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R u124 Z2284 124),(R Z6760 u46 46),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3491⟩,⟨⟨(R u65 Z845 65),(R (R Z4791 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,Z6064,Z1735,Z1735⟩,⟨Z2610,Z7013,Z2610,Z2610⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4027 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,(R Z5081 u112 112),Z1108,Z1108⟩,⟨Z1971,(R Z6388 u46 46),Z1971,Z1971⟩,⟨Z2878,Z7340,Z2878,Z2878⟩⟩,⟨⟨Z258,(R Z4314 u91 91),Z258,Z258⟩,⟨(R u121 Z1279 121),(R Z5386 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,(R Z6588 u46 46),Z2180,Z2180⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7763 u46 46),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z546,(R (R Z4668 u112 112) u126 126),Z546,Z546⟩,⟨Z1497,(R (R Z5839 u112 112) u120 120),Z1497,Z1497⟩,⟨Z2342,(R Z6865 u46 46),Z2342,Z2342⟩,Z3575⟩,⟨⟨Z908,(R (R (R (R Z4811 u14 14) u78 78) u91 91) u126 126),Z908,Z908⟩,⟨Z1764,Z6134,Z1764,Z1764⟩,⟨Z2669,Z7119,Z2669,Z2669⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4122,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1128,Z5159,Z1128,Z1128⟩,⟨(R u103 Z2020 103),Z6453,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u121 Z2933 121),Z7517,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4394 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1320,(R (R Z5471 u91 91) u126 126),Z1320,Z1320⟩,⟨Z2215,Z6642,Z2215,Z2215⟩,⟨(R Z3234 u64 64),Z7825,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4730 u126 126) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1553,Z5923,Z1553,Z1553⟩,⟨Z2413,Z6908,Z2413,Z2413⟩,Z3620⟩,⟨⟨(R Z968 u91 91),(R (R Z4843 u14 14) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1822 4),Z6188,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),Z7177,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4174 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1176,(R Z5208 u91 91),Z1176,Z1176⟩,⟨(R Z2053 u39 39),Z6506,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2953 57),Z7620,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4510 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1349,(R Z5531 u127 127),Z1349,Z1349⟩,⟨Z2238,(R Z6692 u46 46),Z2238,Z2238⟩,Z3376⟩,⟨⟨(R u16 (R u15 Z710 15) 16),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u16 (R u15 Z710 15) 16),(R u16 (R u15 Z710 15) 16)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6010,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6968,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3719⟩,⟨⟨(R u68 Z1006 68),(R (R Z4871 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),Z6238,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),(R Z7223 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R (R Z3977 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4010 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1069 117),(R (R (R Z4896 u14 14) u78 78) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1950 u46 46),Z6286,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2789 117),(R Z7268 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4252 u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1216 96),(R (R Z5308 u120 120) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2151,(R Z6553 u46 46),Z2151,Z2151⟩,⟨(R u121 Z3039 121),(R Z7719 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z490,Z4626,Z490,Z490⟩,⟨Z1470,(R (R Z5784 u120 120) u126 126),Z1470,Z1470⟩,⟨Z2313,Z6798,Z2313,Z2313⟩,Z3503⟩,⟨⟨Z864,(R (R (R Z4795 u14 14) u78 78) u120 120),Z864,Z864⟩,⟨Z1740,Z6082,Z1740,Z1740⟩,⟨Z2634,(R Z7032 u46 46),Z2634,Z2634⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4033 u14 14) u78 78) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,(R (R Z5101 u91 91) u127 127),Z1115,Z1115⟩,⟨Z1975,Z6406,Z1975,Z1975⟩,⟨(R u57 Z2914 57),(R Z7358 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4341 u91 91) u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1289,(R (R Z5401 u112 112) u126 126),Z1289,Z1289⟩,⟨Z2184,Z6602,Z2184,Z2184⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7783 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4678 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1505,(R (R Z5846 u112 112) u127 127),Z1505,Z1505⟩,⟨Z2347,(R Z6879 u46 46),Z2347,Z2347⟩,Z3583⟩,⟨⟨Z915,(R (R Z4817 u14 14) u78 78),Z915,Z915⟩,⟨(R Z1788 u39 39),Z6148,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2678,Z7126,Z2678,Z2678⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4134,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R Z5182 u127 127),Z1135,Z1135⟩,⟨(R u103 Z2024 103),Z6466,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z2937 121),(R Z7527 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4414 u126 126),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1328,(R (R Z5480 u91 91) u127 127),Z1328,Z1328⟩,⟨Z2221,Z6656,Z2221,Z2221⟩,⟨Z3331,(R Z7838 u46 46),Z3331,Z3331⟩⟩,⟨⟨Z644,(R (R Z4754 u14 14) u78 78),Z644,Z644⟩,⟨(R u15 Z1567 15),Z5966,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u103 Z2438 103),Z6912,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3637⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4848 u14 14) u78 78) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),Z6194,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),Z7183,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4187 u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1180,Z5223,Z1180,Z1180⟩,⟨(R (R Z2082 u112 112) u120 120),Z6522,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R Z2972 u60 60),Z7641,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u65 Z422 65),Z4566,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1366,(R Z5550 u127 127),Z1366,Z1366⟩,⟨Z2242,Z6717,Z2242,Z2242⟩,Z3413⟩,⟨⟨(R u16 (R u15 Z714 15) 16),(R (R Z4775 u14 14) u78 78),(R u16 (R u15 Z714 15) 16),(R u16 (R u15 Z714 15) 16)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6020,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2576,Z6987,Z2576,Z2576⟩,Z3727⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z4876 u14 14) u78 78) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1877 53),Z6250,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2749 117),Z7233,(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R (R Z3981 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4016 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1090,(R (R (R (R Z4903 u14 14) u78 78) u126 126) u127 127),Z1090,Z1090⟩,⟨Z1961,Z6361,Z1961,Z1961⟩,⟨(R u53 Z2808 53),Z7275,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4274,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1235,(R (R Z5326 u91 91) u127 127),Z1235,Z1235⟩,⟨Z2166,Z6560,Z2166,Z2166⟩,⟨(R u124 Z3086 124),Z7730,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z503,(R Z4651 u112 112),Z503,Z503⟩,⟨Z1476,(R Z5795 u127 127),Z1476,Z1476⟩,⟨Z2321,Z6823,Z2321,Z2321⟩,Z3534⟩,⟨⟨Z887,(R (R (R Z4801 u14 14) u78 78) u91 91),Z887,Z887⟩,⟨Z1749,Z6094,Z1749,Z1749⟩,⟨Z2649,(R Z7049 u46 46),Z2649,Z2649⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4041 u14 14) u78 78) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1119,(R Z5111 u120 120),Z1119,Z1119⟩,⟨(R u103 Z2008 103),Z6414,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2921 57),Z7367,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4354 u91 91) u120 120),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1302,(R (R Z5414 u120 120) u127 127),Z1302,Z1302⟩,⟨Z2188,(R Z6614 u46 46),Z2188,Z2188⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7791 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4690 u127 127),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5856 u127 127),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),Z6895,(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,Z3591⟩,⟨⟨Z938,(R (R Z4821 u14 14) u78 78),Z938,Z938⟩,⟨(R u103 Z1792 103),Z6160,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u124 Z2694 124),Z7142,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4154,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1155,(R Z5193 u91 91),Z1155,Z1155⟩,⟨(R u103 Z2028 103),(R Z6480 u46 46),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u121 Z2941 121),Z7567,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4480,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1335,(R Z5494 u91 91),Z1335,Z1335⟩,⟨Z2226,Z6664,Z2226,Z2226⟩,Z3351⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4760 u14 14) u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1571,Z5986,Z1571,Z1571⟩,⟨(R u16 Z2472 16),Z6921,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3645⟩,⟨⟨(R u4 Z984 4),(R (R Z4862 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),Z6210,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),Z7212,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4198,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1189,(R Z5233 u126 126),Z1189,Z1189⟩,⟨(R u57 Z2095 57),Z6534,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2980 121),Z7664,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4582 u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1415 u32 32),(R (R Z5570 u112 112) u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2264,Z6728,Z2264,Z2264⟩,Z3420⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4780 u14 14) u78 78) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u65 Z1689 65),Z6038,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,Z6996,Z2598,Z2598⟩,Z3733⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z4881 u14 14) u78 78) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1905 117),Z6256,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2753,Z7243,Z2753,Z2753⟩,(R (R Z3985 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29922 ok29922)
