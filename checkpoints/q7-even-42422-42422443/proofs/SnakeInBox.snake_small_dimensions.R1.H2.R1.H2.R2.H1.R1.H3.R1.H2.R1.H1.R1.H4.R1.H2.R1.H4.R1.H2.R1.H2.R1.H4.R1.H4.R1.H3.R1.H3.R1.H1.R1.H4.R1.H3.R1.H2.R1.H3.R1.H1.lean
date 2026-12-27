import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s36692 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227913) (lf 108861583835156) (lf 90117)) (node (lf 2080563215) (lf 963872583764852794) (lf 2080563215) (lf 2080563215)) (node (lf 68723570860077) (lf 9150503889449974857772) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 1022435872199081998) (lf 1843297) (lf 1843297))) (node (node (lf 1646725) (lf 3227961) (lf 6936768495413189017636) (lf 1646725)) (node (lf 10847144907794660253702) (lf 17046757502) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 125907840311491) (lf 1116994970222805044) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835915977) (lf 1022421580024102948) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288473613) (lf 3539313) (lf 3288473613) (lf 3288473613)) (node (lf 103915728511141) (lf 126450682724380) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832738445) (lf 117661435084876) (lf 14832738445) (lf 14832738445)) (node (lf 8523735119) (lf 5903597691702104670220) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416393367) (lf 1035914784640122910) (lf 12416393367) (lf 12416393367)) (node (lf 1466515) (lf 9371729702649489375262) (lf 1466515) (lf 1466515)) (node (lf 5973401683) (lf 131956697071716) (lf 5973401683) (lf 5973401683)) (node (lf 8523800663) (lf 6493947546356924235790) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597573) (lf 3227925) (lf 103364159832086) (lf 1597573)) (node (lf 855771900802187406) (lf 963882479369502796) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1432179320012783646) (lf 9298167914032467279916) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1859779) (lf 1044959918052671508) (lf 1859779) (lf 1859779))) (node (node (lf 11476770955) (lf 3227973) (lf 127554489745446) (lf 11476770955)) (node (lf 3825541157) (lf 1144040758115811430) (lf 3825541157) (lf 3825541157)) (node (lf 118211393151171) (lf 15033172020) (lf 118211393151171) (lf 118211393151171)) (node (lf 893003) (lf 15235072038) (lf 893003) (lf 893003))) (node (node (lf 3422740499) (lf 3473789) (lf 3422740499) (lf 3422740499)) (node (lf 1433647) (lf 13825064988) (lf 1433647) (lf 1433647)) (node (lf 15101190349) (lf 9150621000632472748108) (lf 15101190349) (lf 15101190349)) (node (lf 13577312605488510992432) (lf 8117243009348296425484) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 102815008776331) (lf 1035922481221517356) (lf 102815008776331) (lf 102815008776331)) (node (lf 16577405079) (lf 117658348077086) (lf 16577405079) (lf 16577405079)) (node (lf 1108004270019068054) (lf 9371972933313251541088) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13872496543863466033208) (lf 8560117990604973473806) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1220741) (lf 3490077) (lf 6936804518712649908250) (lf 1220741)) (node (lf 15100813465) (lf 13825515598) (lf 15100813465) (lf 15100813465)) (node (lf 17114325151) (lf 9297996778346138517550) (lf 17114325151) (lf 17114325151)) (node (lf 9003074083391570215076) (lf 1022405086678351898) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552868493) (lf 3178845) (lf 107764756545596) (lf 112711552868493)) (node (lf 1400875) (lf 1008893184392282140) (lf 1400875) (lf 1400875)) (node (lf 1646791) (lf 1080990361923141684) (lf 1646791) (lf 1646791)) (node (lf 2056363) (lf 1044959920468590648) (lf 2056363) (lf 2056363))) (node (node (lf 10182728842672787832836) (lf 102258473926661) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 131404458745999) (lf 1026943867054456860) (lf 131404458745999) (lf 131404458745999)) (node (lf 1008919579920498832) (lf 8486511193479468286030) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2007267) (lf 8117306059743079727116) (lf 2007267) (lf 2007267))) (node (node (lf 51131384569883) (lf 1080959577006932014) (lf 51131384569883) (lf 51131384569883)) (node (lf 1405154423310975000) (lf 9150611968144450551838) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123709622509721) (lf 9372081028500401651824) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089211) (lf 82473304375316) (lf 2089211) (lf 2089211)))) (node (node (node (lf 139269) (lf 3375405) (lf 90170691190816) (lf 139269)) (node (lf 88253503491431971867082756) (lf 1144031962157006934) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103366442483872) (lf 131953073193006) (lf 103366442483872) (lf 103366442483872)) (node (lf 1908841) (lf 1022418281220735008) (lf 1908841) (lf 1908841))) (node (node (lf 113810124972175) (lf 3359079) (lf 120960775323736) (lf 113810124972175)) (node (lf 33538393350181) (lf 1116987273641295900) (lf 33538393350181) (lf 33538393350181)) (node (lf 927853687049044106) (lf 123157785346106) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177933) (lf 16845930564) (lf 16175177933) (lf 16175177933))) (node (node (lf 14429642899) (lf 136347495137287) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849709) (lf 1135043453861691420) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832836805) (lf 8855446079352376918102) (lf 14832836805) (lf 14832836805)) (node (lf 8121131109) (lf 8560181039900245147660) (lf 8121131109) (lf 8121131109))) (node (node (lf 18144022454287) (lf 125351036878853) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178124558541550600218) (lf 1008900880973856812) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305037) (lf 1022425976460066828) (lf 15101305037) (lf 15101305037)) (node (lf 8523800639) (lf 90169885884436) (lf 8523800639) (lf 8523800639))))) (node (node (node (node (lf 155655) (lf 3178765) (lf 5903651740395191353366) (lf 155655)) (node (lf 88521357615247) (lf 12483354682) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810909) (lf 8265069181109560524844) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555800609) (lf 16845488142) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1384601) (lf 3359035) (lf 101166076067876) (lf 1384601)) (node (lf 15503532199) (lf 1035953267547095140) (lf 15503532199) (lf 15503532199)) (node (lf 15369609413) (lf 963882476215304244) (lf 15369609413) (lf 15369609413)) (node (lf 132506789388457) (lf 15235055652) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11879456911) (lf 3252619) (lf 11879456911) (lf 11879456911)) (node (lf 130304812916909) (lf 139646432870428) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854107422429315212) (lf 126457528238156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 7010402336126691033100) (lf 17114734831) (lf 17114734831))) (node (node (lf 14563877013) (lf 94566925893676) (lf 14563877013) (lf 14563877013)) (node (lf 33538930286629) (lf 1026907583170379806) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 131956831289446) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 84671925010446) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1335435) (lf 3162391) (lf 127553416003606) (lf 1335435)) (node (lf 53328528793629) (lf 1008918475643289676) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325179) (lf 9371981911925203976236) (lf 17114325179) (lf 17114325179)) (node (lf 64328208785445) (lf 1022405086409916438) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 13624270987) (lf 3211591) (lf 104465416306736) (lf 13624270987)) (node (lf 7046897705) (lf 1135043454465704056) (lf 7046897705) (lf 7046897705)) (node (lf 7896134315035445444742) (lf 16643981364) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 1022425978875985968) (lf 1958125) (lf 1958125))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 34637770711055) (lf 1080977167783411740) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174932169) (lf 8265105228598277226574) (lf 16174932169) (lf 16174932169)) (node (lf 16175194289) (lf 6936669403027247153164) (lf 16175194289) (lf 16175194289))) (node (node (lf 102265185853578) (lf 1144008872278605868) (lf 102265185853578) (lf 102265185853578)) (node (lf 12819161239) (lf 9298122870339612098590) (lf 12819161239) (lf 12819161239)) (node (lf 1777753) (lf 9372081019704308629600) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 8560145012202737745934) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 122887) (lf 3244321) (lf 8117414153830718210074) (lf 122887)) (node (lf 2617548835) (lf 1080977169192976462) (lf 2617548835) (lf 2617548835)) (node (lf 12819308721) (lf 113261375242286) (lf 12819308721) (lf 12819308721)) (node (lf 108203214782563847118798886) (lf 1022418280818081818) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918828891447050372) (lf 3342685) (lf 8117540273311982485564) (lf 918828891447050372)) (node (lf 11745468587) (lf 1116979577059786780) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 1135039055815114804) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 1022435875286089788) (lf 7584194661) (lf 7584194661))) (node (node (lf 83572884127876) (lf 229381) (lf 83572884127876) (lf 83572884127876)) (node (lf 8781505959783715651726) (lf 1135030259721961500) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1080987069563076752) (lf 9371981930616901648462) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 2023651) (lf 8560081960708442816524) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477261) (lf 1144009971790233646) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515673) (lf 9371981904228622581790) (lf 1515673) (lf 1515673)) (node (lf 15101272217) (lf 1022398488668962828) (lf 15101272217) (lf 15101272217)) (node (lf 14020088513050675347516) (lf 84672327663636) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 335897) (lf 3506477) (lf 101165807632416) (lf 335897)) (node (lf 125905692565667) (lf 15301927012) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 8412724199592309817390) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755017) (lf 1022424878290599968) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113811198697611) (lf 3342697) (lf 113811198697611) (lf 113811198697611)) (node (lf 33538124849165) (lf 1008901980485435420) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458688525) (lf 136351925076026) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906676909) (lf 15235334214) (lf 15906676909) (lf 15906676909))) (node (node (lf 1677910037) (lf 783713205641134110) (lf 1677910037) (lf 1677910037)) (node (lf 11879686313) (lf 6862963501421172195358) (lf 11879686313) (lf 11879686313)) (node (lf 14564237461) (lf 9371972927815693402198) (lf 14564237461) (lf 14564237461)) (node (lf 7852564533) (lf 120955675049996) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636831121431) (lf 126452763508788) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399583387) (lf 7527109346167288709164) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553499295948) (lf 9396051980) (lf 138553499295948) (lf 138553499295948)) (node (lf 1148555360443678910) (lf 7010591491709087449108) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 548875) (lf 3293453) (lf 6789122477532624715798) (lf 548875)) (node (lf 105014166282383) (lf 1026922978548154426) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021037) (lf 123156845821996) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101304993) (lf 1022407285298987028) (lf 15101304993) (lf 15101304993))) (node (node (lf 1138699) (lf 3506491) (lf 8560181053094384680996) (lf 1138699)) (node (lf 15503581351) (lf 1117018059967332359) (lf 15503581351) (lf 15503581351)) (node (lf 56630687948871) (lf 1144026463994478644) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803241) (lf 1022420480646676518) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1187981) (lf 3449251) (lf 1187981) (lf 1187981)) (node (lf 130303739076749) (lf 1026922976333217820) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197967) (lf 139651667968076) (lf 13893197967) (lf 13893197967)) (node (lf 16040911055) (lf 5903624713299868942348) (lf 16040911055) (lf 16040911055))) (node (node (lf 7969822190145161576596) (lf 918828891043889196) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 64325524299797) (lf 9297996769550045495326) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441748119) (lf 136355548954736) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089207) (lf 87970459942926) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1597603) (lf 3293463) (lf 8117288053041151606810) (lf 1597603)) (node (lf 87046200935750735069642768) (lf 1035940073541779532) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12819226783) (lf 837765192095268910) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076771388835266596) (lf 1022413882503069718) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1155085) (lf 3457357) (lf 120958090969136) (lf 1155085)) (node (lf 15637749927) (lf 774706000279355420) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 1035951066443415604) (lf 1646665) (lf 1646665)) (node (lf 1941675) (lf 11811971120) (lf 1941675) (lf 1941675))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 105015240155303) (lf 1144031961552699420) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101173961) (lf 123159127523406) (lf 15101173961) (lf 15101173961)) (node (lf 1085498367919587504) (lf 84671790792716) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 18143888236557) (lf 918829990421299246) (lf 18143888236557) (lf 18143888236557)) (node (lf 855785096216887446) (lf 126454441230366) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12691792317210438467608) (lf 9298276031209849946212) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1121531563521802424) (lf 108861181181966) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1171591) (lf 3260709) (lf 107762474844186) (lf 1171591)) (node (lf 11476983971) (lf 1008923973335646294) (lf 11476983971) (lf 11476983971)) (node (lf 12685090977) (lf 8265105211006091182126) (lf 12685090977) (lf 12685090977)) (node (lf 135805324288167) (lf 1022435873004388378) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 43433863536651) (lf 3490145) (lf 118760007204926) (lf 43433863536651)) (node (lf 11745452195) (lf 837764092583575580) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 8412634134196832010298) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 15235252284) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256777027746147745798) (lf 125351036682245) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 62125695688749) (lf 1117018059967332380) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728659) (lf 125358687682646) (lf 1728659) (lf 1728659)) (node (lf 2056403) (lf 7969840193544191967244) (lf 2056403) (lf 2056403))) (node (node (lf 51129237020685) (lf 112155286732805) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711622825) (lf 7895990184446622285868) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930329) (lf 1022405085738827788) (lf 136904298930329) (lf 136904298930329)) (node (lf 139104664395965) (lf 7010483405318030360596) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1106053) (lf 3211569) (lf 8117423164328507850784) (lf 1106053)) (node (lf 1026913085091496068) (lf 16643981317) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8338874188302428700867) (lf 9371954891426951331886) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642281) (lf 1044959918857977888) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600842263877932630150) (lf 3539307) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 90673421238057828838834188) (lf 1135002771930857500) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124504285601153036) (lf 9298167921729048674362) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 15235481688) (lf 1957999) (lf 1957999))) (node (node (lf 2214797333) (lf 837756401035460638) (lf 2214797333) (lf 2214797333)) (node (lf 132503030833297) (lf 9150359766565317345310) (lf 132503030833297) (lf 132503030833297)) (node (lf 16443285653) (lf 9372062999808240975958) (lf 16443285653) (lf 16443285653)) (node (lf 16980549861) (lf 7010429358823966933006) (lf 16980549861) (lf 16980549861))) (node (node (lf 4228128799) (lf 136347495333895) (lf 4228128799) (lf 4228128799)) (node (lf 9224227824150619963546) (lf 9297996777246626889772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523620431) (lf 1022399588314824718) (lf 8523620431) (lf 8523620431)) (node (lf 3195139) (lf 8117414150532183326740) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260687) (lf 90170020102166) (lf 77978150488493595035746308)) (node (lf 105014031999119) (lf 1116994971095728186) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576082975) (lf 136350985551916) (lf 34638576082975) (lf 34638576082975)) (node (lf 827491) (lf 1022420479438716948) (lf 827491) (lf 827491))) (node (node (lf 2885902347) (lf 3350935) (lf 96768163708966) (lf 2885902347)) (node (lf 3288670247) (lf 1144039658738401380) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821735768226848774) (lf 1008923970718318644) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9150634525732254580904) (lf 1022425978204897318) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (node (lf 8707655931444491223180) (lf 1144016568389681180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813078204559) (lf 8855464088253328293964) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 7231790286609372577804) (lf 16040714415) (lf 16040714415))) (node (node (lf 10404098780955983101962) (lf 11543814188) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12416606359) (lf 7896134291938117009438) (lf 12416606359) (lf 12416606359)) (node (lf 118211661586583) (lf 139654620758136) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 91268994875406) (lf 2039929) (lf 2039929)))) (node (node (node (lf 172037) (lf 3244315) (lf 90170288537626) (lf 172037)) (node (lf 10625756950164750401552) (lf 1135019264605519877) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819325087) (lf 1135002771930906670) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229124) (lf 1022438071759241238) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 81000833945388945089052676) (lf 3227993) (lf 104465953177656) (lf 81000833945388945089052676)) (node (lf 12416589993) (lf 918821190502694940) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 1035953265466703924) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 1022420481854636088) (lf 1958059) (lf 1958059))) (node (node (lf 1220629) (lf 3489890309) (lf 1220629) (lf 1220629)) (node (lf 131403519221903) (lf 16107044892) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174915729) (lf 136353267253326) (lf 16174915729) (lf 16174915729)) (node (lf 679987) (lf 7969714092754625363980) (lf 679987) (lf 679987))) (node (node (lf 33537051025429) (lf 1008901982968873006) (lf 33537051025429) (lf 33537051025429)) (node (lf 1107989974287171734) (lf 139648580960286) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14564384969) (lf 9298276032309361573990) (lf 14564384969) (lf 14564384969)) (node (lf 1024123) (lf 5903633724897170210836) (lf 1024123) (lf 1024123)))) (node (node (node (lf 139271) (lf 3211559) (lf 120956614574106) (lf 139271)) (node (lf 1351717) (lf 1035945571099918422) (lf 1351717) (lf 1351717)) (node (lf 104466222612656) (lf 9298122879135705120814) (lf 104466222612656) (lf 104466222612656)) (node (lf 9076870068535266394310) (lf 16845586458) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81605370723237347941498886) (lf 3424613) (lf 120959433146436) (lf 81605370723237347941498886)) (node (lf 12550758539) (lf 11543085084) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 8265069188806141919290) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 1044959920871243838) (lf 8389500973) (lf 8389500973))) (node (node (lf 118208171548823) (lf 126450682527751) (lf 118208171548823) (lf 118208171548823)) (node (lf 11215841098488869093392) (lf 1117019159478976540) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564352197) (lf 138552827412566) (lf 14564352197) (lf 14564352197)) (node (lf 1728691) (lf 104463000387596) (lf 1728691) (lf 1728691))) (node (node (lf 85837127663780156267462668) (lf 1089588) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 34638710399003) (lf 837764092583641132) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555702301) (lf 1022418279878557708) (lf 53332555702301) (lf 53332555702301)) (node (lf 1139548161054572732) (lf 7010501419716539875348) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1646727) (lf 3473717) (lf 118757993938976) (lf 1646727)) (node (lf 56628003282983) (lf 16912523388) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926681079912863791333380) (lf 9372080992216517935150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608659625) (lf 1022408385884373028) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1140973581) (lf 3441009) (lf 1140973581) (lf 1140973581)) (node (lf 97318390292621) (lf 113254932578332) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832738501) (lf 9298239979323086733370) (lf 14832738501) (lf 14832738501)) (node (lf 7584210991) (lf 16846127196) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972959257) (lf 10603446277) (lf 5972959257) (lf 5972959257)) (node (lf 1466419) (lf 7895990176750040891422) (lf 1466419) (lf 1466419)) (node (lf 1098997070428668052) (lf 136354475212896) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8523817079) (lf 5903633721598635327502) (lf 8523817079) (lf 8523817079))) (node (node (lf 34636696870927) (lf 139646903238708) (lf 34636696870927) (lf 34636696870927)) (node (lf 33539064504365) (lf 112161729380396) (lf 33539064504365) (lf 33539064504365)) (node (lf 5839118367) (lf 1022408384407977998) (lf 5839118367) (lf 5839118367)) (node (lf 3514795) (lf 8117423157731438084116) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 118757188632596) (lf 155653)) (node (lf 4228112407) (lf 963872583899070522) (lf 4228112407) (lf 4228112407)) (node (lf 68723570860061) (lf 9298077842039919706156) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321753) (lf 1022438071222370318) (lf 6510321753) (lf 6510321753))) (node (node (lf 1253521) (lf 3277113) (lf 8560081973902582349860) (lf 1253521)) (node (lf 96218610196643) (lf 1035951068523839584) (lf 96218610196643) (lf 96218610196643)) (node (lf 15369543875) (lf 1135009369000722484) (lf 15369543875) (lf 15369543875)) (node (lf 136904835915945) (lf 1022425978070679588) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3288604689) (lf 3359091) (lf 3288604689) (lf 3288604689)) (node (lf 97318390243469) (lf 131948911951900) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480269) (lf 8486466156383682871372) (lf 15906480269) (lf 15906480269)) (node (lf 8523735087) (lf 6124958620587021942796) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563877015) (lf 1144001175697211422) (lf 14563877015) (lf 14563877015)) (node (lf 12550824099) (lf 837756396002246686) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587207) (lf 136354743648356) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798679) (lf 6936669404126758780942) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1138823) (lf 3277077) (lf 104463671476246) (lf 1138823)) (node (lf 855771900802154638) (lf 13690830853) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1564859) (lf 9371954890327439704108) (lf 1564859) (lf 1564859)) (node (lf 1859747) (lf 15234924564) (lf 1859747) (lf 1859747))) (node (node (lf 13624254603) (lf 3260741) (lf 101166881374256) (lf 13624254603)) (node (lf 7046766629) (lf 1135039055815114757) (lf 7046766629) (lf 7046766629)) (node (lf 127007486173379) (lf 15301640244) (lf 127007486173379) (lf 127007486173379)) (node (lf 892971) (lf 16845684774) (lf 892971) (lf 892971))) (node (node (lf 5570224147) (lf 3506557) (lf 5570224147) (lf 5570224147)) (node (lf 34637904994343) (lf 1008919572671741980) (lf 34637904994343) (lf 34637904994343)) (node (lf 16174932173) (lf 9372026965513663807564) (lf 16174932173) (lf 16174932173)) (node (lf 13577312605488510992432) (lf 82472767504396) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 837756402512576650) (lf 1080958477495304236) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819259559) (lf 8265105202209998159902) (lf 12819259559) (lf 12819259559)) (node (lf 9076770979996205891734) (lf 8855473106447699329120) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775456473) (lf 101164599672846) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1351813) (lf 3522845) (lf 101165404979226) (lf 1351813)) (node (lf 15100813457) (lf 13825064967) (lf 15100813457) (lf 15100813457)) (node (lf 12819341497) (lf 9371783754641110941742) (lf 12819341497) (lf 12819341497)) (node (lf 1892455) (lf 1022407285701640218) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 3195229) (lf 7969885255928744820796) (lf 774698310208405636)) (node (lf 3154485291) (lf 1026907583170199580) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 1117019159478976564) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 15235219512) (lf 1663147) (lf 1663147))) (node (node (lf 10182836929063844724740) (lf 102263507337244) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7010555477762724118670) (lf 1035951066443415580) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1080977173958426768) (lf 9298167932724164952142) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 2007251) (lf 90169349013516) (lf 2007251) (lf 2007251))) (node (node (lf 18143888187405) (lf 1116988374025961518) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405189058262794264) (lf 9298185920734395400222) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136903762043033) (lf 9372081032898448162936) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056379) (lf 5903651739295679725588) (lf 2056379) (lf 2056379)))) (node (node (node (lf 204817) (lf 3391789) (lf 91270202834976) (lf 204817)) (node (lf 88255274378863047984037892) (lf 15033475168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 136351119769646) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 1022420480244023328) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 113811198713999) (lf 3408231) (lf 127557845188696) (lf 113811198713999)) (node (lf 26941055082509) (lf 1135001672419213340) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 125356808634426) (lf 1679437) (lf 1679437)) (node (lf 16175177901) (lf 1022435875957178438) (lf 16175177901) (lf 16175177901))) (node (node (lf 14429708439) (lf 138547391594524) (lf 14429708439) (lf 14429708439)) (node (lf 11879702697) (lf 1144050653250650140) (lf 11879702697) (lf 11879702697)) (node (lf 16443482329) (lf 9298167937122211463254) (lf 16443482329) (lf 16443482329)) (node (lf 8121131061) (lf 108861046964236) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636831121435) (lf 125353251864628) (lf 34636831121435) (lf 34636831121435)) (node (lf 94905178115550791936065562) (lf 1080958476085526572) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980386013) (lf 1022435872064864268) (lf 16980386013) (lf 16980386013)) (node (lf 8523735103) (lf 7010510426915794632724) (lf 8523735103) (lf 8523735103))))) (node (node (node (node (lf 548871) (lf 3195149) (lf 6936669408524805292054) (lf 548871)) (node (lf 105014166282395) (lf 1008908577555300357) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570745373) (lf 117659287601196) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585320401323098144) (lf 1022399588717477908) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 1646745) (lf 3391803) (lf 7010609514903689986084) (lf 1646745)) (node (lf 11745419427) (lf 1035953267681312868) (lf 11745419427) (lf 11745419427)) (node (lf 8412634141899923931268) (lf 13690830900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 16845668388) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187983) (lf 3375481) (lf 1187983) (lf 1187983)) (node (lf 130304007577741) (lf 918836583665713180) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 131955086458956) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 8117206980551277395980) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416458905) (lf 94561490010119) (lf 12416458905) (lf 12416458905)) (node (lf 33538930286613) (lf 1134993975837884446) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839151175) (lf 136354877866086) (lf 5839151175) (lf 5839151175)) (node (lf 2040055) (lf 6493974567954688507918) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1597579) (lf 3211543) (lf 6936696432321592819738) (lf 1597579)) (node (lf 53328528777241) (lf 1026932874152804428) (lf 53328528777241) (lf 53328528777241)) (node (lf 1564847) (lf 9298239971626505338924) (lf 1564847) (lf 1564847)) (node (lf 107598678076773038304280644) (lf 1022407285433204758) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476885643) (lf 3260743) (lf 107763951239216) (lf 11476885643)) (node (lf 11342766245) (lf 1135043454599921784) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 16912449588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 1022435874480783408) (lf 1941731) (lf 1941731))) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (node (lf 91277957943850287122169894) (lf 1117005965339246620) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16175079631) (lf 8412679181188222074958) (lf 16175079631) (lf 16175079631)) (node (lf 16175177961) (lf 7969687071156861091852) (lf 16175177961) (lf 16175177961))) (node (node (lf 102264984453258) (lf 95666437521454) (lf 102264984453258) (lf 102264984453258)) (node (lf 16577454247) (lf 9371909846634584522782) (lf 16577454247) (lf 16577454247)) (node (lf 53332287348809) (lf 9298194966416557129828) (lf 53332287348809) (lf 53332287348809)) (node (lf 136904835801273) (lf 104463134605326) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 188423) (lf 3277089) (lf 103364428267546) (lf 188423)) (node (lf 11208532131) (lf 1080977169327194190) (lf 11208532131) (lf 11208532131)) (node (lf 12819308705) (lf 8265069182209072152622) (lf 12819308705) (lf 12819308705)) (node (lf 108203214782563297027211302) (lf 1130506870898262042) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 918828891648401540) (lf 3162463) (lf 118759872987196) (lf 918828891648401540)) (node (lf 11611234467) (lf 1134993975837704220) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 1144050653250650164) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 1130522266342981692) (lf 8389533805) (lf 8389533805))) (node (node (lf 1237015) (lf 1089564) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715618958) (lf 1144037459110920220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 9372062995410194464846) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 96766418878476) (lf 2023635) (lf 2023635))) (node (node (lf 51129505521677) (lf 1144009971924451374) (lf 51129505521677) (lf 51129505521677)) (node (lf 2039993) (lf 9372026940224896368670) (lf 2039993) (lf 2039993)) (node (lf 16711885001) (lf 1022399588180606988) (lf 16711885001) (lf 16711885001)) (node (lf 14020088513050675216444) (lf 6051252713483388846100) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 598041) (lf 3522861) (lf 7969840204539308245024) (lf 598041)) (node (lf 125905692598437) (lf 15435874309) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161584323) (lf 8486511175887282241582) (lf 14161584323) (lf 14161584323)) (node (lf 66527500754985) (lf 1022425977802244128) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 113811198828687) (lf 3359083) (lf 113811198828687) (lf 113811198828687)) (node (lf 90671650296583557193433100) (lf 1026916379263352860) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132458639373) (lf 138550948364346) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484301) (lf 16845946950) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214797335) (lf 86864908500997) (lf 2214797335) (lf 2214797335)) (node (lf 132503030833321) (lf 7527046288075924013086) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443449493) (lf 9150621006130030886998) (lf 16443449493) (lf 16443449493)) (node (lf 16980582645) (lf 127552744914956) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214846487) (lf 131948911951877) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 102266124582956) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510272591) (lf 15234859020) (lf 6510272591) (lf 6510272591)) (node (lf 140204511772862) (lf 101165002326036) (lf 140204511772862) (lf 140204511772862))))) (node (node (node (node (lf 286739) (lf 3162383) (lf 6936696430122569564182) (lf 286739)) (node (lf 87421577519247) (lf 1035930177802911802) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980091053) (lf 125355869110316) (lf 16980091053) (lf 16980091053)) (node (lf 15101272225) (lf 1022408384810631188) (lf 15101272225) (lf 15101272225))) (node (node (lf 1006739467) (lf 3522875) (lf 118758262374436) (lf 1006739467)) (node (lf 8486285992611741450374) (lf 1135032458745249797) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98530627489893313900199942) (lf 13825065012) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052579048063176) (lf 1130506871703568422) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11879587985) (lf 3473785) (lf 11879587985) (lf 11879587985)) (node (lf 130304812884109) (lf 1080966172666970140) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040714439) (lf 8412724216084984234060) (lf 16040714439) (lf 16040714439)) (node (lf 16040911023) (lf 6493920523659648335884) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269787) (lf 963864887183458348) (lf 1269787) (lf 1269787)) (node (lf 93091568025198314593337380) (lf 112160789856286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 138554572243056) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 8560027918612425900046) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7158066364012550996100) (lf 3326231) (lf 87971265249306) (lf 7158066364012550996100)) (node (lf 10625756950164884652056) (lf 1080976069681348684) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325167) (lf 11677368366) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132933) (lf 1022418280549646358) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 42333143965709) (lf 3490125) (lf 127555160834096) (lf 42333143965709)) (node (lf 11879653541) (lf 783713199668314140) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 1080987063388209204) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 15235153968) (lf 1958115) (lf 1958115))) (node (node (lf 12013756563) (lf 138547391594503) (lf 12013756563) (lf 12013756563)) (node (lf 97318524477583) (lf 15033171996) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174915785) (lf 125358150811726) (lf 16174915785) (lf 16174915785)) (node (lf 974965) (lf 6493974566855176880140) (lf 974965) (lf 974965))) (node (node (lf 33537319477275) (lf 927837189810274350) (lf 33537319477275) (lf 33537319477275)) (node (lf 1107989974287270054) (lf 131951999451166) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12691900403601495359512) (lf 9372063007504822370404) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9187586568371679461560) (lf 118756785979406) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1237127) (lf 3309861) (lf 8117459189826991996954) (lf 1237127)) (node (lf 12013854883) (lf 1026938371710943318) (lf 12013854883) (lf 12013854883)) (node (lf 12685025441) (lf 8486466139891008454702) (lf 12685025441) (lf 12685025441)) (node (lf 128108608413863) (lf 1022438072027676698) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 43433863667727) (lf 3514795) (lf 120959030493246) (lf 43433863667727)) (node (lf 12550791339) (lf 918828887084204060) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 8855355991966666555450) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 16845865020) (lf 7315693645) (lf 7315693645))) (node (node (lf 10256777031044749778950) (lf 125353251864604) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 62125695688745) (lf 1135032458745249820) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134467) (lf 126458199326806) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 8117414146134136815628) (lf 2056371) (lf 2056371))) (node (node (lf 51131384569877) (lf 112159112134708) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622809) (lf 95669054717996) (lf 16711622809) (lf 16711622809)) (node (lf 9150593986187843141784) (lf 1022407284762116108) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 139104127525053) (lf 8117288049742616723476) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1187975) (lf 3309873) (lf 104464342564896) (lf 1187975)) (node (lf 1026915284114751620) (lf 16644087928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 8486529190285791756334) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 10738229280) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7600842271574581174406) (lf 3285391) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 90673421238059478307602444) (lf 1144009971319816220) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124504285601103884) (lf 9371954898024021098554) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584211047) (lf 16846094424) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825410069) (lf 918821194328277022) (lf 3825410069) (lf 3825410069)) (node (lf 16174686377) (lf 9297933719155262193694) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269854691524) (lf 125359358771296) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2072821) (lf 8117234003248553295886) (lf 2072821) (lf 2072821))) (node (node (lf 17044242358287) (lf 138546787024901) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224218816401005428890) (lf 9371783753541599313964) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510207007) (lf 1022401787338113038) (lf 6510207007) (lf 6510207007)) (node (lf 3260675) (lf 8560136008302017871892) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138821) (lf 3326223) (lf 96767089967126) (lf 1138821)) (node (lf 7010483411371519295630) (lf 1135009369605242938) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216705583) (lf 138550008840236) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 1022421578950361108) (lf 843875) (lf 843875))) (node (node (lf 5033385995) (lf 3547567) (lf 101166210285606) (lf 5033385995)) (node (lf 3825541159) (lf 1080990363332509798) (lf 3825541159) (lf 3825541159)) (node (lf 118211393167559) (lf 1080981565829988404) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579047833768) (lf 1022435873809694758) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486540) (lf 13690830876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532684431) (lf 9150611993433217990732) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762097385646) (lf 8117234002149041668108) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10404224882845128286226) (lf 11543830572) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12819308711) (lf 113260301500446) (lf 12819308711) (lf 12819308711)) (node (lf 135804116066455) (lf 139654889193596) (lf 135804116066455) (lf 135804116066455)) (node (lf 66527500640313) (lf 7010555459613533536270) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 303109) (lf 3277083) (lf 7010510430214329516058) (lf 303109)) (node (lf 10805829785) (lf 1144026464464650316) (lf 10805829785) (lf 10805829785)) (node (lf 17114325179) (lf 1144009971319865390) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229092) (lf 1044959918186889238) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81000834017446539126980612) (lf 3277145) (lf 120958627840056) (lf 81000834017446539126980612)) (node (lf 15637815465) (lf 927828389891653660) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 1080989262411497524) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 1130506872911527992) (lf 1859787) (lf 1859787))) (node (node (lf 29139004465171) (lf 8925904924) (lf 29139004465171) (lf 29139004465171)) (node (lf 96218744414351) (lf 16643981340) (lf 96218744414351) (lf 96218744414351)) (node (lf 16175079625) (lf 138552290541646) (lf 16175079625) (lf 16175079625)) (node (lf 111830139851395718072385586) (lf 8117288045344570212364) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129237069845) (lf 1008901983103090734) (lf 51129237069845) (lf 51129237069845)) (node (lf 1107989973884518550) (lf 8486511167091189219358) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 16711885015) (lf 9372063008604333998182) (lf 16711885015) (lf 16711885015)) (node (lf 1040507) (lf 6789077440436839301140) (lf 1040507) (lf 1040507)))) (node (node (node (lf 204807) (lf 3227943) (lf 127553684439066) (lf 204807)) (node (lf 29140078370853) (lf 1080981567239487574) (lf 29140078370853) (lf 29140078370853)) (node (lf 104466222612640) (lf 9371909855430677545006) (lf 104466222612640) (lf 104466222612640)) (node (lf 9076870068535266394278) (lf 1022407286104293408) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81605370723245044522893318) (lf 3457381) (lf 127556503011396) (lf 81605370723245044522893318)) (node (lf 6862972516324592599178) (lf 1008900880973791260) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980235) (lf 117660227125306) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 16845881406) (lf 7315497005) (lf 7315497005))) (node (node (lf 14429659287) (lf 131950321729564) (lf 14429659287) (lf 14429659287)) (node (lf 11216124826914795094032) (lf 1144040757645852700) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564352149) (lf 139652339056726) (lf 14564352149) (lf 14564352149)) (node (lf 9224480056518695862450) (lf 8117450174931155845132) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85837127663781805736230924) (lf 1105972) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 34638576115739) (lf 927836086473228332) (lf 34638576115739) (lf 34638576115739)) (node (lf 68725987057693) (lf 1022420478901846028) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548160517701820) (lf 7231862348601457147924) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1187973) (lf 3522869) (lf 120957017227296) (lf 1187973)) (node (lf 10846892702916925472774) (lf 16912539772) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 11953940559313576148996) (lf 12482723892) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803303) (lf 1022413883442593828) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2214731791) (lf 3457393) (lf 2214731791) (lf 2214731791)) (node (lf 103915460059301) (lf 426012) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906480325) (lf 9372062984415078187066) (lf 15906480325) (lf 15906480325)) (node (lf 8523735143) (lf 15571116136) (lf 8523735143) (lf 8523735143))) (node (node (lf 5973155865) (lf 10604290078) (lf 5973155865) (lf 5973155865)) (node (lf 3959857203) (lf 95668115193886) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269451923604) (lf 138553498501216) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121147495) (lf 82472901722126) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080595983) (lf 918836583665713157) (lf 2080595983) (lf 2080595983)) (node (lf 33539064504349) (lf 8265060173910305767468) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523538463) (lf 1022413881966198798) (lf 8523538463) (lf 8523538463)) (node (lf 3383707) (lf 104463537258516) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 3293449) (lf 120956211920916) (lf 548869)) (node (lf 4228112399) (lf 12482723845) (lf 4228112399) (lf 4228112399)) (node (lf 33538661785629) (lf 9371864818334892130348) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510321697) (lf 1044959917650018318) (lf 6510321697) (lf 6510321697))) (node (node (lf 1384593) (lf 3309881) (lf 96768029491236) (lf 1384593)) (node (lf 11342766243) (lf 1035951066443415559) (lf 11342766243) (lf 11342766243)) (node (lf 13758963909) (lf 1144016568389681204) (lf 13758963909) (lf 13758963909)) (node (lf 136905372803301) (lf 1022438072698765348) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9731956877) (lf 3424627) (lf 9731956877) (lf 9731956877)) (node (lf 130304007577765) (lf 136347495333916) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 123158993305676) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 6493893502061884063756) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805780629) (lf 1144001175831429150) (lf 10805780629) (lf 10805780629)) (node (lf 12550824083) (lf 918821190502875166) (lf 12550824083) (lf 12550824083)) (node (lf 5973401671) (lf 138553766936676) (lf 5973401671) (lf 5973401671)) (node (lf 17114800375) (lf 7010456380421731205134) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1204359) (lf 3293461) (lf 107762206408726) (lf 1204359)) (node (lf 855771350710796430) (lf 13691297868) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325103) (lf 9371972904725949218860) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 16845537300) (lf 1876069) (lf 1876069))) (node (node (lf 10403045515) (lf 3342661) (lf 8560136023695180660784) (lf 10403045515)) (node (lf 3825606697) (lf 1135039056419192944) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 15435874356) (lf 127008023044291) (lf 127008023044291)) (node (lf 909355) (lf 1022418282294476848) (lf 909355) (lf 909355))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 26941189316623) (lf 1026933971449659420) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893214353) (lf 9372081008709192351820) (lf 13893214353) (lf 13893214353)) (node (lf 1657386792662171696) (lf 5903651734897633214476) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 86871821664394) (lf 1116987274514333740) (lf 86871821664394) (lf 86871821664394)) (node (lf 12819259543) (lf 8855401012569777553438) (lf 12819259543) (lf 12819259543)) (node (lf 1108004270018969750) (lf 9298194964217533874272) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905775325369) (lf 8560136005003482988558) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1613957) (lf 3178785) (lf 7231970438291049119770) (lf 1613957)) (node (lf 1008894837821472912) (lf 13825531982) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12819341489) (lf 112161863598126) (lf 12819341489) (lf 12819341489)) (node (lf 57731273252903) (lf 1022408385213284378) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918813498284261508) (lf 3244381) (lf 8117459208518689669180) (lf 918813498284261508)) (node (lf 3959791659) (lf 1035914782559158300) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 1144040757645852724) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 1130511271226540092) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10182836931263069331460) (lf 112155286536197) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8781505959783715651750) (lf 1080987063388209180) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069697327248) (lf 9371954909019137376334) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 2007219) (lf 7010510422517748121612) (lf 2007219) (lf 2007219))) (node (node (lf 33537319477269) (lf 1135002772535476270) (lf 33537319477269) (lf 33537319477269)) (node (lf 11511308765289616048152) (lf 9371972897029367824414) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101272265) (lf 127558583541864) (lf 15101272265) (lf 15101272265)) (node (lf 2072701) (lf 6936669407425293664276) (lf 2072701) (lf 2072701)))) (node (node (node (lf 335889) (lf 3440941) (lf 96767761055776) (lf 335889)) (node (lf 88255274414891845003001860) (lf 15033491552) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294659) (lf 138550143057966) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 1130506871300915232) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 96217938911371) (lf 3424615) (lf 127558113624156) (lf 96217938911371)) (node (lf 33538393350157) (lf 1144008871808172060) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132458688581) (lf 126456320278586) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980484325) (lf 1022438074980466758) (lf 16980484325) (lf 16980484325))) (node (node (lf 7895918115861830975622) (lf 139646903238684) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702673) (lf 1144052852273938460) (lf 11879702673) (lf 11879702673)) (node (lf 14832836757) (lf 9371954913417183887446) (lf 14832836757) (lf 14832836757)) (node (lf 8389566565) (lf 8117540246923703418892) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214846491) (lf 125351036878855) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559963) (lf 1135001672419278892) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218701) (lf 1022438071088152588) (lf 139103322218701) (lf 139103322218701)) (node (lf 14093884496544902529086) (lf 91269397528596) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 155659) (lf 3244301) (lf 8117261029244364079126) (lf 155659)) (node (lf 88521357582479) (lf 1008908580038639674) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685107373) (lf 9298122878036193493036) (lf 12685107373) (lf 12685107373)) (node (lf 15101305049) (lf 1022401787740766228) (lf 15101305049) (lf 15101305049))) (node (node (lf 1646761) (lf 3440955) (lf 103365099356196) (lf 1646761)) (node (lf 127005338427555) (lf 1080989263820882020) (lf 127005338427555) (lf 127005338427555)) (node (lf 1630279) (lf 1008918473160097844) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 1022413883576811558) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10805715085) (lf 3408249) (lf 10805715085) (lf 10805715085)) (node (lf 103915460010125) (lf 12482723868) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302181903) (lf 136353133035596) (lf 5302181903) (lf 5302181903)) (node (lf 16175194287) (lf 78074720927756) (lf 16175194287) (lf 16175194287))) (node (node (lf 14563942553) (lf 94567060111404) (lf 14563942553) (lf 14563942553)) (node (lf 31339638464533) (lf 1144001175226843166) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839052823) (lf 138553901154406) (lf 5839052823) (lf 5839052823)) (node (lf 17114783975) (lf 7010483402019495477262) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335443) (lf 3227927) (lf 7010483408616565243930) (lf 1335443)) (node (lf 53328528777233) (lf 1026932874287022156) (lf 53328528777233) (lf 53328528777233)) (node (lf 1564831) (lf 9372062976718496792620) (lf 1564831) (lf 1564831)) (node (lf 107598678076773038304280612) (lf 1022408384944848918) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624369291) (lf 3293511) (lf 108863462883376) (lf 13624369291)) (node (lf 11879653543) (lf 1144050653720461432) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 17046683700) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 1022438073504071728) (lf 2056429) (lf 2056429))) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (node (lf 97318524510375) (lf 14362001436) (lf 97318524510375) (lf 97318524510375)) (node (lf 15101190289) (lf 8486466157483194499150) (lf 15101190289) (lf 15101190289)) (node (lf 16175177905) (lf 8117261023746805940236) (lf 16175177905) (lf 16175177905))) (node (node (lf 837756402512576650) (lf 95666571739182) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16577454231) (lf 123155906297886) (lf 16577454231) (lf 16577454231)) (node (lf 66526963769431) (lf 9371981942711529554020) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933528) (lf 107761669537806) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 319495) (lf 3178789) (lf 8117423161029972967450) (lf 319495)) (node (lf 11476967587) (lf 14362386518) (lf 11476967587) (lf 11476967587)) (node (lf 12819243169) (lf 9371873826633658515502) (lf 12819243169) (lf 12819243169)) (node (lf 131407277777095) (lf 1022421579353014298) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1171471) (lf 3318163) (lf 120958896275516) (lf 1171471)) (node (lf 12550774955) (lf 1144001175226662940) (lf 12550774955) (lf 12550774955)) (node (lf 1777865) (lf 1144052852273938484) (lf 1777865) (lf 1777865)) (node (lf 7584194637) (lf 1022438074309378108) (lf 7584194637) (lf 7584194637))) (node (node (lf 10256524826167014998022) (lf 1105948) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8781505959233624260750) (lf 1035953265466703900) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761491) (lf 9372081009808703979598) (lf 1761491) (lf 1761491)) (node (lf 2023603) (lf 101164465455116) (lf 2023603) (lf 2023603))) (node (node (lf 51131384602653) (lf 102258474123269) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711622825) (lf 9372080983420424912926) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 693631315072991244) (lf 16711884953) (lf 16711884953)) (node (lf 14020088513050138345532) (lf 6789122476433113088020) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 598057) (lf 3457327) (lf 8117414157129253093408) (lf 598057)) (node (lf 774711505958748292) (lf 15436128358) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13624729795) (lf 8855446057362144362542) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642341) (lf 1022435873407041568) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 6420178585566483398790) (lf 3457387) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 90673421238059478307651620) (lf 1035923578652311580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124504285601153092) (lf 139650460008506) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16980484269) (lf 1022438076188426328) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825410071) (lf 86870344499230) (lf 3825410071) (lf 3825410071)) (node (lf 11879686289) (lf 7895981169550786134046) (lf 11879686289) (lf 11879686289)) (node (lf 14832672917) (lf 9150666042126304673878) (lf 14832672917) (lf 14832672917)) (node (lf 16712114405) (lf 5903624714399380570126) (lf 16712114405) (lf 16712114405))) (node (node (lf 34636831121423) (lf 131950321729588) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227824150620029098) (lf 8855274919476792344620) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8523620439) (lf 16845471756) (lf 8523620439) (lf 8523620439)) (node (lf 1148555360443678910) (lf 7010609506107596963860) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 548883) (lf 3211535) (lf 8117288050842128351254) (lf 548883)) (node (lf 105014032031895) (lf 1080966172666970117) (lf 105014032031895) (lf 105014032031895)) (node (lf 138551150198956) (lf 126455380754476) (lf 138551150198956) (lf 138551150198956)) (node (lf 123709823844512) (lf 1022413882368851988) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 1812045835) (lf 3162431) (lf 120957285662756) (lf 1812045835)) (node (lf 1384489) (lf 1135032459349426276) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 1008919572671742004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579048063144) (lf 1022421580158320678) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (node (lf 6936768500368374268044) (lf 1116994970222805020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893165199) (lf 8855446073854818779212) (lf 13893165199) (lf 13893165199)) (node (lf 17114718415) (lf 6936642381429482881036) (lf 17114718415) (lf 17114718415))) (node (node (lf 32437673631771) (lf 963864887317676076) (lf 32437673631771) (lf 32437673631771)) (node (lf 93091568025196665124454420) (lf 8855355976573503766558) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 139654083887216) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023655) (lf 90169483231246) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1089541) (lf 3162395) (lf 6936714446720102334490) (lf 1089541)) (node (lf 10625756950164884652048) (lf 1117004866700378188) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 17114325151) (lf 1008901980485484590) (lf 17114325151) (lf 17114325151)) (node (lf 134705812644005) (lf 1022425977131155478) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 42334217805837) (lf 3178841) (lf 7010609525898806263864) (lf 42334217805837)) (node (lf 12416524453) (lf 86864908501020) (lf 12416524453) (lf 12416524453)) (node (lf 5973286983) (lf 1135030259721961524) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 11812167728) (lf 2056431) (lf 2056431))) (node (node (lf 14161240211) (lf 94566925828124) (lf 14161240211) (lf 14161240211)) (node (lf 131403519221927) (lf 15301640220) (lf 131403519221927) (lf 131403519221927)) (node (lf 16175079629) (lf 126457662455886) (lf 16175079629) (lf 16175079629)) (node (lf 958515) (lf 6936696424625011425292) (lf 958515) (lf 958515))) (node (node (lf 51129505521691) (lf 963865986829303854) (lf 51129505521691) (lf 51129505521691)) (node (lf 1107989974287270038) (lf 136350046027806) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12691900407449987383320) (lf 9372081021903331885156) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1121531562716496056) (lf 120955809267726) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1368199) (lf 3326245) (lf 8117540254620284813338) (lf 1368199)) (node (lf 12013887651) (lf 1026938371845161046) (lf 12013887651) (lf 12013887651)) (node (lf 12416589985) (lf 8855401021365870575662) (lf 12416589985) (lf 12416589985)) (node (lf 131407143297191) (lf 1044959918455324698) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81604190059559036492267526) (lf 3375461) (lf 127556100358206) (lf 81604190059559036492267526)) (node (lf 11745452171) (lf 927836086473162780) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 9150503897146556252218) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 1022435875420307518) (lf 7315693613) (lf 7315693613))) (node (node (lf 118207768879251) (lf 125351036682247) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695688721) (lf 1144039658134208540) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134419) (lf 131955757547606) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 103363488743436) (lf 1859795) (lf 1859795))) (node (node (lf 51131384569869) (lf 112159246352436) (lf 51131384569869) (lf 51131384569869)) (node (lf 1531963) (lf 9150368781461153497132) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1022408384273760268) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 87970862596116) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1253511) (lf 3375413) (lf 107762877497376) (lf 1253511)) (node (lf 1026915284316102788) (lf 16644104312) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 55530505183301) (lf 8855473078959908634670) (lf 55530505183301) (lf 55530505183301)) (node (lf 132506789404901) (lf 15235022880) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7600842271574514024582) (lf 3375473) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318390292645) (lf 102258474123292) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832738507) (lf 9150611983537613340730) (lf 14832738507) (lf 14832738507)) (node (lf 8523751535) (lf 1044959922884509788) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972893717) (lf 927828393717252126) (lf 5972893717) (lf 5972893717)) (node (lf 16174686353) (lf 9371720695450234617886) (lf 16174686353) (lf 16174686353)) (node (lf 990910679371776148) (lf 126458870415456) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2007269) (lf 8559955861018387841038) (lf 2007269) (lf 2007269))) (node (node (lf 34636696870935) (lf 138547391594548) (lf 34636696870935) (lf 34636696870935)) (node (lf 9224227823600260169882) (lf 7600977387255553949740) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523620383) (lf 1022405085873045518) (lf 8523620383) (lf 8523620383)) (node (lf 3326211) (lf 103364025614356) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 101165136543766) (lf 1204357)) (node (lf 720663361889681550) (lf 1135009369739460666) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 69823216705567) (lf 139649520484396) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876195) (lf 1022425976996937748) (lf 1876195) (lf 1876195))) (node (node (lf 9597722763) (lf 3178821) (lf 103365233573926) (lf 9597722763)) (node (lf 7046766631) (lf 1117019160351539302) (lf 7046766631) (lf 7046766631)) (node (lf 127007486189767) (lf 1117010363385823284) (lf 127007486189767) (lf 127007486189767)) (node (lf 9150666052578913616040) (lf 1022438072832983078) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 8707709974640019669132) (lf 1080976068271767580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071970524325265550) (lf 9371972922318135263308) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1974385) (lf 81373255860236) (lf 1974385) (lf 1974385))) (node (node (lf 10404224882845128286218) (lf 1008900883457245228) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12819308695) (lf 8265069173412979130398) (lf 12819308695) (lf 12819308695)) (node (lf 1108004270019068102) (lf 8486529217773582450784) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13872496543863466164312) (lf 8560081961807954444302) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 565253) (lf 3440925) (lf 6936768489915630878746) (lf 565253)) (node (lf 10805829777) (lf 963883579015348302) (lf 10805829777) (lf 10805829777)) (node (lf 105015911243935) (lf 7527109347266800336942) (lf 105015911243935) (lf 105015911243935)) (node (lf 8707908163813707907236) (lf 15234940950) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 81000834017453136398098436) (lf 3293529) (lf 8117423179721670639676) (lf 81000834017453136398098436)) (node (lf 15637881001) (lf 963857187447488540) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 1117018059967332404) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 1022421581366280248) (lf 1859755) (lf 1859755))) (node (node (lf 29139004497941) (lf 3489890311) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015105904783) (lf 16912449564) (lf 105015105904783) (lf 105015105904783)) (node (lf 16175079569) (lf 139651802185806) (lf 16175079569) (lf 16175079569)) (node (lf 2023669) (lf 87970325725196) (lf 2023669) (lf 2023669))) (node (node (lf 33537051025421) (lf 1026916381478387758) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515577) (lf 9371954882630858309662) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 9372081023002843512934) (lf 14564384921) (lf 14564384921)) (node (lf 1007675) (lf 7010438369321756573716) (lf 1007675) (lf 1007675)))) (node (node (node (lf 335879) (lf 3260711) (lf 6789140497428692369440) (lf 335879)) (node (lf 55528894308389) (lf 1117010364258517078) (lf 55528894308389) (lf 55528894308389)) (node (lf 104466222547104) (lf 123156980039726) (lf 104466222547104) (lf 104466222547104)) (node (lf 9076843046387410583718) (lf 1022408385615937568) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 96216999387275) (lf 3506533) (lf 120959567364166) (lf 96216999387275)) (node (lf 1417261) (lf 1035922479140667420) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 8265105217603160948794) (lf 13893198019) (lf 13893198019)) (node (lf 16175177957) (lf 1022425980218163268) (lf 16175177957) (lf 16175177957))) (node (node (lf 10671546515) (lf 131948911755271) (lf 10671546515) (lf 10671546515)) (node (lf 11216124826914660876304) (lf 1117024657037197340) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14832787653) (lf 8412724221582542372950) (lf 14832787653) (lf 14832787653)) (node (lf 2007157) (lf 107761535320076) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 123154228576308) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665770) (lf 963864884029063212) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718491165) (lf 1130506869958737932) (lf 68725718491165) (lf 68725718491165)) (node (lf 9335178535360133824700) (lf 8117306064141126238228) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1253509) (lf 3178809) (lf 127554087092256) (lf 1253509)) (node (lf 88859811084653856798556166) (lf 17046741118) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940561512800755716) (lf 1008908577555300404) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 132506789404873) (lf 1022418281489170468) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3288473615) (lf 3482023) (lf 3288473615) (lf 3288473615)) (node (lf 95119232770189) (lf 123151745187868) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758931085) (lf 9372080998813587701818) (lf 13758931085) (lf 13758931085)) (node (lf 7449927759) (lf 16846225512) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268893333) (lf 10603446279) (lf 10268893333) (lf 10268893333)) (node (lf 1532083) (lf 9150368773764572102686) (lf 1532083) (lf 1532083)) (node (lf 1098999269854576788) (lf 139653010145376) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8121147479) (lf 5903651735997144842254) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228112411) (lf 918836587491065914) (lf 4228112411) (lf 4228112411)) (node (lf 68723570860085) (lf 8486421102795223040044) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523472927) (lf 1022418280012775438) (lf 8523472927) (lf 8523472927)) (node (lf 3178761) (lf 107762072190996) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90119) (lf 3326217) (lf 127553281785876) (lf 90119)) (node (lf 88521357615255) (lf 12483338298) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570810925) (lf 113261241024556) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510288929) (lf 15234875406) (lf 6510288929) (lf 6510288929))) (node (node (lf 1646737) (lf 3326265) (lf 7010591500505180471332) (lf 1646737)) (node (lf 11745435815) (lf 1144037459715145824) (lf 11745435815) (lf 11745435815)) (node (lf 125907840344261) (lf 927853678659469364) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789388489) (lf 1044959919126413348) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10805715087) (lf 3473779) (lf 10805715087) (lf 10805715087)) (node (lf 103915728511117) (lf 138546787024924) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629901) (lf 125358016593996) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194343) (lf 6936615359831718608908) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416393365) (lf 783720902088310828) (lf 12416393365) (lf 12416393365)) (node (lf 31339638579237) (lf 10603626526) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401623) (lf 139653278580836) (lf 5973401623) (lf 5973401623)) (node (lf 16712130791) (lf 8117261024846317568014) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1204363) (lf 3326229) (lf 120956346138646) (lf 1204363)) (node (lf 1318945) (lf 13691314252) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 9150620983040286703660) (lf 12819325087) (lf 12819325087)) (node (lf 57731139018789) (lf 1022401787874983958) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11476787339) (lf 3162439) (lf 103365904662576) (lf 11476787339)) (node (lf 7046832169) (lf 1144046255673950320) (lf 7046832169) (lf 7046832169)) (node (lf 127008023109831) (lf 16107044916) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133264657432618) (lf 1022421580829409328) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (node (lf 34637904994319) (lf 1035941170838618140) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101190345) (lf 117661569302606) (lf 15101190345) (lf 15101190345)) (node (lf 16175194345) (lf 6493947545257412608012) (lf 16175194345) (lf 16175194345))) (node (node (lf 102265185853586) (lf 1135001673023848492) (lf 102265185853586) (lf 102265185853586)) (node (lf 12013854871) (lf 9150548917749667250206) (lf 12013854871) (lf 12013854871)) (node (lf 1108003719927611542) (lf 9372026976508780085344) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641238745) (lf 103363622961166) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1105927) (lf 3211553) (lf 7969840201240773361690) (lf 1105927)) (node (lf 1335331) (lf 1035941172919189582) (lf 1335331) (lf 1335331)) (node (lf 12819341473) (lf 9371864819434403758126) (lf 12819341473) (lf 12819341473)) (node (lf 108203214782563847118798918) (lf 1022413882771505178) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7527046280383705464964) (lf 3277149) (lf 108864268189756) (lf 7527046280383705464964)) (node (lf 3959808043) (lf 1080950779503951900) (lf 3959808043) (lf 3959808043)) (node (lf 1646789) (lf 1117024657037197364) (lf 1646789) (lf 1646789)) (node (lf 1941613) (lf 972880880249536572) (lf 1941613) (lf 1941613))) (node (node (lf 10268876947) (lf 117656804573212) (lf 10268876947) (lf 10268876947)) (node (lf 8781442908838841073806) (lf 1117015860944044060) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1080987069697294480) (lf 9371972923417646891086) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2056439) (lf 91268860657676) (lf 2056439) (lf 2056439))) (node (node (lf 51129505521685) (lf 1135002772669693998) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515689) (lf 9150620975343705309214) (lf 1515689) (lf 1515689)) (node (lf 16711950553) (lf 1022395190134030348) (lf 16711950553) (lf 16711950553)) (node (lf 14020088513050675347548) (lf 8117261028144852451348) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 598033) (lf 3457325) (lf 6936804522011184791584) (lf 598033)) (node (lf 88255274414894044227608580) (lf 15301910628) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13356277955) (lf 139649654702126) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 1022421579755667488) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 113810124955787) (lf 3457383) (lf 113810124955787) (lf 113810124955787)) (node (lf 59926672416781) (lf 11677319196) (lf 59926672416781) (lf 59926672416781)) (node (lf 42336231399437) (lf 131953878499386) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 1044959921408114758) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253401) (lf 783713205506916382) (lf 1253401) (lf 1253401)) (node (lf 16174686383) (lf 774706000816341022) (lf 16174686383) (lf 16174686383)) (node (lf 16443449541) (lf 9150611998930776129622) (lf 16443449541) (lf 16443449541)) (node (lf 8389566517) (lf 118756651761676) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022421519) (lf 125353386082356) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399648923) (lf 1144008871808237612) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353229) (lf 1044959917515800588) (lf 16980353229) (lf 16980353229)) (node (lf 140204511772910) (lf 96766955749396) (lf 140204511772910) (lf 140204511772910))))) (node (node (node (node (lf 286731) (lf 3260685) (lf 84672461881366) (lf 286731)) (node (lf 105014166282391) (lf 1026922976333217797) (lf 105014166282391) (lf 105014166282391)) (node (lf 16980091067) (lf 9371909854331165917228) (lf 16980091067) (lf 16980091067)) (node (lf 123709890961569) (lf 1022405086275698708) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 7379454317793767374980) (lf 3473723) (lf 104464611000356) (lf 7379454317793767374980)) (node (lf 15503515811) (lf 1117018060839911524) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 1035940071326974004) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803273) (lf 1022418281623388198) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11879456909) (lf 3424633) (lf 11879456909) (lf 11879456909)) (node (lf 130304812884133) (lf 1008908577555300380) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893198023) (lf 138552156323916) (lf 13893198023) (lf 13893198023)) (node (lf 17114718439) (lf 5682263784414951669772) (lf 17114718439) (lf 17114718439))) (node (node (lf 14564139161) (lf 837764097616855084) (lf 14564139161) (lf 14564139161)) (node (lf 33538661720085) (lf 102265185058846) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748167) (lf 139653412798566) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 8117288046444081840142) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597587) (lf 3277079) (lf 7969714100451206758426) (lf 1597587)) (node (lf 10625473221738958618640) (lf 1035940073407561804) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 2089151) (lf 9372080991117006307372) (lf 2089151) (lf 2089151)) (node (lf 107598382910851810972958756) (lf 1130494776001740822) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 118759067680816) (lf 7453250302387237781643)) (node (lf 12416524455) (lf 1144052852877934716) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489772093574) (lf 1026943867054456884) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941707) (lf 1044959919931719728) (lf 1941707) (lf 1941707))) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (node (lf 97318524510351) (lf 1117010363385823260) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174932113) (lf 9150548944137946316878) (lf 16174932113) (lf 16174932113)) (node (lf 16175145137) (lf 8559982881516640485388) (lf 16175145137) (lf 16175145137))) (node (node (lf 18143888236565) (lf 837765197128482862) (lf 18143888236565) (lf 18143888236565)) (node (lf 16577257623) (lf 125354929586206) (lf 16577257623) (lf 16577257623)) (node (lf 66526426882121) (lf 9298240002412830916708) (lf 66526426882121) (lf 66526426882121)) (node (lf 1121531563521933496) (lf 8560181040999756775438) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 581639) (lf 3195173) (lf 104463939911706) (lf 581639)) (node (lf 12013838499) (lf 14362402902) (lf 12013838499) (lf 12013838499)) (node (lf 12685090993) (lf 117659421818926) (lf 12685090993) (lf 12685090993)) (node (lf 131407277777063) (lf 1022425977399590938) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 43433863553039) (lf 3408225) (lf 127555966140476) (lf 43433863553039)) (node (lf 11611234443) (lf 94561490010140) (lf 11611234443) (lf 11611234443)) (node (lf 1908937) (lf 112162668904506) (lf 1908937) (lf 1908937)) (node (lf 7584194605) (lf 1044959920737026108) (lf 7584194605) (lf 7584194605))) (node (node (lf 84023517438318590189256710) (lf 123154362794012) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 1080989262411497500) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 123159664394326) (lf 1728707) (lf 1728707)) (node (lf 2056419) (lf 7010609501709550452748) (lf 2056419) (lf 2056419))) (node (node (lf 33537050976269) (lf 102263507337268) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711622809) (lf 7527055302971760164908) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930377) (lf 1022401787203895308) (lf 136904298930377) (lf 136904298930377)) (node (lf 114852565098911132447113276) (lf 6936696429023057936404) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 79791760605869320014184452) (lf 3178801) (lf 103364830920736) (lf 79791760605869320014184452)) (node (lf 8412490009117514285188) (lf 16107217008) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161600707) (lf 9298167915131978907694) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642313) (lf 1022438072430329888) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600770206283894702214) (lf 3506539) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 90673421238059478307651596) (lf 1080959575597105180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249052438445024641036) (lf 8855446063959214129210) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906480301) (lf 1044959922616074328) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893719) (lf 837756396002066437) (lf 5972893719) (lf 5972893719)) (node (lf 16174686381) (lf 94568603549726) (lf 16174686381) (lf 16174686381)) (node (lf 16443482261) (lf 9372026971011221946454) (lf 16443482261) (lf 16443482261)) (node (lf 2040053) (lf 6124985643284297842702) (lf 2040053) (lf 2040053))) (node (node (lf 2214846479) (lf 136348368306228) (lf 2214846479) (lf 2214846479)) (node (lf 9224227824150620029082) (lf 9150422824656682041388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510272543) (lf 1022398488803180558) (lf 6510272543) (lf 6510272543)) (node (lf 3162371) (lf 7969840197942238478356) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548899) (lf 3244303) (lf 87970996813846) (lf 548899)) (node (lf 105014032031887) (lf 1080966174076698682) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 131952938975276) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1022418280415428628) (lf 1859683) (lf 1859683))) (node (node (lf 1812062219) (lf 3309887) (lf 127554355527716) (lf 1812062219)) (node (lf 2751782949) (lf 1144039658604183652) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 14362001460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855486620552901755048) (lf 1022424878693253158) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1450129) (lf 3219847) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 1135009369000722460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714383) (lf 8486529206778466173004) (lf 16040714383) (lf 16040714383)) (node (lf 17114718383) (lf 7010429357724455305228) (lf 17114718383) (lf 17114718383))) (node (node (lf 85231410240267290920763402) (lf 11543085061) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 93091568025198314593222676) (lf 9150503881753393463326) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415255) (lf 138555109113976) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023639) (lf 8560036925811680657422) (lf 2023639) (lf 2023639)))) (node (node (node (lf 106501) (lf 3195163) (lf 8117306067439661121562) (lf 106501)) (node (lf 10625756950164884619280) (lf 1117004866834595916) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12819325103) (lf 1035923578652360750) (lf 12819325103) (lf 12819325103)) (node (lf 128108474179749) (lf 1022435872735952918) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 80999653353768227677749252) (lf 3211609) (lf 103366441533496) (lf 80999653353768227677749252)) (node (lf 15637749925) (lf 837756396002066460) (lf 15637749925) (lf 15637749925)) (node (lf 7047028807) (lf 1144037459110920244) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 16845766704) (lf 1958091) (lf 1958091))) (node (node (lf 7748434236364146507923) (lf 95666437472284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015240155279) (lf 15435874332) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101173905) (lf 131955220676686) (lf 15101173905) (lf 15101173905)) (node (lf 974899) (lf 7010483400919983849484) (lf 974899) (lf 974899))) (node (node (lf 15944730714125) (lf 11678031918) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107986675349635222) (lf 138549069316126) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15101272279) (lf 9298240003512342544486) (lf 15101272279) (lf 15101272279)) (node (lf 1121530463204868280) (lf 127552879132686) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1630343) (lf 3162407) (lf 118757591285786) (lf 1630343)) (node (lf 8338730055520019054755) (lf 1035945570965700694) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 855787295642878112) (lf 9150548926545760272430) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 135805189808295) (lf 15234973722) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370651179753903570950) (lf 3391845) (lf 108864805060676) (lf 81605370651179753903570950)) (node (lf 12550758563) (lf 963864884028997660) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 113262180548666) (lf 13893214411) (lf 13893214411)) (node (lf 8389501005) (lf 1022438074443595838) (lf 8389501005) (lf 8389501005))) (node (node (lf 10671562903) (lf 126452763508764) (lf 10671562903) (lf 10671562903)) (node (lf 62125695672361) (lf 1080990361923141660) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832836819) (lf 136353804124246) (lf 14832836819) (lf 14832836819)) (node (lf 1859763) (lf 8117423153333391573004) (lf 1859763) (lf 1859763))) (node (node (lf 85837127663781805736280076) (lf 425989) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 34638710399027) (lf 9371729710346070769708) (lf 34638710399027) (lf 34638710399027)) (node (lf 68725987057741) (lf 1022413881831981068) (lf 68725987057741) (lf 68725987057741)) (node (lf 1139548161054703804) (lf 6936714443421567451156) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1384583) (lf 3424565) (lf 108862389141536) (lf 1384583)) (node (lf 1368103) (lf 16912449541) (lf 1368103) (lf 1368103)) (node (lf 11953832472922519257092) (lf 9298194936729743179822) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835916005) (lf 16845635616) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187857) (lf 3408241) (lf 1187857) (lf 1187857)) (node (lf 103915728511147) (lf 112155286732828) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980237) (lf 9371972912422530613306) (lf 13758980237) (lf 13758980237)) (node (lf 7584211023) (lf 15235514460) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825475609) (lf 963857190736281630) (lf 3825475609) (lf 3825475609)) (node (lf 8855234388183685070992) (lf 783713200071098398) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1098999269854691476) (lf 131956428636256) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2023543) (lf 81373390077966) (lf 2023543) (lf 2023543))) (node (node (lf 2080595991) (lf 138547525812276) (lf 2080595991) (lf 2080595991)) (node (lf 1548349) (lf 7896125292435443646508) (lf 1548349) (lf 1548349)) (node (lf 8523538511) (lf 1022407284896333838) (lf 8523538511) (lf 8523538511)) (node (lf 3416479) (lf 7231979442191768993812) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 8117414151631694954518) (lf 1335429)) (node (lf 855771900802187414) (lf 1144016568860000314) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 69823216607263) (lf 8486511174787770613804) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892579) (lf 1022438071625023508) (lf 1892579) (lf 1892579))) (node (node (lf 10403029131) (lf 3195205) (lf 104464745218086) (lf 10403029131)) (node (lf 3288670245) (lf 1135033558995271782) (lf 3288670245) (lf 3288670245)) (node (lf 127008023060679) (lf 1135024762163740724) (lf 127008023060679) (lf 127008023060679)) (node (lf 909421) (lf 1044959919260631078) (lf 909421) (lf 909421))) (node (node (lf 1812127763) (lf 3441021) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488437388) (lf 963883575726948380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893214409) (lf 8855473095452583051340) (lf 13893214409) (lf 13893214409)) (node (lf 1657386792662171752) (lf 5903633720499123699724) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 102815008776339) (lf 1026915281966759980) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416508055) (lf 9371873817837565493278) (lf 12416508055) (lf 12416508055)) (node (lf 972895731106496662) (lf 8855464099248444571744) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13872496543863466164280) (lf 96766553096206) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1155205) (lf 3473693) (lf 96767358402586) (lf 1155205)) (node (lf 15100813471) (lf 13825064965) (lf 15100813471) (lf 15100813471)) (node (lf 12819226783) (lf 102266258800686) (lf 12819226783) (lf 12819226783)) (node (lf 9003056068993060733092) (lf 16845553686) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 112711552835723) (lf 3342681) (lf 104466221613116) (lf 112711552835723)) (node (lf 8560118009301034123428) (lf 10603446300) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13490512069) (lf 1144039658134208564) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 1022438074040942648) (lf 2056395) (lf 2056395))) (node (node (lf 83417800140907063963435012) (lf 9060122652) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015105872015) (lf 17046683676) (lf 105015105872015) (lf 105015105872015)) (node (lf 1080987069697327304) (lf 8412724217184495861838) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 2056437) (lf 6936714439023520940044) (lf 2056437) (lf 2056437))) (node (node (lf 51129237069837) (lf 1035923580733145134) (lf 51129237069837) (lf 51129237069837)) (node (lf 66524279119913) (lf 8486529181489698734110) (lf 66524279119913) (lf 66524279119913)) (node (lf 136904298930391) (lf 9298276037806919712880) (lf 136904298930391) (lf 136904298930391)) (node (lf 2072827) (lf 8117243013746342936596) (lf 2072827) (lf 2072827)))) (node (node (node (lf 598023) (lf 3309863) (lf 6936714450018637217824) (lf 598023)) (node (lf 55528894341157) (lf 1117010364392734806) (lf 55528894341157) (lf 55528894341157)) (node (lf 104465954111648) (lf 126455514972206) (lf 104465954111648) (lf 104465954111648)) (node (lf 9076870067985174806694) (lf 1022413883174158368) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 96217938927759) (lf 3539301) (lf 127556637229126) (lf 96217938927759)) (node (lf 26941055131685) (lf 1080958476085461020) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 8855401027962940342330) (lf 13893197963) (lf 13893197963)) (node (lf 16980517101) (lf 15235317828) (lf 16980517101) (lf 16980517101))) (node (node (lf 118208171532435) (lf 136348368306204) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702701) (lf 1135039055815114780) (lf 11879702701) (lf 11879702701)) (node (lf 14832787605) (lf 8486511197877514797142) (lf 14832787605) (lf 14832787605)) (node (lf 8389599349) (lf 8117459182130410602508) (lf 8389599349) (lf 8389599349))) (node (node (lf 18144022454295) (lf 123154362794036) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178124558541550665754) (lf 11543150636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1567305453124812828) (lf 1022421578413490188) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 2089087) (lf 8560027921910960783380) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384581) (lf 3211577) (lf 91270471270436) (lf 1384581)) (node (lf 10847144904496058220550) (lf 17046683655) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758931139) (lf 1080966172666970164) (lf 13758931139) (lf 13758931139)) (node (lf 132506789404841) (lf 1022420480512458788) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2214731789) (lf 3506545) (lf 2214731789) (lf 2214731789)) (node (lf 103915460059277) (lf 125351036878876) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906611405) (lf 113263388508236) (lf 15906611405) (lf 15906611405)) (node (lf 7449927727) (lf 5460875833932270125068) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805780631) (lf 10604306462) (lf 10805780631) (lf 10805780631)) (node (lf 1466531) (lf 9297942726354516951070) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 126459138850916) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 6125012664882062114830) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636696838159) (lf 918836587625283642) (lf 34636696838159) (lf 34636696838159)) (node (lf 33539064438813) (lf 8855355984270085161004) (lf 33539064438813) (lf 33539064438813)) (node (lf 12913288357932064948254) (lf 1022425976594284558) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3211529) (lf 8560181044298291658772) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p36692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1431c43d387a600fc02192170d821cbc18c872f24b149762dd859ca4b3266401f804324b1496e47e88daa4b33adc74582e31bd9495e02480d7083e036292ac6fb0c8d2006484880100dd494e8ae83b6a4832364488891ea4530604047433186620a4a90ec5950445485645a8829922a20a24dac5d1011d22e60c5921c87a7485c90a88b90e8e1cfc92087b10e5e1a444da83d29de708c4751d229105926d67798eb70ea21d1c36086b500a6014402a80571c7e382475183471dd6168c19285891369494645b881f922e207a45cd215242e490433d879900e603dc08881150a7a14bc29c88b8a49f2f9c926c3fd17e522e673b8ded117217a477c524ba4421ffa45ccef302f21d4439f85d50c12072c2b9915f1dd612d42da88b91212491e4248238a483491c29e852f0b7649028b1c17722c5491e3d58691248d49262c6850d1479491e2e6808f00aa014c3a38753076d491608d814ea4831f049208d7d248734c42fb8d4ea4831f0491fd23b247b356c2f58d3ca47717b42f88d26901708bc0cec19d101548e629e808ea46f045422f523580a601541dd52338ed248c648889050e7548be48488b8a45b2114409c915102548ae45c922992122122913cd9b244b35642fb8d3aa4470f2c3d85221922e202a90fc18d243b044c047521b80a601541db521988020ff44c452178e7e1d1c1e587aea42b1d1c39f868f099a1eb2909c115011d484640589171055483e2e687b0a41b16d4401c06f100622ea905c371011d4826028834c95332a5c54c808ea40f042c0475205831e023a0d4c5bb0b41069e0d48027034d480e1ba8373011d4806162840107c147fe1b0870d069115f61dd83b3025a06040b245758aea1d0c2be51fd88de119c2b951fb8f821e3438787e8a2db1efc8b651dba3b61fa28fcc117011d47de44d8892a3eb23f447351738d4e45cc4474927924e22243f2c7bb0fca1cdc1ee51f3a24224628f8c721069e0d12467c91d119d45d630d9174a3df042407751ed85a646628f5c4910c8d1f5e36f87d6a3d3132c04751e7908a20d648a8834a3cb212c8f1c80300dd220642489091101478615b869a910b233444251cb8b6e472a8efc6530d3147760ab808e8ff71fec43051db8e9a0fb23ecc5e3081e1f628ecc8ed0d4d475e38487e68fb31f0c3b987d8a3ab1e3c3f347f78fee246a8e9c37d22f947463fd89190f91473e3e182d3084a0fc28e6c2cd22dd472e2a685a0a3931d143ac8576a38f021c045824491a3129c87347f98ff22342878c7c321e1471609681a4a3870b640d091c18872465a8dfc7730aed45be3e1837d22dd46f62a78551006546563e19194a377058c10f51b98f8610ec5ea51b78f2e058c1dd428385060d322d2c1630b3f16943a5859ea36b137c26e8032a3671eec3e391b1a2f646be3dd877f0df61f92325c61b0c9546b630f8711094e1e4c32f514389ae450a8d5c2b1055618ea8d2c6df234946a630f8623052546963e1840f234923ae3fd88eb0d4d469e3538919125223aa8d2c7730fad441e3e1837d220d468e26d84d90065468601781a4a33f198c324519d91ca24b28cdc6210c4600ca8ccc423232f1f0c1be83f4a32b109c1fa48b191fa22c28c9c5e50dd61f6a8c8c6cf09aa02d4278518f8e42463648d891d11ed462e87588f4a2871bbc8a151898dea461e3dd87e4a30b1b9c3625183a0e63fec0e18f58a30303ac169843d069145fe30e86e9228545f63cb8163076945ee8b58926a2f30ed48bbc7590b4d239648888e4a2eb1244325517391fa23b28b8c36f062d45be21c83eca2db178c3b987d4a2d724a448c516991fa21b28b3c0f501e6009c0418164a2cb1e2c1e587b2a2c70f0c0378883100723cc401516187021d6c09883b4a2bf119c255515d80860aac1258270818700fc18380c2a2b7207c0cec917108d066e0ce800d0335456607f822ea2af04ac094875aa2ab1e5c0b2515380820e040a450e78f2a439a8a8c4c10a26150a8a7c041030e023a8a6c61f0caa1b128a5c24b04dd452602a82c905960a4a8a3c61d0c42122a8a2c6e70dc21a5a8a1c7c3059a1b128a0c71109ae1b1289fc055055e023a89ec127029144ee0938187029144e602b84c5011d44de1869130a26b44c406286ef062d44ce1f281a2a26300fc061512f88961154854484f922e213a000c00f0002098436a8264a25b0044003800100de124c3fe88a7922a229a895c7c10f0a44aa298c531011d44ae38b84330fd144a63df86e50ee21f5a1e8c3d107a70f4c0475127899e023a892c427223123be45986a70ff223ba891c7190a3944864948888850b0dfc1e382850765447e11d81570445151610983ba8a7f14fc0438544a23b058c112511b894200ca88cc7c3059a10341f850f78db643da88bc773222d43be30c87690daa43ba88bc37d0f86103c21387d70d620fb288ac7bf0dda1dcc20987d6a227058c2d051118c3a18e2887c82d1212205a886c7970eb5442e26a86a6a2130df43ad510788460fb2882c76b22071efc3ec51018c3a122432050ff8ece1b6420387c8a1fb1f0c1be83eca1f71dbc3d850f99256222e48e888aa1ef02d417850f586f60f72879c7bf0fad43c61be82d307d943be12f8630a1db132c34d50eb9252249a874c0b503ad439e30f87130522197a5eac7910fd91a5616382c517a91a4e349808d0d29) (ReplayFast.packedGroup 6 0x1f043f451ef80a247ba1e9c7bf07a5475e16491fe8faf1efc3eb51d58f82475a8d8c7c123a9455602991548187043c06151ab8c3a46aa8afc05722bd460638c9180a3271efc8c9514b8556452a89dc041227544f6020913c8527015414944ad80ae12b2255c057095512a602b84a8895f015c25747eb8f821faa3f3c7c10fcd1fb63e087ec97ab1f045ea426f808609ba1fac7c307e9032601f80c8818b00fc06242578c46095a238c62108e10526020814881e3014407840f580a203d232fc61f0cbd0596029816481e7014407940ed80a203b2077c05101dd031e01f80c6819700fc065463b8c3a18ea31fc61d0c7d197630f865c8cb7187c32d46598c3e1962136c04304d909d6021827484e3010c1384273808609ca245c04509150fb63e183ec87df1f0c1f743f18f860fc21f9c7c307e543fe3dc90fe8c7b187431e46418c3a19023eec7bf0fb91f6e3df87da8fab1efc3ea51a980a246c2838c7b920e118e636e8638a28f01548d442e5808a451a170c2e505c23d0a3f7c7ef00314a7607680a7252702a4362528f9f6e078482d528b895a1884237875aa4f73c7c7dc81b7201149d63ad813724c549a62a985550065498e35e86bb015e466a8d8c10b0a2246c290cc46d0955483e3a087490f5946c605480eea2e70b4c21b8348a2931b5412f82eca2170df421c91b6a0e31eec6cd4fd180ae167a7abc6230d7a09c418c4f378ede483a63bcfab064a427a2e1c15b0b852a0e81f81b11e95287e3c485a10e861ec2509c7890ede28362dd87b094031c0c37d8c768f6f15342bc47b58f6a1cf43db49b99eae3fe40e19070936b137c07380ae930f130c26484709303173c4da4971835e070c7964967830606043d8455d8ede15743ad45c38b86167a48dd235005a04b414983ba920b1e2c34883cd0f5d224e79b8fd103a241c2444c023004a0692436c893113649ea37fc7b9236101c6038801b00f601f437f8367111249d41e5842b10d922261b3870d05a610941a4837d0f160f2c8cc83b508be081c122852b01dd1bfe1e98a792526011431c8a2f11124a4437f89ab13c6273c4fc86d111cf1d943e4c2c70f9122363c592688f93106c4c046ff87a629e49498a2f11121f2437f486d882a11623e4c3cb05ba105494746ff8ece4a4494987b9008a18e401f804300fe1bfc4de8a11133e2a5c1bd836f24c60c6420d870324fe19848a490f51512223c446861b0efe23f448888e7120a191c39d858b14a61e2c1e5886d02c60ee237fc6d10ece1ee401f804300fe1bfc4c3836f06321e2c1e5927f2292117c49b83b3044e1d143d885a90c2626e42ed87c9119f182c467891a8dff4a4494986ff12ce106c53e4967a52200fc021807f131e287c1b783190f160f2c20f927f2292117c4b883b9047e058c50685ed14011bfe368876725224a4c01f80430dfe259c381836f06320b04493836f24fe1d9c9498a13079621b4523c23f08bd222653c9293145e2222509ca13141a250c2ed91b2945f00fc02183f711da48644e78407131d23b61b7831e9113105c94980450c7223b436c88891356278c4e782c30eca10bc4fc89818e06249e3dc89269113105c3dc80450c7226044de8a1121ea2224494891921fd26063c587670db2105c3dc825f130226bc1bd82c507ba2224494876f2535277602080452515260612f801b00f601c421680ed0796007c021807f13024234149844524fd26060218f95251e111483f832521091fee3fd888891db105c94987b9008a18e494e89811356278c4e786d10eca10b4163896d127617d40ca89dd07c214d444489d3125223b24c0c4172526259c20b842d10d9259e3b387b9008a18e44c3898f133e43d436891b090db1d9c94987b9008a18e401f804306de0c6493f82c10d7a21b44de8967126e26bc36885f506f60f744dc88890a6a24a44d888ed923217743e7486d8f161ee4022863911da21b450848ed8e061ee430c86d122e6284c4c090f50bea223c54188fd0a6a14ac4768a2f2216291a8b9c6d10ece45ca94ed29d085e27e294ec417085e1bfe0228639152e26a41b7926324fe198437f8aa0a52701c403f801f25254a6e30c88d510ea18b41c98661077a1eba94cc7650da24a5e3dc87c8a4bf187c92f529586de0b3418c52938f160df493582930cf64982948c7850fd121e643c886791fa219a947c04100864a368468ff5071a42da945c5c70ae94a260db8e408f971ee43e550f5858e43d292fc67b0f0e497a943c2f70d8921b638180450c720b1c1bd83dd111e224c47e889b10da24c48d78a890cf6497c942d27f04ee0d3c19552839faa4a0679e81b7206549fe33d927d8e0e1cc28b5c25f2109249e3e4916b124d47464e48f35036e40aa4e4c1af03863ca237fc6d10c321d9c3dc803f008a287c37f89c9058e0dec1ee84d3111224a446a89190c561f3c2ea84e50a1228ea8d8d1d1111145ce3dc91b10f911bfe50f89c9058e0dec1ee86ff22e549ee49891aea4f30d9c21583cb08bd49de1c988db91b623f443c5275807e010c1b082c9063149ce46c891110c949c612f8e7ea4df0a5c74f524ba49601ba936c06f249602f2935c3cb08460eca3f4c7090fd149a61e5842d0765499e1e59265885a117a931c03f00861cc435c8318a4c31dbc90b525f8e0e196a92cc70d06ce1cc290bc3cb0f161eba31cc61d0eda)) (q (ReplayFast.packedGroup 6 0x20529d0c38100654e7e25385230d354e7604980d8a737047c0cc814f105a20e29ccc85f05014e5e04e810501dd1f9687591210fc94e563ab8749076d4e4e8c390f9a1f20f729c8c0a1271f0444062511ba4d24df42ce815f22354e361598270a31f463c3e3538b8f160eca8f4c04523d138be026804b1c5d4e26466879ea70f17b46b95385a48218aa9c1c09701ad4e063ca865ea6ff1c0c16389269d373b8c74d86451ddd4df693485a0a33b1dfc8d7919d12054dee3a693798eb21682889c4bf22254dde466892ca6eb09241305373860609ba9b8ce21071e3a1a9b7c6d90f994db63e1837d22194dae16683f0a6d304340655367820e03ca9b2c81f10554d8e04f81a4a6c302940d2535f820a032a9aec2a323c54d6e3af87caa6b30df421183eea6970df421d934b23714d5e35c87eca6ab203c4115351a3c64d429a9c70318d94d4645d85b2a69f0a441dd534d825a059248dc91b052600a40d2534b8d720fd29a4c6ed21e54d1e12c84730c814d163769343882643ca9a0c40f0d62441a99fc7110f26129c32c533d89a21a7299dc25f0ed218b299cc3fd12114c963c59324a66f103497d530f8796116a48bc429081e4c3c48b90f2a66b0f2c3b587b0a6671dec918533182260912997c37f05254cb635187cca6570f2c509532985920d22993c2c90d894c963b79222a6470f9c3ad5321a36a1b1298cc7670db24c6298fc7850fd54c7604e8032a6371b643e34c758e0631d2970c76725c14c6620387cea23f1c1488f531785b20fc298ac6610cb54c4e20487670f9520164028918a3cb47941174cf98d860c6a664d31319920fec67c53138812100c63f5311810a022412249178d521ac448b530f8e7a1d143f686b907d930ae9878409080a30aa987ccc908162f8a986c5770aea1dd4245530b8a9a1672984c54d0aed4c1e0418548a60b06541ef530387ca069a187c30f0d894c0640f87fca5ff1ba432052fd8e321b1297dc2cd07d94be636887650f8d03d605380f4a5ef0b5c16c91bca5eb028489852f38316023a953c677254d4bc63c6870f0fcd45ee8bd9296a5df093c13652ed82160d22975c46709514ad694b91f307bd17962f292b4a5d315342b952e783be408a06ec2d501ba0d22972c48b0ae54b8e0969154a5c310243e748a588ee229403752df8dca1dc43ea490b9156242a96ed07920ee162480b44878dce121c88852db85a60d3295cc6e525714b6605280eca5af1dac93584d10f614b563b785cb0f614b4e3fb890ca5a300bc25552cf831e174a966c2bd0d2d4b2e15e869a830f061c0a452c985a60fb2963c37b07bd4b1612f90f4a54f1b9c95352c38c3a12242bc92c1a2ae052295fd07d20f21e6c83452bd913e11da95dc8290fe94ae63b89110a56f1784244854d0b6e1dd42b952b58dd61f52959c0a501dd4ac63c287e6a55f0d941b1808e8e2f1c5c8d852ad88661c5c5ea50e9845243a2955c6d70f8d4aa63738775254f122488852a1858e4a82952c40f22514a8e372916ca543100c3e791f307c14a7e08580f2a53b1bac879529b8e2a46c294ac6eb0bce1f52948c115048949b67c881e91ef549ae3b587aea4ab0aec34b524586da0da404752018ffe21cc1ae51b38da246ca8f5c6d10f9d476e2d6879ca3b30aec34d51678f0a44d638a87e6a2670424079511f858623a2889c467095943d63b4929a9eaf00dc93649c980a24a724b8c61d1ead246e1c0891a8afb48d42be4929807e44d248ec78323d5245e3e091da922b1e5c8894911838e25c2487c1c5139124263de90f4920f012c92249038c364952476c6e311d923f637192948663015419848b9857222e247dc37d24d523ce3de920091e3014c8b3428385a20a0a470c09f2265235e216911e87c31ef41f0462b8c3218aa09fc039027d191e30d864684c700ec131426580760992130c03b04c111e601e847888ef00f423b447b807a11ea05dc037017502de01b80b6817300dc05c40bd806e02f20a8c04b02a1053e025814e82a7012c0a9414d809605320a1c0390285035602480d481b3012406c40d78092035a06dc04901b509f6026827c84ff013413f427b809a09ea0a2c039028911f601e847c84cf00ec1334281809a0a020a0c039028112560278494892f013c24b4493809e124a24cc04f0931192630d864890c7247443148d3923a235a402c929100922ae49488e08fe723cc3f948a391e6228a42ec8f310b921464798850901f23cc407481991e62062450c8f31155226e48488a090b7242442d482d921220b2410c909104121ee44d887a90d7226c43548439136210a459c8d311652106469884091d323f48ec48d991fa23ea466c911121d21de48888769193244446c489991322322452c8991149232e44c88e8917f226445f48af913222ba44bc8cd112d21ce466887290bf233442f4853919a214a3f8c9170fe1230e48b88c2913f245c44f4837922e20da3f7c9150fdd225648a88ca90af245444a4807922a215a39dc9070e752016481873a8d4f23c4353406f900e01ba3ffc80500dd1ff63ff806e8feb1ff403740198fea00623f9c7f300311fc63f88018a33f1bcc30d919e87bb1ef41ee43df8f7a0f7a1f1c7bd07c51f1e3dc87c68f9f1ee43e747cd8f721f32316c6190c5918be30c862e8c631864318521980ae48624c3c621130d47fe3e092908fd3) (q (ReplayFast.packedGroup 6 0x214088811712e152d691080b6a96724ec49f808ea96313e4a57c4c70915486e3a487572435279602089e4a95b1d243ab861f0c460ed41db843f05252d767438e21071a3b025acc61d0c3e2d465a88b5d0cc62d62580c61d0c3e2c0c580866315fd52ae263811109fa1522a54c4fd0ae5529e495888b07bd529630e861f00f201dc34b54a3883621b448454a19dea39c40da81c713e23954710807522795276a4e8de50386387aa4ec1c7039637225a2cb430cc62d124f8cef5036a27c29edc11127b5525e4009496a93745741a25495a4aa49aaa05c1110a812e762fb8b9c9a5317f469451df856a09c27d9c171053a4fc2704ce611cb60e347074a9186c21cc24f8ce551dea071c0e58e211bce2796093809f2335232e30e861f110f022c0448696900737ac0e18e228ce7045c2a346578ee21f7232ac6f50ef2461a2cdccdb0bda33822ccc4c523bd016e025805b1ef515c640185b080bf1aa4358834880bb228445d405b809e01347d88f990b32194c32a86570ae2016c3d6940b0f5d016e7038e09009a3e640278fb10b32195c2b886530b36016c7d983a705124f0c888863f0dd2524202dc59b0c4a01347cc839f1f46013c7d885990ca63edc321805b00be01743cd86731196221c1e1459b809a3e641cf8fa31c0e38240278fb10b32195c2b894090ca63edc8ae8f950b363ecc3cd89f1292a0e340a48f768b3701347cc915d1f2a381c704804f1f62166432b85710ca63edc1d3875b2786156c2cd4571809e3ec40268f990b32194c7db86571c12381c3a28775073e45747d18f950ae23ecc9e1856b0b373eb42cd8f768b3301347cc804f1f62014c7048e07075e0e9c1cf8fa313ca16542cc8a131f661dd48ae949d1f2a15c47db49e59f4601347cc804f1f62444c7d68a910ede1dd48ae8f95293a3edc2b886271f6627942b5949aa93b0ac4a4e4a91809e3ec48898fa3009a3e64704928b011a130c26292d51f662a448ae9491293f1ba48884a919f6e3eb47ca863f1521527626286988ae31dd43b78a910f363eb44f8857129370e347bb5499824a05228efc2b123bd2a463cd86271521228e45188ba8b370e3431389e48b3316642cd875aa92f212411b549582fa0604a49cf77071a3e8aa48c24b04d94a563b992948cbb0ab415d865ca91f0df43ca83b4a91b09c48ae82b70cb5522e1c182d707d952260c28148a90f190415b9110a90b40d479f81b71fad520e0c4913ca8431d84a105481820e4b62a3fc72d0e521b12a3ec05300a20892a3dc3d1011e1a443da54798a9a4db2a3bc819107551d60c38578a8e71e2c1da54718ee61f5a48ec61b123946e638491b8a8df05fc0b2546da5a61e72a35c6470f3a12342d4859ca8d31c545ea48ab91562462a33c92111b21c7aa32c4a70f261672923c801248d44263c59108a8c719b43ce5461881e4d04a2fc77321e5517604f83f0a8b7103c88351418c3e4502a2cc4730c55515e3b79294a2131f0c884492d925a23343ce51018eea4402a2ac2cd081a441aa29c29307652436486862ca8a31e5c1da544f82020d6405b8871a44221c2a26c5e70fb5512e3cf88cd11f1512636f916ca88f1e448ea51b18e1246c2a22c8e90e754dde9bb9186a88722cc46e5441856e09d2a1fc5730aea1d2c2a8943d830e1ec2a1dc74b0a9e1eb4a1cc4cb091524562a68914a86f1e14a1ac42f0fd550ce37a86cd0e3d50c616283dca85f19841a787208c73122431c542d8cc24aa2a15c7950eb5462e37a87790cda462aa14c7732205462e8c59186a84f11fc23854258812100c618541da83a24ba619c6cb284a4a5c3b38c32a84b102461948d391a623da9c4d3891259508e2a685d2a84319b4315490d91a62432a0fc86b1201507646c8720a83715cc3a587b2a8331d9c1fe9296a82f12242bd518ba3161c7aa0ac69100e2023aa09c53f0a92042c28e54118c2609123d3c7a70f461d6a0aac02d004e05549be540f865209eaa06c38d04c1502e3d587a5073e196aa04c131025e1d6a9eac09d020a44c4062939701da135c38c93d4903722bc40d54078e260d12a02c1830b2a0592a01c11b028550061c182d707e54ffe09f93fd87824fee4428824a7f3191413e53f78dd218ea9fac00701714fce4148807029a09ec0ee832101d918ce31984fb09154fc607f80370096046c3fe93ef903e09729f6c1c301794fae267854927d31cac39386c484bb070c0a0406d823a06bc0a04069913e207c03680690282051400a825d08f54f9e4578832a7cb02242e953e38f224f8622087eaa7bf045c2a453dd8106174a9edc5010a914f660888546a7af1cf43a58576a7ab1bbc99353d3831a174a6b5c6631ad54f4604680850a8d4f3e3318478a79b1eac34d518f8d96463a9e5c4b710014f263c887eaa2ef1e5c0b19177236d4f1e3ca87130522196a1dcc4f70a061b121d8c3b90e9a0ec29e2c2bd09a21eac34e53c38ab2159c3ad53bb82d2046c10081412776035a9e0c51501e14efe099809f07ce06aa9ded1f50e754eee4108816a77304cc3ad53b782360502429c14126ca241a408c24f04e118d631a827080d701ac033806d04c2214c4128811276b04fc00680b6a7670e841cc875aa76315343cb85a0a75f04740db8140a75b027c06253ab815606929d4c4ab0cea150a9d3c27f109b201c42653a58126035c05c93a3a442) (ReplayFast.packedGroup 6 0x585604e93970e3203b2b09c2132565017602e85b0ac231e6c1e1560f809605bc400560d853a189c1248262ac171db431d56098c6e09c2b03c11d02ea06ec0a056058552580e0bd88008b6b05ec3cd85b4801700f444d8801001611dab00c10f2b7d57fe08492d8abfb1ae4361851cabf71cbc9ef91010d3957e61c68144abef067411c48c7822214049d6480f901e231aafac823028557ce3028b32abe3042c07851278576449aaf7c0ad01561b12af6c7752b6d57ae08b82bb0e5e0ddaaf4c1150a91579e326851309555676088959cabcb042c2a055e38e16135caf0c6e10d89484e0bf92129147228c23b55df8f1e1fa2aeec3392bb704244e444ed89aa13b2aecd18d0e49575e3a1874b0f615756310861f0eaa1d242ce95d3898212aaae8cbb91ab617e469e55cfa27a15d29eec8131052035c006814c8697021c9ee434386961ae41a155cd8cee4f1a32bc6e50cad572e164835f00be0c6aae4c42b0769571e33d87b4ab7b0df421195bcab8b041c95955c38e8a0ed2ae0c10d2b7f027c89855bd87960ed2addc2cf015d56e60cc88351039348608d8d20a76f05a49db55b78dba18ea9ccd399115956d6254953f09594ee609a93b8ab63024cad851018dce4402140c329050156ce094917cab6303e405c55af85fa1b12ad6c4bb23c556ae124827aab530ee406255a788ca12cc23b55a5804a00740c495a3899a023aa63d4c701715686261808e9b3f367c6c4559f89821454254559d89fa0312acdc1dd048956668f1884b0461539608894e485031914140472b8e561a72a86c53909154eee04993ba863f0e34a864315862a1ac418f559782a256569f38496ab270634a95542b805a0a4c1c0942aab23193c149870d0d35563e31b8698ab1b08249ea48a3914616c2ac5c4c509595626136949f04e1561e08680c4ab0b0434898558389fa1502ac0c0950171558e0b881eb2ac53bce0b581df1de6053aabfc2bd011d55f60b682a92af705341e194ff910a20c2690c16929fe3482abcc6af0a3955de103934caaeb024cab9c0f901ad55c6342956f8dba1cc2ab6d40902c922061178881078555ae0c7913eaad30e941d6875aaacf130c2545565908e08e2ab1c11b29f9558604e81050189557e1099530aabb11942c68492aab7049410c8164930b156c2b593b2930726144c1808eaab3133430985d2aaaf013c9e55555803a009404755538036008c04753b5a4424ed29fdd3fb0289554627580b8aa9f012c0ef91e4aa9b133408a854088d311a4245554b801a02e2aa4c1490ede455aaa3c04f08ca2292aa2c2bd0d31550e0f594beaa8314b44c0553f8e22196a036c17100d954f609a81aaaa77028405186c4801300e411c88471092207c4008009028154e631b848aaa6f0ca406a549185565242a77c1f3064a03525a9c03929dd2c465888aff07fa2d4a24ac4650c8a1252a9ac21725b154ce2f19428aa63060c9a6552f820a44c2a96c54d0b4d54ae01f810d011d54a628885170d89549e25984650926549623b889f1151548e38a87ec8a371d7c94b45198a32146c3624339865e0ce436255218b12053aa8fc11d071a04faa8ec2e301750bce044808b0ca61a6a175c2eb0d460bca915c231245616c2a8dc7ff2a3322141e05517809a12dc32287ff2a2b217c13f5513807605bc02584bd26b954460b5811f03be3bcc0a6550f823a06ec928c175028249442d8550d85420f02a85c02b01e15426149802901d9541e14b824904c9541615e82b50c75540e2a685bb0ede15e2a80c169023607dc0dd8852a9ff4d940a040059142478c0028492a92f040ca4b54fd838e53ee118915b0281449e08b9126a9f300f425c91e29e1f025c06a490f921e3c3c0d98f1495672b3455b841b156553de35e861d0c4653a40628085021e09c418b54f58b1238ea9f6c0ff27d946763038eee968b02948cd4b41968a2d025a1cb4b16822d0c5a2919ca9d31af4a7a4eb9a9d239f475c838f1c2d4d0e3768741268553d618e8d6b063553ce3aa874108e615e2a78c38b02e604faa60c1691a43046c0a64cbd8cc6348265dc61d0c3e32e665c8cbd0cce32ea937d4c124de3a1aa77d1e310460502a76c105013a03b2a62d4c5045d53ae021803f06394e3607f8d6d812a02da6b5c61d0c464e326b3c5e70915331e30e861f1ada35ac6b34cc3998e330aa74d4e91c320e2470854e987160e3473f54e782160274a72c50101895306151829d1cf12d1ea608b46a76b207c9da54e3804601cc06254e1809a01246fc54df813a03c2a6ec74121e53a367468eaf05323a7a746c2a7053a3a32a6dc82f029d532607f8095299153665a78efaa9af0c94702518b8d92462a5a7c61d0c3e2d3aa6ac6110fa9534e1058207076953464208890a42b053c5acd2150b612d3e5ac8b4f169b199c3368b4c998f198c66354cf81f2478aa66d13d00ea2792a4cc17d2931532e40980d4a99302dca63c19d0461531642288290299530e311915d04e20224a4c9394a3bf187431191dea983187430f8b430cca2d026d1cd9f1b3a19b46d14d9f8cca199c6cf4875a24221d2724ce491c860e347064e698c4e39a2a5fc16b029d48060819200a97b013c0258e34a97703140138148a9731d243aa85a096af3bec778879b1d852d3e30e861f16ae19945a754b78c3a188c15b827085cb4a54172497180f6)))) (q (q (ReplayFast.packedGroup 6 0x8d2a17c2d1285d5ca6203917aae071b74b815701858e5c02b93c7bd058a59ce26a9672ae4b199c3235723abde06aab90c61f0d263beab8fc6c906a24cecb8ed27322915abe3ca96aeab0f027cac3571b86f60e52b8cc34f2e2f0ef422f48db84be4cec46d8394ae2b107c8c3487586f60b1412f83e310ea0e52b89c3fb07fe2f827ebc25f080a3f5aa68d4d103b15c461bd87792725400e0d79002a727106c38182c727255c3eaf781a2a94f065420e94a7230d5c3631683870f3d5c2e216917c97f71b3c3668bfaae13448446a490b84ee242ab83c2d506995c16495888b28615c0e33a8730ae031c1426a88eaadff089c22f56fd86ce0d0ab7dc0eb04455be67518152adef1ae418d51118dba4442240d669090211c2b7ac6e306355bce332933aade31bec32556efa1e2522c14956ed858e0f8ab75c66d1b3958a61fe9628900b0dec4029418acaf0b241af94068c7709b4b2b863aadd31064b0856e782265b961568376a7430dfc9d056e38b4e130c90c4ec99d925ac47a856e186fe5942b20c17d2c814706064964d05b24702b6fc43f22395b760758342adb717ec6a756d98e06461ab22c43f2c8934a68758654973b34a42fd8b9c9a5334a45d156d7975a35f42fe8d30adab088c10f80a501e158a6b148908ada73e9c0f7906eada3024c07c80baac6f1c34b1b56cf8e86169ab66d4df04395b2e83d900503863da2b64c791088311043f456c79f4e080481056c587d21b12b61d5ef2d015b060e78f248e1f1c3c32c53278dda4d0c99348ef91de13b2b5fc6e50c815af602280430c815aee08389c8ad73092c18c455582c2155409b56b78f2a0ecab5ac675278d4cce30d9332ad671f2c43dc87b12495ac6a9d80c8ad5f1c4432c56ad832a2cfaa17c28d285d5aae3b69650ad53492cad856a785a610f41f856a5887a594ab51c4d511d15a8602a80570cbd5a7e361831890bb09ec42e882ead3b1bcc6df569b811a0a4ab4cc24b05255a5e37986670ef61922b4ad22d0461531e04a80ff0362531ab49c11d027d5a46333877b0f3d59ee30d967a84af0dfc12b568f887e4d3ab46c77b0c8d4776110821f01be4772b45c2770c915a2605a8f52ad0f186c37e88e8ad0b00c42409650ad071bdc38f564ba78e592c873541fa83e1c92b40d3b9035559fe44b8830acfb5084469c8d30e3d59ee3c19230a62b45a446c832b0e4209dc98a567984ee0ef41d95677808600fc18a410f816a1b6c17740c7821e031ab3acff11ea6070c83656738db623a2b38c1cf03a241b26dfc6670e4136be6df8daf0cca36da6dcc66d1b7159bea9d80c4a39b10448e6566d821e032ab35d0f118cd468637c8720a1e310dc87849b980564682449c9b91126071c0e58f16acd3015c2528032accf0abc1495665822256fab31c34506861c6495954078522501a9a7c795269d59863338dacacbf014c0288222acbb0d148f7834c87070e0cb1883f48c771a6c31d565ba90e1a6c8885657aca202342659656a35746ac149565985260ec2b2bc26d0c75242e3bd86f30cce1924485879eacab1b3c17750ed8c7643b4320565381d60882b28c641290e09b2b27c2d3087a0fd2b26c09f0191592e15e84c50d39592684782e91eb1591e0c08164ac8b0a443ca93c707661984b21c3bd0f3d50be3898345285e196ab20c12502c9095e168828b04ad58fe14782568a6314dc298563d8dc60b3418b563bac6250029c4d3890ca9507637a86c90caa19b4a0e5639858645228f8c713278e0a4433091f0ac4f24643529626a1fb0b3487e5285a50a497ab1bc2c90dc61b12b1ad0e7278e58ce26284a8ac6300a401681a4a8bb1aa439e87eca897512c3904f3f816a101479f40a181920284a2e562f880e0b0c1a890ff2292585e4358924a2f745ec8c352398a7648e2b08d41923e64ce2982c37b07f64c12afdc23f08621172a18c37b07f250c2004c1710011553e0b5954ea82b1a3ca0a52c38eea4b0aaa3c2bb2bf5228e25c88a2a7df05c49f754fb82e253eaa8bc4b32a8d53f614e9516800b013c002543b82e253f22acc55928754ffe0b993fea75313049d4539f898a4e7a874c5d921d14a2e02b928aac1305ecb085605897a5812779c11f1de50a0614e8280a857451ca1555638c0a558aa77c09729dd53260d894c8a9ef1aaca7b415580fa05529f8c16b27e157e60b796168b6b12f42da55e782e657e2909c0532425547e0b9951eaa3b0404a8e449589761252ac8c2b12b2154860b7952084bb05c412e53a581f24e929fcc29d27f15036150940ca79b0af49e6558f856e563aaadc2b72c1118ce2678632aab31314af34635856e18d2aa6c18d2ab154e60be955aa9d3132ca9c54cb8c2655329bac29726e925c63558970a8431b24a10539d8d5653a29c6c1b12719247637e891ca6e703e49ce52a785664dca483c76d254d240e0b4890691f71dfc4814331855a0cc2437c78b11f50d6e07e835b299621bab0ac1052c2954be04e952e80b7012402d54df820a537ab16c44128d15136375944ca5d712fc97543d38d5a0f4a8afc4bf22bd452e021914aac571c64075834c887710ec87e5629a3ee24943e55627a2420f7234fc69f0d464e4ab12c6852c471db490b520585724812b10c48b0056031ab0fc2b304d9587615d869cac37044406556198eea18faac7c4cb2b1d585e2c4811f02a1) (ReplayFast.packedGroup 6 0x168a903c4cd240d60fe8308f3d05c64192c1ec1d11e7960662a69818b07310e42cc90f123a6113cc1c583b9bd6388c0e18e74b073058c21c837d0b324d3c0108081230212acc1bc7972a595fce020803f00863f847a181c320c116664db9455133210e48e9910b055e451c03e807b01021664c1a97f312c610144fa5835880e102ca59547989764aea2ccc43923a60f2c00f910b055e0a4c0b1879728f21d0c3ba98350b32169ac1ac07b00364cfc07896d508a2115485f8fa7064e429aa3cd10b0872474c157914728f15cbe01f8043212a5cbc858583382c60fbc228821eb06316ec3d6510da7424432c17c6d70ebe199ca3392aab05b1a3c348808eaaf31aa4abc582b80e601e42a458298e2a135c28e5827a51e41f2c12d7fd2f2152561e5878b25ae5252c11c4092ff560862f68cecb03f1024989887b0729203e0e880b9101e177ac0ecd550bda35da525c05300ae169a524ca4b149200cac0dc79706fe1d6ac0cc76f26d9605e6ae8d651ac6358436886f52cf9605606280cb0dc654eac09c16f2735604626091510a86143c36255a180ae5682c07c4d708fe5cc2c06cbb50bea3662c05c2d9232d48061529200b0131c545eac42f17a9601e8af859eb00b1c0c493580385720ddab94c6d92e5110a621493c8b00310b4bdc57ff81da4b6498b541f8d9a1be41a8941f021d5346a6883e2affb130425657d186f61d9cb9d46fd8f061bf28d3c4df01ce147237fc6190da2469c94c46a18dfe0f8a279c2c72fa113be27986a109dd43e630f861d0d31249e49397fd0e6a43e2bfed1870e66249abfdc6cb252d5fe639a83e2afef10b410f561989061dd413696512c321abc36e869b098a11c2bfac2b704dd5fce3b99478afe3103ca265175884e58c413946fd8dfa45d2bf7c5dd0dae4b82bf6c09f00655fae2158345255e056c1e483b0afd305841dd562788261f6a34fc69f2e86589c94b53a7843e029411151f384924e9c9ba48f3880223cc8f99298afcf1a4c86751db8efa476abe9c6192fa55c063de9700afcb0b0c0ca83ff2fa15f8e0ca83e2a8d71deca3555c584125712bf0c5f31a794b4e969851aafbf199447d57dd88362dfabedc3f725315c563819714afb3106ca0e57d785e204041765519aa3220c2b22c75d0e8a5912beac0b51ed15f4e36a911e965f1e0459757d188320f82441c85111054ad6201819522f61cdc95a4bc78cc62f1ab3cc1170a85192648f88cd124247d43bd875d0e8a1cf432496790f3d1fa621987e8af9f12842d357cda3ea191abe5c6cb2d2e22ac3e34c4d8dee1be46264db18cce198c6d850fb8b8e43eabe4c5bf26695f1e26184acaf8b11cc2b956f586de5bd2be1c6a90fcd5f069aa93b6835b04b405281acaf7f1dd424494870a615ef621793c8aaff133cabf57bb87961e2c3d857b982ae0f241da57b781d6448c29384acaf6b198499d57b388261f5abd8c5bb266916960b187970e3203ac21f96df04460454bd8828b050e568c9be85a50b4202ac24d8759069222e41da55a3831a568abd8c43f22ee46dcb1584a105aa4e8248ac5b7122906a62a681a8af5f00a401681aaaf5b024c06a57ab860e5802bd4c76b0fa95e9e264804500a2042490257a5830a44f2980c175023a4c02bd1c0270106052297ec2d325f95e862ba854f09155c8608d8b52ade71b54b7956858c3a5c82b38c1c32ce10e0e373968485af0b5c1c1560985525822a77c0fd29dd055603a8154acaf10acb2b56f18efe5bc2993c7bf264d58fe1bf963ea6771b5499d53cd89a24f3299ac78b26695e7e042869ca4ef1b5499d825f24ed5e763708730af375b5408482228e0f0fec1ff8be68ceb1b7433a87930e0e4cfc398865906ea127c2a0478d899a1502387c78d0e1d5e3e045978eaf33070c9d257978dca5af2bcac66d2d055e4e3fd90f6af2303ac89148ef89aa23babc7c0830a855e36379871eaf0f025cbc353e18f1e4f82bc5c2c707b95d6e3c9975aaf13119c245549f8eea527a548c6e30e1a2a42bc3c1f327355e163668724af071bd438f578181fe4792601c6cd180521c6380967286b321c41ac53218e164c8290ac16f24295dfe2bb857b0b8a122abbec24b2ab55a8e36b96a2aef7227423b46b78d6e14229a3d34721ed5de60ca8bb2a8435084a3184730b5215caa31c76128c55dde08191e4ae831efcba05775899215eabb9c6e32ee52b7ebba8be307f62b7abbac3f907fe2c0abb9c36f062a4e4418b577181d610c41af976f8e324ca2bb6c5fb1ab15d2611f9748aed70d9cbb4c431148d5d9e164870d06c20d12bb2c5a10f26457abb1c43106895d862a685b70b3e168439e879322be15e2980d30102855d7e333891caebb15342db9464aeb7129c2d357598dbe4962babcff51faa06cc0e48fc9275a3c7261cc3fb18715d563c9849f0b395d4e17a83050d895d460de8f3cae9f362499f8d36ae9b19f43c98707093e1962afdc3672bf55d2e10f843129bd120693491a3090200caba4c4312ca55d1e202974585860d4408757438d3e45eaba0c719264d5cfe4228232ae7b1b8c398573b87ba47cc3e757038e0e5c0a3edc6ed0fb559f6336967cae7359a432f57378d961f1ab9ac2b9229d5cce0418376ae631284238572f85c63da2b96c18b04895cae02980510435590e4669642ae0b5c1432a4235805a068a119c23300c6)) (q (ReplayFast.packedGroup 6 0x30ec5c69869058e0654a4c83e12542223c2ea925b28b215ea4b8cccb10f21bf435e86ab22162bcc67e8c2f06de0c646128b65185a61a4a4c8e09170210ac2168c79179a52b44b881950a5614d4a6f8d4d275a034c6f9510ba4361bf43a486bd0eae187c3118423233251541da83b3025a26a4a4c919b16ba029415882931b5b0d9c8854af3984a2bca6a3c37306ce0a4a612c41711e61bf420a836f08bd2bce66586fd184a0dbc6168d4715e52e067408ebd071a386a579c6fd17ae310c57986fd30d2526422f8e09085a2e04114930518e247dc29a89252fde311a6a3cd4719d935a629a977e9a8f1af43558ccb0dfa0dbc18c803f243621e430e861f0c46188499c888f23ee47d449291651b5a2d54bf78d1d0a0202fc29194a10066351cc348161123a35a28b2d7db11e5309620a88f297af10ac1b3845e91e7332c90d88790dfa1d243aa86bd0eae18743a0910711e639a41b9836f06ce0dd48a383b3082e45946128c2f13522f9c5eb8bf30da23ae416383fd02fa5f4476792030baa47a42688572a2cb1d5c3a486fd11e60d9c1b991470766105c1b786bd220e332c9058ccd190a100476848f38d7a441c665861d0d560c5c22b8417085610b48b2920b199a32fc6428b8d11e60654584520b8c3a482c67e88cb2ca9482e30e90ff080e246473f912104be50c467b5165984a30bc5f38bd717e61b44b084ccb8dfa18743118ccb0dfa1acc35594b70e613a5ec1692169cf31d243a087b090f31d04330921710f136ee35e86ab01620c6472f8e5b1c120b8c5f34db389fa122a137c61d0c46010c159920b04dd33ee30f86210b2a12b2614ce790c4e3a5a550c6d70bae1f3243cc6610dfa1acc35587310c3a2a846d98a9710f2198467d86fc954321e433086fd0c3e2a849ca8c291b7633eea868b5699970acc1b7826e985321e49ca91650cca1bf43a487570c3a187c311837306ce0dbc137914718520ecc211844519f610049388ccaaa1b39a40c1921b099a480a616c6b30d561cc2556c7490eae10b4b8597b90ba52a865508665155930a6616866518515376022861d0c42131ca8683d090f321e49cac6610d561bf4359873090f30ef48b286fd0c3a187c1a79395089e0dbc665984910f230942038ed090f353743328ce510f230a2a6ecc2d19f621e62038878a72b1984c3851658e82198430e8db50c3e36f433292171b8539a63a487570c3e188c1da833127292f267348e5a8dfb1d046ca86fd0cc2485cb3046fd9df62f24c3786fd1b2a1d243ab861d0c3e1a4cc3494b722ca0ecc446842b29ba526475c565587f239faa6ec61f0c3a1a4c1fb84470e9252dca4c8e0921f61874a56934329ba59541148da118e25c7c611565595ca2d54b8f8af2a9bb2e045e2971f16e952b65e68b65045236a28b2d86f309d2f268b28bc8a92b52b41225165b0de187c30e86930dfa36543a486bd0eae1aac3a08ccd2686516c99a8be7190a5254c2790f30faa0b141d9888d07ee15942158447171a2c2461d97e506a2223c70a8e5f10ce070cb2a4bc98e82485cb424b5b8d565372465cdb504be30ba37ec6fd30de61ccc3497c50eae613c437888d0e921d043d890fb0b762d2c6798bbd2a62065472b46fd8dfa61cc33097c50f3261bc6ca86cb0eae187430f860111961344c278ec30d2e22347508295056e4c447448e7530ae09240bb83f707864a6443e8921100e2364bc6827e9197365437e987330be232c33097c522ca1b2c30f987517922d6c379862b8c561c7a5e4c6cb0bb64be449088d9179161d63ab861d0c3e2234158986b899e1a5a5e4c6010c3e091473682292f1a2f2237ed86f30e661a4c2f88cb2f8a3654365861d0c3e36b45aa986b0de661d46d085db0f9a24848fa86fd178a09141148e74b0eb5f14c37874921f561cebe298718e82485a37ec61f0c3a36b454b921b0d661d5cb85888d02ba35a413b919b0f061bf43258d47091a469abe2d7c51b2961be6ca83cb2f8b5984b4251658b524594be285a90e921d043d8861f0c3a1a4c2d491651df561b637986f71a9161ae35e861d07ee100c8838cf6b0d31d243ab83b5272a10acc3151659b2a1d0433091652cc15f161e596848c5723dc3fb88f911921d543a0876525f218ac2ea97c487270dec1fe8392b0cf3a2475982e31bd561967448ec3071a388ac31c2b1228d61863a487550eae1d3c3a0820f041649d2c2fc61d0c3e021c0428696acc3187cb30866d0cc636eab30c61d0c3e59846d9585d8c3a188c180985b856609baa56c6b30d7a10fca56820d069121e61bd8769058a097c8a4887907256166264857684bb003412e58578c3e187434987490e821184c2ac7b109a249525a2c12d1689614e3328efab0a3041c1a4584f8e92187430f87410d260ac43d8984d89a21a5aa6bd4d71d3d612e2668546b08b1874c22571f85865c7ac24c3c707961aac35e86b3220e113c3989843899e43e2665cccb197e199466258338d621ae439851d381fe05c40e1822ea2171c348b94439a3860df421c91d3221660cab34d669206606fc79e5669836a072c798510bb072442cc21828f0f2e0df421c923524d2058c0cf96690b4d611e7fd8fe7064e3ddac1ed83d1faa072c78e583d838e60f2c22c54d0eea4db2c21d10b0872474c15796ef06fa60e43cb923502c615342d0818f08a2481c11158418a9a) (q (ReplayFast.packedGroup 6 0x12d40f9816f25765482c39c61d0c42122c08a8484b0df1874310808b0112020c0c684850915617e35d86b3019a1474c28c6bd0d7602bc02287490eaa1d5c3a7861d0c3e188c310874100ae12fc8899263091614842929851048a057c88d856924e961460c68154a9ab36cc76f44858eaa1d042428577030a55540a44ed799fe177469d4db38c3a18842638db28c573b7c315985129aa3b5ac2bcee50b1a38e292bc41b03ad3b5e0668edf0e921acc35d87550c3e1d04c2b85770c26063408a82453092077410587ed03ae616c285851d222615fc76b8e2303a237aa76bce1f1dae379471c8903012603e4417881924ad616e0eb87490eaa187c8af85a7247748ec921585797923b7ac2ad8550b0a161c71a58559dc6163471b557782fe55dac28c62b1dbe383c30e8621098e2f242458e6f09fa07446e8584f822a5ff60c682448c573b7c2b6862b1ded535604f959c8c573b7c2b4861d0c3e1884263848b2ffa148429a915f2baa18ac7368e6b0a1a1614693462babaa1d24359861d0d56187c3a094d50fce075c912984f1a6e34d469986c90de6198c315584f8a1a3ba2bfec4c70ad21d2430f984f22be5754bfe850d1cd63b8c0c28115048a180c2a392430882075ac27c569019a1d2435986bb0eaa187c28e911329321682c24c20704895ff60938d310c06522473653a3a74602daa3bd47703315fb62618cfaafcb1d243aa805300ae168a98ec05126395f6e2288e78afa30624be2c4cd0ba5368e30e861f1b455ee6092919aae131aacb84577f8a02586a2ebcb3d0bae2c6abb1c5d90bb6343ab84c7410fa95ab66a79661965a176c6ac56558c0a072c0b58230ab931d543a08572a2e301448b854d38c3e1884bfe54958e921d5ca4a94d32621525635986bd228e52542159850a92b1d243ab949502fe57229dac6230c4200fcbf6498b855a0ccc8a3406b80720b8c05b93b51316003c03587fc863f05cc18f5611854e555aa9ac093016d543619b9534a99b0af43d59842a963084c96c54ad809a0a743fe54a9861a54ba579c0fb020637ea4b8c6b30d562bcc4b898630e6125c64b886ab24b25286158984292e30d9c3a486b30d7a1d5c355874107961ebc158842b076a0d2422f8967021625c4a6a9494a8b71d243a0984f0f5d516633286631b214b4e96981df03c237c29cace31024a38529b8c6b30d7a014402a834ca31b1c848c697faa4131d2430e861f0e8261543d74b5596aa015435986bd087a48245aac75716a94b4e71481f31be945c602086230c42029409380329dbb5ab45dc4e83908a08ba724ccfd199a32142018b0899fb392420483fb19f939265b283fd163138b67168e3b0c8a38d2708c6b30d7a5d8a704c5c7241d36eea4c91ca978b2f147354cf78a16457a621c4b7096a3bba5e4c61d0c4252c25e2ce5d0c8a39c25bacb751df52e3676e86271d052dd675086451dd12d5637e964e91973bec76f86271d1121e65e48e708dfb067c0d0919a83af1d0437e88790fae45c446586fd10f21d043eb91710d561f543a4875730d232fc0eb9843266a259c3068b7516aa117c1d98115292a618a5bac6fd0d5621e43a087d50fae32fc8b881d730864cd4306874930d2259c267921b0c464d0c30e827317ce27e45848cb7242660b49338111171a08a488541d78dfa21e43a087d722e261a4a4c8cbf0d561f542ea83f70c464d0c30e82730d7a516c3a4875705620ecc223842b085a2d545f38c3b190a2c245c697e5032a22444208b75196e08a46dd81d696eb21e4a2486fc96ab10b437e88790e821f5c223917130d2526431193430c3a09cc35e945b1c122dd46218cf716aa38445e24b758dfa21e43a087d722e261a4a4c86232686187413986bd28b62b945f98b751c2306540d38e48988710ac20b86fd10f21d043eb91710cc20fdc31193430c3a09cc35e945b0daa4a2412f933b1632310c70888df0586070c950c86b05e145c635986ab0e6245c465f5163979a458a944d33b2e1250c2905c4d12415351e6a39271838606c4706524f857a610a905c2bb21f123ce30e862330b521e6479887911970af41e5984290f323cc43c86fd1196493c8b8920b1d9d493e47988790dfa1af493891711d9e441c927527191e61bf435e86ab06de45c418bd1df062d493691093ec919723cc37e88cb22e31acc355844f0e61232e47988790dfa1af43ab861d1d9e477c743924d299a0fcc8b8924f11963332927d271249d45c635e86ab22e149c620384011909493643c88f323be3a1c76786bd0d56379c18e82e9185e2f9c883924ca417477c9b88ccca2cb187430f82bd09961a62885cdd11cbe0b8c72d4df3a5a61e7a6b4c2b10525353672d8e610712398a6a3d2891c1d332e043808521f125c690d897091e71bf44798ccb0e921d5c579844d0765332e47986fd0d661d5430e86ab0c421d04665842d0e620454c34949902fe09143088d68999723cc90d86fd12e31d243ab83b5076605fc359861d0d56187c39884cf022a0ac4a0a869891e71bf4479897105ba32fc20a842308bd32fe3a48757088a2bcc1d94c259d4a309473e4c2d8eaa1d04b0d8501295130961718dd8979b0a841528e7a95e7187c3118d4692e323cc43c8971199a2bcc5f34b81914e124a579c6fd06de5154642845f0c3a32fc3b286d116120fdc37e87550e82105c215842d185a) (ReplayFast.packedGroup 6 0x4546d9861307da4954028820d04120a043f3985b136a466a1f6cdef1c0607446e3406b9dbe01141f684c900d6045424287490e821ebc1e880511c0d12163098115031a55341228e070e921d5430f820d0b4e0b9628a915e85031d543ab820d041204da035c4c905ca15842b49275031a0a0435e861d0d56187c08a8db31c1e3984a6692550fba16ec24291130d2e0a5415b831900d6083431547dd8c3a187c349958f0a46619457c462b9c7a1af435583191dd2619cc32858d17b91216355921b28290fb676f828107da188430e87411792132c2458e0f1b6604543a486bd0d56187c24287b10d26563c291831930ce2b52242c61d0c42132c24582bd0909110630f8cc3197510ee6d18d7887db483c76f82810eaa187430f86210e82131c5e4848b0aee0fb4290915f2baa381c21d98551a5634b4c298d2e87db3b7c26381150e921d541f685471c0e14542ce861f1dbe444c26381150a8e1d543a08bc90aee483c35986bb0a3a10ec77b98551aae1d2435987e71dbe131c172861d302e180c778443b841a59021f6c4c70eaa1d045e48577030a011435986ab0e62381c02892028503011435987550c3a1aac31087410a16131c5e4811509160a042bb818507da381c028843b0a8e480c398443ba41e14d4a6c43ed9c0e0454263850b0c3a18842458e610a8e1d241f6820d0882616a1f6c50b0e9203cc3f48b4303ad0a0608a8bc90c260a0492a406b9bde371c6fe8dfb1bee05ccaf3838d02024d540354281808a142c2638bc91b6615a408a86130a8e0fb40c681dd050260b402980511be234846f742818c3e142c8af87490eaa55341408e0687db1acc3558731031a26349018453089a1f741f64281841a169a06ccedf0c56036421d828091cf1b24b3e47dd8e921acc22687ec88773b7c21d87dc87db0fb40eb47dd8eaa2f243a08577164e131c08a850b0c26151c30e8621091636cc7048055022a142c3aa87410aee184c2a387490eae386c1dd43eda6e201dc35e87570c3a1aac31187410fba0fb45048271273a3ae4473498d8d661aaca6684550e61239e4d6898d13ee279c36a840111cd386e35986bd0c3a1aac311844708961134bce831b2fea3ae449f4e098eaa1d042bb818d008a3824047435b81260d6a704c6b30d56480c1e398690e612c9e26381150a16184c2a3818d1b662f24c248b269687142c5a14b2780a603340229263164e057c92a4b438be25b5a593c053031a1d0474b85d2964b142c2f8924288773b7c6d9861f0a16457c06680450876014c092986f24c510ee76f85690c3e142c8af843a963f2dd452c443bb0aa1d543a485a316590a0630f850b22be143473540d98c563b7c06c82810c3a188473584bf0916138c30f915f0d7a2f246d985210a4639bc6e893a503f6080410281dd1c8238a473381a719f60f94736860308762d0a140cedf0c3a187c31084c7179204546d9848b09c60a046f093a503ba495429085351cc22c9c5928e0928b23b9a140c61d0c42131c245861f22be148c290911309c636cc08a8bc9019a4954c2881dd040e4e94a5c85bb0d262d3c6f340d98c563b7c06c96030c3a1884263848b09c6617cad893a5101a2024410881326e6535c1408b1f1daa386c2268eb29c373a9c70d8ebd1ad6579c7404b1f8e921acc58f4281b0be187431084c70916138cad8880910264dcc9d287490d660a0458fc417083e1fb40eb4281a9ae0a0458f8ed588aa112c7534b1f9d4a113475e42818ad2535cc2f861d0c42131c24584e32b624e940ee880d01f200dc24680450502484c58f428180920a541408eab089a3b52a6bd85f0c3a1884263848b09c656c4404881326e60c844068821274a077491080f9006e0124066861f0c460c9c192985929ae0a4c15782ab052a3b0474382812bce3bbc2b48e20b0b304545e4848d0eaa1d0425b82a70ffa616409c85770c264952c2ccdb3008a6164c3a805324c60494c395875b0ee15a458fc4c729721874310848b022a2f2492a8521163d616630e8621098e122c08a8bc930ea61dc2b492550a426162c3bc61f0c46384c7058293055e05b470b5875b0de61ce70983a91c3561beabb87490eaa15a42ce572182d25c82c31c58d2735580e30e86210996122c271960303ba4e94c2fcdb31bd5580e310861d0996122c5e481151cc24956c3782449cc31d2430e861f0e8214d43098693259a1ec2707c61d0c3e383a140c4b52c05036630e861f0c42131c6d9848b1ba2138c01b809301f202e4406880910260364190828130c639741928e5f1c1f1cbc92a42819042012473884b7050239b42b48e0f276e38a4c2f8e6102e60aa4400585f873e3974194839d1ccd0a0625b885b0092581473091df1cb60a8cb078e29073a0e7c73382811cb961663a487550b3a55dc58fd855163d566e77685891c7149d63aa861d0c421d04c2c848a8c573b7c31592751b6639046e88d47037e15b473752758c56535476f8bc9098e61bcc2f80cd008a1d2408a959b0ad2184c2a38245088249d4909985aa4eb04543a487550eae1d3c3a0807724c649d40af954d07a21a443d7559b822a61bc30f985f22be1d5402480cd008a1d042bb987300ee0a549318119024a61d47288dcf1c9e389c25a803701f205bc2c487f50ae220a4300959b2a4161d6c3a81bf1bd561d60248ee51bca3bb471c803701f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc2b094d5135a379407f84c90ad249d47078ef512b205c401c894f09c612dc5748e032b62203491088212aae52b49db82a91d3a38e41cf8ebe95d33b7c03785610992535470789ad1dea37944ac806b008a01444c58b451d3a3ecc71c49ad8c0a01aa4b0c0ff12bb01b49aa822a92b33b7c03785691c45255625b91e2929f3b7c03785610ad201aca4e894f2f56255470f81cd1c31255676f806f0ac201ac0e381c51d99253e76f806f0ac215a457c806a80df3b7c5e4806e909718743118e8d254e49ba404d1df1cf51f7688794c0879f0424a86425d84ba02e21acc7fd244208ae0d8958081bb04745a9406f80d61d543a094d50aee03741e78cbb039606c4729913b06b2037403583cf045608b411487550e823b7c2bb861f006e072c0d88eed1dea3afc72984bd0f360aa48b88e030092024cb02806f102e22fcab985b30a16457ca4c89ac879f03743aa87410aee01ac1e7803701fe072c0d88eed1ca605e48b8913b1c063afc02483591dea12f43cd82a924190d6603580dd03961d543a08edf098e15dc0d88e5322e2380c049913b1d7e03fc30e86210916138c7078cc3296e3ab474e8bcd1d0a0c9417183592a390f3ea6a8dea873739e487c42af833a02f206ecef10eaa1d0476f84c70aee1874310848b29aa01ac02287490eae187c31187dd055e0374425880915da03fc1cd83cf06620ab48a7808f02fa0ed21e7ceaf079e3ab2425c61d0c3e045c29c85371d5e3ab43048b4087373b7c02284c70c3a188424587dd129e03740358ef102f2535430f880915da00dc42582e512ba25641cd924a909701aca6a861d0c423b7c263848b1de21f7402280dd10122bb401b894f02f2310c4da8955100220344ac40dd8fba014c01280752436212c8ef80dc92b31f740358ef102f218743108edf098e122c27194d5008a187c4048aed12b202e48898091297205848cd494f8c3a188c4a74959806e02e4ad8800f1c0a37e4a7e8dfe92ab1f740358ef102f218743108edf098e122c27187550e8215dca6a80450c460144085880915da03fc4aa894f852a09c493748098e921d044ac42af8fba01ac77881790c3a188476f84c70916138c3aa87410aee535402287490c3e040c4a7880900a2042c1728c43055e26d44aa8aed12b30f443d94955a2e200dc40087f5101a02e4048800d001e025446d8e4527e6389a157c7dd0c3e3b7c40482e518861d543a084c70aee45c44a7806b02063bc40bc861d0c42122c27194d5008a0abc5768ae9009e25544ac89610cca3b9a574c0370c3a3d5c40082dd05c620348a595811c85202676f84c70fba253c03581031de205e430e86210916138ca6a8045101225741578aed07362ba2576cde71bca0f3e3048b4f0a6a2d1a157c7490e821ecc1e782ae95d7187430f85230a422d024aec61d0c42131c245861f009e01244aa89591bfe3814331915f0a4625721cdc4bd07363812574c0370c3a20047ab880d05ba0b8cad8914b1bed253e153829f054a3a1c8ef8ec0873718743108edf098e122c271806b0c3e310c8af850b073520260358103069e1f7477881790c3a188476f84c70916138ca6a8e8d29c2253c01b88091d3e37e425e96a8901301aca6a861d0c423b7c263848b1de21f744a7803729c20d3c746810302f2138c4048e051c0612f43049246901300dc30f95b1064a203440488011026310c67b9372929f1af4359834f068e187430f8de71bca371c6ea8609064a2bac5768ae90cc614d457747dd80d63bc43aa87411dbe131c2bb94d50d661af47078cc119861f741a3894f1baa371c6968dd6929f3b7c2638e0f00d605e430e86210916138c4a78ead1a5e37ea6d1c1ef04611f7666187550e8215dc3a487570c3e014417287dd076e0ecc2ce953899870154661494f80d605e430e86211dbe131c24584e3129e3a746fc8d2f8c1257dcad8494f8d7a1acc76f84c71c1e0d1c4a78d2d864a2b9a4a7c61d0c423b7c263848b00d61d243ab8e030c12253c3ee9499076d253ea528535129d34ae15e91e8998752843ee8e78873707bc9d242af8d661af430f8623055e0a4c89f839b022e4bb257ccaf91ca606bc70f4af9836a071c70648db80a65ee23f4c76911b51f76265861d0c3e4b34a6e916481bb01ac07d861f1dbe52e48898c43164e52f46d987e901ba379c6f18de51b9637846e986090b120a8c2b840dd9dbe36cc3f4806b01f6187431084c70916138c02286b30c46024cad8880d10122004409829524de1f7402a83210066023c06a811701ba079c5e6839b1c65212e30f8edf098e52e48898c43297a1874310848b09c61d543a085771b6601ac022862323be1fa457c8051021645c4019914f01220a5415c884b1983040c07f8dd690972c9c42587fd244202e465dcde30c123792621cc431dc612f47734b2782f205ac71b484ba3c61ff44259221046202e46e581df1b9d2be63f494bd1c0a38047018df71b8e37c46ff84bd02f2182415180ff13cf16242b849b5809e013474c49adab363b923f4c03b006e374a3eec295228e49ba315c7490eae187c3118293067e0ed2242ceef29ea3b9a220ce3b096e38d21f6c61f19761104a2c866d1981036608f921480d703640358e7485030af48a7406b9dbe1d5403582810e822f242bb8db31c0e45c477b8deb037e395a140c0450e921acc35e85690ac2) (ReplayFast.packedGroup 6 0x1cee00080ff00d603ec6e3898b1baa374c12480071b9204740d7813f1bc2119402c803d01221cec6ef81e30fe620ec0cc473b800e21746f38dd30c4e372430e8219073a37640f2838d171118a66e78dc9035e262c6ea885d1bce1af43ab8ddb07e618a439d8ddf04320e746b58eb903ca2ad239dc61f07b2078c6728ab70c8a039c04d8de08c53262c6ea885d1bce014430f89591bbe0f640f1894319ca2adc8cd864502be534c6f0461790fe0f02037c06300ce01ba000c0fb0002381a0cdd2051cd104fe28a809a800300043a088c7000e11cc02889e501331d542bd400180a200fc04e919b00d6262c42e86230c3a4a9c404800123de026404d815d11e5026e30f86212ba50266035809d01ee000407883211012014401f919b0232262c42e86230c3a4a9c03180651c763a7c72a8e8711b638840d7895d027e207440395aa80032024028803f013a466c08c806b13162174311861d254e0164031806700ca03dc003803d0e921acc30b850b0a2a253c7738e3b1d3e39547438dc508ca236c4ac81e5049238843f68ed9035e075c3f087e312ba04fc40e8823114e20d43f788510926026c04c80012a0e162c474862903360f6c39d495d9c42188c30e92a71d0e0e3c5ae844f1d9d253e311806b0c3a4a9c04e88090a16145407b895d03ca253a4aec98b000e1d2435986bd0eae187c7228e431c4e393c24a824912b2191445687ed07ea3934672885f03ae106c9fc494f8c4601ac30e92a710ba0274404850b0a2a262c03280f7000e11cc4798959129e03b4190895d18522e3424a86452731257630e8bae92b3086419b80ec91e7001c30e861f1c5638b4479494f813a014401f919b044e057410f48f38c4e35fa42ec4cf1c1d20260f5806b013a014401f919b0c461874953811929ca202407b885d01e2142c28a88f280df01bc0a748f38232018c0a68067105e20a4450884511e606d4302823291e7001caae8e4e912f1194249485d8c4601ac30e92a7013a014401f919b1316019419088971062217442f8e452b56390a44bc11900c6053242ec06b066e0c8404e80c31316188c30e92a700ca20c444b885f11e6217474095ab1d2923ce74895ab1cfd21761ec8420901301ac4c5806300ca03dc7428e9d1ca609240ef880901e20c8442e814c9013052c0318067000e142c28a98571dca053c232806f905e2284249406b82062bcc660809d00d65394756406b82063304579805100de175407b806b03d6052c04e8227000e11cc3aa87410af62794ab0860516662afc290821f087e03c2037c1c7036a38544f28e4680d7014401f809d2336001c23987550e824e5409c94e70af5001e0038edf00de158477b400780d618140034441854e0aa415188091d49001e035895902e200e40038edf00de15842b4927509c636cc660949d088223cc4a78847109209746eb96111bc1253e0358edf00de15a42b08db3293a001c660895902e208e2479c4411dbe01bc2b0856924ea187c8af91130a4614842dd843a888301ac76f806f0ad215846d9949d000e33044ac817111e61104ab2806b1dbe01bc2b48561293a001c660895902e249d4271881f04ba05146ec838d296e374a220c06b1dbe01bc2b485611b6652740038cc112b205c493a84e3088123ce0358edf00de15a42b08db3293a001c660895902e249d427194cd0883379cab2825da442207c12e4047820608e2003cedf00de15a42648045022e383c0038e210882387402382a9053a385cab58e128883535476f806f0ad2001c6e4856124ea253c271806b0c3e457c17284410a1637bc0f393a4808f01ac0038edf00de15a40238e1702ee53546e480ff006e13247078e2112ba253c02784b7248d011e03594d51dbe01bc2b480071b9203fc01b84c90ac249d47078e21022e253c27180452f4e48146f78053008e015cad88e0b1c3a20340b593ca800f257476f806f099215842b4927529aa383c035861f000e03fc07d8de71b8e0b944c597a71bc237546b58dd90c8a374c1c68cb10a6a171c1f64007929e001c035817112ba57da220c95d1dbe01bc26485610ad249d4707861f22be444c67d85230a4216ec21d8e3a800f257476f806f0ac215a493a94d5129e187c5768ae9000e3784575915e800f2bb457488f300d605c44d68edf00de13242b0856924ea383c4a784e3008a2584ad880b90122001c0068b532ac611040298cfb233604b472744418c3e11041728df095db26b476f806f099215842b4927529aa383c4a784e300d601146f389612b6239547028051168a558c71d4ae9809e01ac0b880391dbe01bc2b0856924ea535408b894f09c6132402284b711e65c843fe8b53103e003405c8dcb1ad6014c6e992052bce3762479cedf00de535408b84c9008a0aa4151829d11e63764ab58dd491e73b7c03784c90ac215a493a8e0f129e138c03595b127da0b74479926f131637da4d6cedf00de13242b0856924ea5354707894f09c601ac70f8de51dea2bb40b880ff1dca013c25b89ad2b6202e49f68e03001a0b744c58b5311e649ba4d6cedf00de15842b494d500d6379407f8e1f02e225744a795f692bb535476f806f0ac215a493a84e300d625644d68de501fe2bb47728ae912ba394a576cedf00de1584a6a8de50ad249d44a784e30992187c8af82e519f6142c7018e3904024e92574c06b1dbe)) (q (ReplayFast.packedGroup 6 0x1db434d4965816a2592436c8f3011e554caaa886c92eb010402285b70ae9253e3b8979690db4ab453e897b0bf617f45268a4112ea28f44bd841d129e27644cc88d114da21b4a18494f8826253a4bad2ad14fa234453686fb0efe25ec53c8a9f14e61d7c4d68a0712ea276254fc041008a540a51eca07135b06948f64975883a0dec1fe9742929f0b2437694ea91e74ab4540805500a2014c479894f12ba10fc1a183b108aa088a4aec95d12ee17dc4ba495d8bf617f451e494f80ae015402987970b4e1d641dd843f125325fc2fe8a4491e7015c02a805100a61c64afe834d087e60dc4bf85fb149d22b608496e48fe7042c3f9489d897e5e2243cc0f1005600a405380a9229a5a6c2554859833e0e14b2747f3898214542a1473b8216130428a950b095518ae01b8049299d1256156844d0761066e0ef816b298904fe751822e8167156c2b5875a81330e347f9405d885a117200cce3d000e11cc3aa874100320174308813e80bb006402e80f7000e11cc3aa8741016644c4b0d80270a02066c0c68098862f111c112419b80ba30b4059c019033602cc18b80f7031a09142668aac862f02cc3a487410f5e02ccc34419b8fde4d0c02e80c38a0217a2059c0b30186006209fc6130ae5030e35e86ab08a2115418b40b38032062c02e80f7000e11cc3aa87412262586c0138501013305242bd40598132001a00cc00100ba02cc39d8e41023e00643aa8757026e03dc01391310f8a016472f80fd1bea066c72d80250186125472e8249000e04fc7358465018a138c031806700ca4fccbbd40c38002001c23988790185125626782b1229e18aa0cdc13f004e5394737830d1cc6070473587490eaa169c2c68b2c8187000402e87c500b2397c07e8df5004e539473780f7018a187406185db1ae61484ba593968187187459a4059804e53947378e41000e11cc35e87570c3a188c953885d018621e473183f303822c4200cc0011c82017401f80f70c3a188c0358df501fa025c72f92a710ba396c02c801900ae534c260819b29710166311861d254e001c239885d10f2390403592d30c3e0cc410d8bae8033001c0008e6b08ca39c402c8065007a39745e2824900321fc44578859092a033c13e473b80ba000400384730c3a187c311873b276a01ac02a80571bea03f472f92a710ba21e45e28a8a8e77001c02e88c7024e02662398741013102ce02e80f7016656fc9a1800708e61d543a088c70e76049c2bd473b8002187c9da806b00f2015402b8a9f1bea2f1407e8e0f1cbd02ce02e8001000e11cc30e86ab0c461d04059806b1bea03f472f92a710ba21e439d93432c3614043ea473b9c824b4c30e821d178502ce3aa805d004e1d5c09b94e5000239bc07b913126860094720800708e61d2430e87410ae6569439d80b323be494a059c0f700ba03142719131023e0004031806700ca001c2398e5b01660c1c72f80fd1bea04fc735846508ee227443c82b11cba09249f9473b8c3a3612059c4cd01ee44c401f80010d7a24a4731885d240a0dac0e08e711a9a2c02035c03f0c46188498e405d9bd6040402e806b2972534c0598ea91c6204047558589000e119407c8dfb0002397c07b87490d6618a48b881851c8e091408f81dd04221cec03740b39cd237ac07c80010166262c22a8df4816739a442e806b2972534c000806300ce019400380b308aa39b472e8bc51cd611942c484972b2e22b40099514816739a400084551c5101ae02e8deb020203e407b84cd0fe606340358dfb00a204fc059854711e620244c6807f003618ac0788e1101dd23ce3a487550b4e4f4a404c6b30d5660b439840b3800e01ac6f5810101f237ec09f8ea908ca38c4033850b0b1a124ca9388a909d602cc40f8ead276e159470a406b80d61fce0008e7480bb37ac08080f90002001c23986bb0d56187c02e87f30c26534c3068e291bea397c7358e6f10ba262c2c684eb178a142468147f38e921d543098df5027e169a02ec7490eaa16846f5810101f2000400384730eaa1d04a69880911e601743f98e2891e7001c30f8e6d1c023aac308885d131661547768e9b09d6340a404c00708e61aec35585090c2239d202ec601020203e4000806300ce001c4048df51cbe39ac42e898b08ca16245e2805d092d202600384730eaa1d043f9c6110ae51fbe00384732b911f8e2c3811f03ee48523f0c18504891cee3f68b2503ad18a6a79800680d71154734400180ce001c07f80fb00d600046e3885d1316379c6ea813f1bc2119432286291b961cec6e7811f03be1f8424b93e7297d1f8609f858d1bc11cee003813f1bc211948b88dc903d61634aca89028c5303fc000806b10ba379c07d8dc71316375409f8de10c8a1cec0288b450c511cee003861d0c3e010c3f08a888c53000407f806b01f6371c4c58dd510ba379c09f8de10c8a014400387490eaa1af43ab861d0c3e373c314804102fa1cec6ed83f319ca0f646ef82192a72167490381e505662efc3f0c6271ba51cee314804111b6000407f806b01f6371c4c58dd510ba379c09f8de10c8a001cc2e8dd30c4e11146e787490d661af43ab861d0c3e377c1fa81e319ca2efc07287ed24ae31ca314c0ff0002373c03580fb1b8e262c6ea885d1bce04fc6f0864500a203dc003861d0c3e18a4c2e8dd30c4e1cec54489592336377c0f1815d177d) (q (ReplayFast.packedGroup 6 0x254c4a188fd08360dec3f288650ed61ddc87a4933881e00fc0218f4300823f8400e801b036e06ac81c48fd99ee250cb88895e91db00fc02182e0806b01c401a89d907f210144a18071006a276420283f719ee2bbc03d803f0036010c47682db08464d64b24841f11fa0e3c8428f4308aa41840b89159108a20a4a609019073e41fc1948f95042603b247ec041007e010c7f082e91e3923b6020804307120e2c7f042db8082010c844838f1fd500d627382db006a2bb454a486586f64e4a01ac4e705b627d44998cf700e20b0c020803f006a010c12f914910ca2324877933b097623b48428fe11e86113c22284532112423cbf9906102e60aa420f978091db010c84642dba8e233dc38180710586253c273840f05b6278c479841b28620dec447939322d21de43bf832b151e2d4c544486199ee0b0c381893b139e218408742db95de007c00d807105ba1eec67b87030586103c16d87bf13b21b54021825f133a421474484d328fd218620d87e510c101c6273807128e200fc02188ed134d23ae36f876b21e501c627388eb134e1b8c47e8071155123f6273803f008624dc47e8a1a926f1de41fb8cf709ce4e4c1bd89f491d7104c36f83f719ee1c0c4c4840f131e106c163837b12124e4c44787790efe45a44d2928513411f26209967681330e2404c46ff8ed64d12353c3fd09d11666b0b974689d3106c65d44e789ce2bbc020804509d223ac353891921d616644d88a290bda2884a818a350ef21954b8a841b12e660e44fe45998dfe1d9427386cb19ee252c2cc8a0708061f222ccc4e9149a139c37f84e90d4e248446c86cb15de01f403d801d0036166412281a52fe62d0431397828dff010c8808a668d4f011402088eb09ce1a9c2ea92f92e6e1d7c37f8043146a440454748eb89d2139c38e807b010223aa353c4e909ce1c7403d80810d4e23ae27185488dff13a4a818a4c8d4f289427484e70dea1c7403d80410086011403f80812202151c526950315e61a743ae89d916021b2c02080430e3e401c84b88f7071e1fdcbfd44e989d21a9c2f08a248d4f13a44ba8a250a4228f2274c4e909ce1b2c35397370bba252a353c75f0eca29cc53389dd12c6252c2ea899908161f32274c9d912324484490886709ce2bbc4db8c43140e51544a597471331139e2738a6e89cb101c36b861904be13a487784e52632248443389af11d1139627284eb25421a9a274c4070dae235446f88c911d621ac48f82f109d24c62273caed15de26dc49b899914ce01f403d807f010260d4161870314821eec03e807b00fe020494c86ff1242496c51780b509ce43bca594a2fa53224844338a4105861b5c178825f13b126be27382f0926f1b8c52086d7198624dc4d78a5d07aa28bc9bf4a5d807e010c52e83f711d929764d789370e06330c3718a410dae1f148bd87790f0231cc0388a5c98e7010401f8043008a23f4a818a18935f1d943b38c72926f330c5208aef13561d9c37186d7007e010c47e836f145e26bc18c837b058224dc2ee973a998733dc20d8cc3140d33de57789b6998700fc02188fc99830b34a754cbb858e6012493c401124d29065378a410a6a2892520ca41144931ce57689e29887106c99c4c2d87961ed2614c16307612f264d3894f133d2f0e36f97a892c7010c0228962971b1e2c9e390e705221eac1db938b087e50125c4c0b51e852d762f189dc96a709dc92f4a6380965c82526ca4d0bda298a5a0c041007e01147fe8f5d036e41422bec2d323da0df446882910f2a58ac2be4b2584be3d0a580ca73008644042918b009623199c5444b0194de19b45334a418a46290257cc75f071e0e346f94af380fa010402280810aea508c2bd4aef80fa01ec03f808109592bb602180450eea1b743204aeb8c3248ca574c25f1e7d29b636587cc94af07dc7bc4a53a0ba0e3c8334a118eb215ea4f4c041008a26b639e874b0af5264e3ac857892c71db497f49579e2a3f3c0d88fc4920303acafe962a91ff0ba44c448f39422253c50d486d812603e49d197ac895b23cc0478aeb11e6023c574886d15da264c47f8a672ee212b44cc48ff887e010c0228775135a190414886b12c551a960758719087e0d241a186c305226092256c8f3011e21b45768ae9132614ac31288f3011e21b45768ae9132612b43ca93c70d3a0f2c87d44ad90da10fc57680eb11e6023c5748993047e088cba486d50a42289438c8021095a6094afe84d32c560d2413b83af073e0d3c87d86a510ca21ac472890111fe1e04536919f14dd23fe52d8a5714ba1bd46df46a5aaa655540d587d922de0fdc352894b0bba29e2352c6d512ae02d408782eb09e21a9412f88b313da27a44f788ff1b7d255ea59895b12be255c4b187692f95264e0758719087e00844c98291095a6094afe84d706920d9c2a4499d8c3223ac4309148932703ac21f802100864ab4b15834305821b0c16482d3069e60942cd93c72a8e1984ae689d914a62a7c4ce899294a74e1c5294ae990da2bb407588f3011e554caaa8ae92dbd2bb643688f3011e01045768aef02c65d845204aef95da23cc51e808e95db23cc0478aeba55a29f2520ca630be22902574d839035525ee02180450dce25ea556d3c705221eac1d8499d935217b44ce4a9fa6760fe4b8e4a3d949a17dc52049ad8042010c02298250a561abc4bdd6bd0c7a) (ReplayFast.packedGroup 6 0x102021c01b022e010689392050f5d00fe36e86852c15003e194940f001e036a01ac01b00a648a2010c1b72a3d007e01b80ff2a9d007643389210f99006e03e88f300e22bbc0208043003a00848fd807b003e00d400d89c5137e1b2c4a789c30ef6401c57c9096803f010c022863f28ba18f200dc07b003e01fc577807d004247ec149803f003501ee03e802123f60b6c00f804500fe020434b869b12761fb435496aa807f435419490a0806b01f401091fb003a0b6c3e4894f153a198c547401b8042006c03d8aef006a03c47d4801f00fe2bbc03e802123f60a4c00d807b006a03c4479804100863e5c7c98f7506460e3c1c68f9d1f4a113c7d04021885e01f200ec07d085e0b6c00e8943151a01f497882c1263e364200ec2db00e22a944a18a8d0da2007c00d801d006a00845248aef138201f403f80811296180497884ab0d2e2a6c01f8a5b019f1e3ca1a403f91e61d9c49b801b00f62bbc01a80f1008200fc021891d0922238c7b08fff1f5e42443fb838f01a2033c40787ce929f50dc03e494b85b600d403d80810a8d250e49b82db146601f403f808125e225ea49dc043008a01fc04089630dd21a6c31e493780f6020416d803509c6150a49ac3512c7124ce3b39736806b00d4c048a7c91fb1b2cb7447ed8f0a1fb2479c8f3006a50d44fc48f3806a1e444fc48eda862097c89090f489cf585c87b42dba88e01f601a8a7c80e301ec16d807111d62bbc03f876b21e61bb41bb84e71356262447988fc80e3139c0388917139e23b416d8773252a1f5c9a289d300fa2b7a476c2db008a4304021908d09ce01c44a7807f0102278c31394470d3a433a273c2db00e2253c577807b0036007c021804500fe020427388ed211a43043c89447085e1a748fd90bf0fda433c14987150c4e427407889bd06523e9a476c93309ce0b6c038894f15de01ec01f801b003e010c03f8081071e3d0c3c89447085e073c34e91fb0fda423c84b82930d521ae438a907f29d603c414e83771f2a4214193809311da513a499c4e705b601c44a78041007e010c022807f01023ff47f08f1d1fea0ba43c89447085e1a743f690070d521ae431394eb133d139e273807091fb0b6c01f804310c3429c7a582e921091f261608b1089cf10bc038876b129e01fc04091ff23f61a5c90b42db8826276494a894b129e299c01f80431332289412f8b8880e300d40389295147501c601a89f9129e2a5c01f804300fa2a9c03889a904be25947a1407d89c601f403d80810e3a152203ecb5d2892253c16d803500fe01f403d80811532254c94a8a2b0d3a2a345478aef137a00fc2738377133e4bc41a880b51512199c7a444e7806a01fc03e807b0102253c54c86ed268a104c39e94eb085e4d5a16dccf714e600d4a2482db154e1dcca99866d268a0fdc4fc971f13510b6e8b685e313d25f0a160c66d0cca2a6a04cc3ff04be5e4ca18407186de1f2201ac07105b61bfc04c89ef08261bb4a7582cd143200d41fd895e806b33dc03882db0dfe026420986ed29d60b3450c841b129e2a3c01a8d910d921ae41609677069e27bc381886512121ddc3bf888f262a2a7216dc09900e200d467b870309ce23f44d189a50d921dac16d8861081e263c20d82c70fca23d490b88ff8cc25e0a430c76b00f6020487986eb16ba152216dc8ff013223f44d28cf7006a2184479838905b523fe47e8041007e010c7f08f4311fe42340e7893491ff01c447e8933126923f667b803510c223cc03884e705861b5412f88ed11f923ce4f683511311218601a807100f62bbc03f8377008200fc02188f3131242147f38f4b05d2429c207893b10c207444e985e72e5d23ce03d803515de01fc1bb80990082010c47989a5210a3f9c1c683cb214523ce67b803500e2139c03d8aef00fe0ddc021916a89cf01ec577807f06ee253c020803f00862a344cf89e306a242147f38f4b126e0e3485390a308a2254c0e19064813301c404c840f09ce1bb466044e789ce01c404c840f00fe00d4040894f0f321a743bc8cf70e062bbc03d804306ee23cc47f899f13c6250c840840512a5250e04c807119ee1c0c3bc807f006a02044a787990d3a103c273807b15de0ddc47988ff13c6267c8538937808200fc174838f1e2523fe01f80430ec21b24336908328963d24852838911fd139e27388f3806a29ba273c071069e1f2467b83511331026603f8035010201c44a787990d3a1de467b84e70082010c4798099069e0d443e48bc9131e26243b0866d083621949c4838907163f7a479c779006a33dc50b89ed10ca0fec4ad409980e2253c3bc8cf709ce24dc209809911e6278c43283fb12a5026603f8035010201c44a787990d3a1de467b870300821d84364866d283a1c84a25841b11f2273c46480990c5924de01a8cf709ce2bbc03d807f06ee24dc5e497d9131d24de03f8035010201c44a787990d3a33dc273893711e6278c20d9704926f010c336941d2106106c12f89ce85b70f2c16d42e7836e40fa01ac03500e3139c53c4035806a01c467b84e7008200fc47682e705c63d5478e840f126e097c1c688f31e9a106c2218f58926f33dc01f801d003624ec4e7841b1eb210b44b681a3032a3cc2173c071006a23b467b82c3007e010c7a1908d05ce103c47e893b139e5fcc20d8447211d23f6021908d081e253c67b87031266)))) (q (q (ReplayFast.packedGroup 6 0x1454af248dd8ed649ac3d889bf08b519ee47586df0f0e19ec93f844f24d522ce0bd951a90f71534317487785565a62434c4132899210ec0088d701ce2a9a41fd3a7154d20f60a98737a21e55d2395d80114cd18e63b985788c63133ca0945c3899e15222aec7950e225a848d684a7267e0a3c158855d0c5e1d4453e84df0a3a133c08580a7011e27249f585c30dce1caa317d33f235a0ac414784a70f2a1c44b50859d2eb605840c18a5d16aa14722aec163234e29f42d340e5887e058c87382910e264d3c2528aa701ca5c1a00ec6d70816177400e90f689df02d44588867268e13ba282c23d0476023a1edc35123410e5e0a4802d04d90e56526847083b729c40ed840d0f8600f4003803b00720f2c3c5837d10de108ca4883b529323f742ae8fda83b729ac43483f7006e00ec01c862f14ee0f6c4a089cd14161d9c28292e11242247c491925b23ea21dc4208b89072a0e5c0ed8a0f06f21cdc1de8639255208a450a866112de10b49c586f32d15141636886cb141e589450a43db90d229dc1fb83db12721d9cb59863087b721a43178a7707ee00ec01c883d032a0f6c4eb8767303d0f6e01b803d00720de41bd83db12d60f2c3c5842d076a52647fc8f170a0a3fda41ec0370072076441f883d1086496c43b8925171218c44f0932d10f61cd43e796250d9627aa43dc03700725342317c8690bd218ba318c767197518be5358869128a22cc20a83f711ba21ec3178631146a2a8a46ec03b2c462374186909491bb00dc01d803d1e8218dc7ad48b39166589443d48b3806e00f431888b311b921ee4a8887b141d18c65c486d30c6227ca43dca9313c21d9cbf7887b1975251601d8039147225144e88c4d13f521a637f840f28ae0fdc5028949132e0b1401b803b007a288c87b8869116722cc277462f8c5e510c01b803d09dd2e2601d803d0da22e2251ad2411469353613489af0ae51e163b785c70f0a1ec2697c1110a8534b67918f670b123d8a681c09f034533ee26385428c5f1b243174cf78f160f2c3d887450f6a08fc9339801152d29c66608a7099871eac23044f3880613ca660c5c7264932fe20b83cb08b132ee01d803907fa5c6a639c9f91b2118be01d803d0cc618ba318c03b007a1da43184c4d8ece0decc0f4bc9919a476a5c4c7650c612d761c593fe90135d8c6bd401b8036202246dc01b11b52d5600d9206968b006c5a24b5380362d5237ec01b0df92d0e00d98609683006cc164b1180365682580c01b22192be600d97ea95e7006cbdf4aef8036568a576c01b2641120600d84809553006cb9c4aa780364e82552c01b23b914c600d8530953f006c91c4a9d8036484a54dc01b24092a6600d9540952f006c8934a95803651ea4f8c01b13e12a3e00d92f6951b006c88d4a8980364df253ec01b24d129e600d92ae94e7006c9314a6f803649124c0c01b130122e600d88b894cf006c9014a5d803646d252dc01b2345293600d91bc9493006c89f4a41803644e2019c01b0065023e00d808e87a3006c1e84a3d8f86069a4f3c16f13cd28ee7aa82e32119138605684e0946b1d948f545a580361692519c01b099a47e2517d26d03fe07b480b4a2b82da05324d1c6d91345097607f825c8337047c0cd4099858a0262272c7b909c928a607f9654944b1b24bca47e98daa1fa2510c7c325f90e6e267839a94370b1454f4a19889e32fa50bc17f3091281e3ef8b4293fb188cc0d49f98ece608a14bc29723e521d61fc887492b7042c4ad48978966225a4acc10912b122b619988ac8afb10dc2be49f5852e56aa2a9c5532e6127be2a9980e93db1bd462649e981f25eb22aac3810aa9278e104948093bb10ac1b18287068527661b7840d2c79274e3dc96a290e31eec43849cf8ed249da43ac76910e927163b3962893871de49c449c1807a545a2acc7430ab126fe00d84d10576487a4dec20102d2046c2c6896d29b526de4db9073040a3e424dbc1f103de3eaa4d8c40b080e2c22351c7f711160deca0c86a307b926be00d84890aa246f48d180bf0a1113ce0ca84f29357454c05949a98a9a16ec3e449a78bba4aaa4d2c17902ee1e8234cc4cb09121a624d1c2c508025fe494b49a1874a1d6a4cfc179036a1824118499d8cfe49f24ccd1a901e603bc2a38541014e1c34af0498f96862ee24c4c01b2afd25ee2c68ef286b300dc1ac497583be053a4b9cf4d1ed61e6c7b3496d9032228406b80110925259623284b308f5258e01b80f90fe9257eace94e50ae9256e28a80ee92a70534b3f8420929f586c062830b2a75252e3ca87970e961cf488984af098615ca4a1c54d0f12497249dc087010a1a6a3d6c01b0e961eb4aeb82bd25e524de1d8932f076910f60758719087a4b6a479c01b0e321e4c253865f2f22469c14691b524d2057c2d3480f8ef21dfc6c547ed8bee17f45d047c98ede15da115c0ff04551a1601c80371e2118fe1e194ff02a50e4e3c4876f30610bb636782c306a20bb206ec3f9058a0dec12f87690daa248448f891924b6219c43b912121de0bb4beb82f107260e541f184bb054a06dc0b980dc89233fd40e18f5485b700ac01781aa8583042c9e040db8dde0b3c05f831881a30714a78408180764d7200fc1b1003d01fe0b7814e80fb1dac33086630f5a1e1c672407b886e1c34038c2d30689011637683150636093413840418036) (q (ReplayFast.packedGroup 6 0x52140d7936920bd11d62df876b253a11d4645491daa6625c43b59103266a159487986a922524a74958891d195925c63b589710dfe4a74b2685bf22522754a9989ce93ab1dac94e85bf08eb54cc23a49cf982235cc599809904be101405a8ce11e7e45d47a7497192e24cd42f685bf0ed64a743008475225243cc37f85bb1aa22cb460580992682166a476c37b07f223b24c8c601140d25c648b876b266a43cc35481a70b764ac491e892911bb1e2c1e5842d11b9259e084845c928b14b4293808e92531abc354805100ae147248ec9092a0622744a14909994217b464b48e3adb62eb246fcabf0bfa2c823d1c76b22064cd4307930e8b7f1dac2df921685d30ba43138c128b7f32fc3b590f30d52105c89481db057616fc34b87872d421e8a2dfccbf082e1bfc0ed85bf10e3021c046837683531e240d4486d835651f2435c86b0bea17bc6ad486b977217b45d047e983fa1e9e101900e8ed30ba443645bfa252076c3b593350f160f2c90b92d711ba014c55643dd8b7e0f740ed86ff0ed61e2c1e592170cc2093c3b486d50d9e34623b4cd0b1a0e1b4e16283f90f32097c50d90f526761fa44e783572242237c0b983e310d60f0c178887f103e4eba2dfc3dd03b61bfc3b586d30ed20fdc2078cd30f160f2c90b86612e3e16fa3b4c475082e28e44ff878b0f451b4e3698a3918791b4e3b486d28f470f2c46e4769881e333a369c47507ba105c37f876b21e644a435486b10cf628e4668825f211a1014585467ba92209d41b1834488eb1bfc0ed84751256222c33d943117fe2644497925b0ed61e2c1e592170cc21b4c60986c90ed218b43d188dd085a2dac9828ad28f471dac90b933509a20f2c37f81db28620dec1fb978b179e10ac55694991ff60e3485c46d387961e2c37f824e8cf71bfc33d8a3917d119ee23a892f24b61bfc3b5878b0796485c51c8661267616fe668824f8c3a093a23ac5bf08ea459c68846198cc64a22127d2df0dca1dac3df87b124d6155c2b087a72d56093c32045bf87ba16fc0ed876b1a1650c489083f906f61b3c8c491af0eee342496283cb128a341a2dfca39199d11d60ed853e87c3158499a43dd8dfe2fe20edd3351786372c5a081db01ee31320edc8eb1252111c2228dbf0f46285431286ff28821a3c33d8bc31b0a372c1e58b411b421ef43cc85d503b60fdc3b587bf0da6238c16283e11426155c2578c930b7e223c1ee83790eb6001c4b889b52c3611d48859163184916fe36a861909aa21c4b4397d3198a44ac61b43e191c636841628dbf0cc22d046e5867b190e323c1f0888f23ea247464485bf288e32342f88c9087c3372c4ea88eb15ee36846c283f707c206545c248e38dfe0f2c5a08bdb2892284c5f085eb17b91b4e6df8a150dfe198433d8d851b960f2c5a08da12512259c4718a131212223c56a86d3180e32ec26a8c150f7a2474b4382c717a12b565fa8bfd123a2fda4b3c88b121323ac1fb8da11b0a24246df8661142a4a2449486ff07962d04a248a1312ce2b6c56b85eb15a9259e9828bd308622dba494cdcb1682532c6df87a30d1e0f2c5a0876b08be0d9c1ba89292cbe5b544b38a6692530f2c22f91ff06ea36fc3488661168228546d08d850dfe24a46e24b99973a17d42f885ed173124a62df898112525742626c60d0f192d063b592170a5e31342e689db168131363308a151b4236149448dd2970b31345c24dd38dfe17344cd8b409b97179c5e14dc5adae3714503ca070bea2e6a6e3d5532aaa06aa6e2cc1d251232b2534d23b247a35f250ad625142a511c6c34a159786512450a85e71a0d285633d8d851b421bfc6098a691afe328c30d86fb2862223cb938d330a524e1c6a8852f142931362168c4c9b7f1dac90b4cbb8d2232ec99a4db3867a46a43624cbb885632ea6d0c8eb081e511c67688eb081e5124995859a9b0b19ec3b58417266a1e2c1e59217120a134465d893700a6259c5a08a67246d30c6618841f170532ee26883cb24f2045454e818d076201545a04c7587f62192556c3b1155a0ac434b4c4d8f160f2c96b876b242e4cd433d8905184649e4933893706ea055c0204c23847608f45a04bf3a11642d41c68fec9713537c10d4a958c26090c120853b15292d2e163841b07c12a8e3ad857308e6001a46acda10cc2245c37f8cf318460b141bd83f90daa097c99d87e911aa237c890886b07c60bc40db8b4a9527198c99d45838efa239446693330c8e160c3ce4a35880a2fca48bc917146a32b253bc1c51e7929c61c2819f07dd28d6952840f146a29c246ec8dd08b129c6a2a8917081e29dc6c38d99167e101453894711b2929de48b8c1c94e319b4b8f966a94d70b0ca0f4a39881e28d63b5934121e5288e37586ed2c363d5250ac3d114250d3638982d3086e0a448f6857d2cba02941a64017802e09fa507c08b260d282e366978c8d87609421f86c314ba0a2cb154a0586f62baa395c72b24cd27ee2f68d7a92930a444a449f386f632824f5d7750aed278637d86f518e9065e04a81bd032d275e0d8819a93a3046ca7842fd82220bf4a9d95a8939b00dc08091e2932f012cafc84b52575202668284e31666177440446a387fa1a8a4b7c61d0eda1d6a4b5c6e92c15254607c969513d125263889381094603ac21f834d05aa0b44553803302ba5a3a4a2c7870cee1db43d749418982) (ReplayFast.packedGroup 6 0x383e1da8aa708fe2842706c77527ed0c4618895ae9c171abcb4f4b6996d20ff45b94c25871630921cac3950065294e5298fcb1f9a0e247e74e099a3a36e68ad806c98071b2c3678c029b631b2ca338e029b5736c46dc8daa9c071d9cbfd488182ee220211ac0290469380604682749bf313448f04df7807200f401b8f189bc756244088df6978f378c7dc816d1f99002e275800a978309744234bbf978e2f043338bbe978f19b45e34a118e8a28426ebc253006528a634d8693056e5afa452c1711bad189e0b596f9045d11f60f58a28817b12ec313847d0179002e0058df91149035604981e722b203544238351296937ee0248df4914b00f4400880d09d6554400888a49beb024c01b88011bea20341a880b69bf320349fa4df78c461d6a6fac96310264dca6f9c055055a023a529ca5307160e3482f4df19f3e40fc0f9901a88fb11f44064defaaea4e0c7934de783ce348244dca2f1f5641cc0f3902288fb226c23e4cf599ea35e26f2c5b9011d378e0b9817102d240426f0ceb71d661d6a430cf911e7a024c430499b80a2266a6efc1f730c5376e52e91229bab37547c580f91e653766526857b026e2c2a6ebc17702d63eea67ac6672dd5268e365872511ee222c3fb92992ff6304c3af89a319e9375607f80fb1e09374e26885d29b971b2c3af918c90c33cf47ea8861202d37162658467113a19dc2554dbfa5321d949c243c5854a0f126d0c7132d410f160b993fb07890d1e16a9293068d361627e94e89a47015c25f808e9a3b05c41174c278cda198c61340bd85c602f2683c6251139334e07e81011e0133469d19574998b046c0a84cbfa5d612a465dc46f0af5279e02589e6996f40a40f38fb69923035c4098e82991f401c5f4902892ab013c4aa4c8982162bda643c1fb012e0662626c323064e3dba623c32701a930f60888548986f4f6ca5584cd0af130960b993fd02892ffe92c836700bd2ff6467931a97eb17b459f4909921232b25f4c5d30afe2f6e4818bd3a6ca4eda5e8c4c30b2a2f3e0c185d297871d4c3a383b4973b3ce40de902e818f0c0c0634299a1360a648514b8d87160e3c84340d5845e48b406a4b8582d25464a604b71a62e00ca5b5cac9016a2dc2487c9570392243a2d1c7930b452d56a4584272c752d4e873963525d600c4b284b41837206f47884957a3a2255a4d0c5911341295e0d881af1e3926f628689bc947728ec0fd8a5694773df4100900890c35f0405b42e190c20b8451d42e785ce3d2a585c47f00652bde2638548849f173c1274ad7a0f6075479e4ad5a0f606ec7ea4ad396a62882556c6151473062c08a898894370b245034a158cce160a503c61d0dd21b124ffd6e31511249e162892693d7248492d80dd267523562a685b90af123160288b54918305b408d838b028511de2ef88c51182226c41a847700220662402c24d04d90d26013815d01d902ae05280ab06911f2625e81790c0e15c23d1c4fd0222131c0c2959d2c36538c047802b04d652ba37fc111098e560a369c17924551a5e0858051031e2622318c1170e5e133c2a14619825a591a2acc11b2a850f863dc880487bb0224b99424f8ba229e4bb4407da52a01f495185e30b8e18c41f085590f6a1f240c3802f295d01f603e97b103b75ef4471407d83b61bfc3b587bf085a4cd43c583cb242e16fc2e685cb07c2093c30c86d30dfe01f494a878b07961dac90b824f0cc24cd42e585cd085a16fc20781db0f7e1f4c2ab87a306f24c7c34b83b107ba29e4933820d06850f76bd8807d07ee076c37f88d507ba242246acd23188e3014648971f1a391a5e1c0875705620e9c34b864f2e4611d23d1c3cb0f161e8a369c3cb0f164cd40ed876b0f7e27ac2ab86d30f472234a2d875a8da701f43c5876b242e1e8c37f83cb049e198421697b1081e076c1bc931f11aa32b446e8d5b1b0e1b6cc1086d31b2927ae3c5876b242e0f8437f83cb049e4cd42e585cd085a16fc0ed87bf0c331f5435591612a9215ec3ac888d05621a5c0478b8d0c311e8e1e5878b2f621bfc12787a313af1f7c4eac8dd18211e8e3b592170cc21e2cbd881db0db62754484981d0f464e1c6a849d5af6201f4207859a939f022c0a489ea91bb30742f68c0a91ab235465b46318ed6178c2e3943e87c34a540ed876b11ba50e42ac802f07960f842f185c721f615dc3c3888702910f8694a88dd099611a444e81db0c621aa41f097a8832308ec0c8499b8212023a4b8cfd51f923c744eb8fc0923b4e9c0d548ed975a33840ca8b3291c721ac4718d7c91bb0f8496f46378c6e51023d1c37b0da51866af592368b7f014c02a83b088eb51f4112821f020e023a1c2c0550562023a03ec76b225243cc23a89cf0f4601f459a8405016a288a03ec7a3139e11d448e85bf0ed643cc3589129253a440c0ed86ff0c3202641c2807d19cd0e16a0083f304e61d341c289710d8f1594a1e46198f46273c2df876b21e61b1c0ed8b390c3228e458646198c3223b43c38b368f471bfc4cd876b21e61aa49588c1d0f4630442fa88dd16dd1e8e3d186ff0ed643cc35492b1183a2dbc2fd97c9181501f6202825f225201f48679441211901f63b590f30d5244a494e91030cc201f4331856519ca25c43c3914b0cb51e8e21687a2939f1bfc5ef84750ed643cc57d80b5147231ec1ff8a2292e3101412f8fd7206a))) (q (ReplayFast.packedGroup 6 0xafc38e854d0ad615a471684fb135a01447dd89ef01ce2c025a5d07d1e36181487249ad8bfe26b4223911c935b0afc2b484fb0bfe38b42b5821d0b2e385a27dc6ad0d7e142215fc5ff0e3a4994223823d057d0c5e0b185ff062e499215fc0590b7616e42de854d112a15247b0947d011e447428a820d01ce54b4bad873d0e8e1d344d686931bb213eca948251049a0afa452cb4d191d225626681150a8d17fe2ff8209042e117a445c73d2d9d1cde1c283448bff16f489e85ff277e3ee439b85ff0b721c7461e871d09ae0444a558f33135a144c7df952c8e6f1c742dc93d90bff17fc3df8773252a4b7c3ea86a90d561abc445851d0e6d222e2a68593113a385c2bd47378bfe4a5438e853e8bff16f489e85bb1f8a142c2dc85bd0a9a077438e857f0bfe081cbad87370bae3d843498e33200e3dac0e88c8e8bff16ec7e281631db2334c285819303ba15fc11188a50e6e3e5c1f2822f108a22543028d790bfe105c32a892b111610c41fb8c5d169633827e3c2db09553f162dc871d1f8a08f42a34fc59f7e3f0e21682228e6f3da48028fb5204e1cdc4814fbf842a117a06ad07b01aa42c27ddc10b30953ee6105917c9f6710340d54faf8e8a45f27d4c7c326453c7e78f81d11f713db63e183e70dfa1d6a780cf0103a23db2705c6ef1c1614227d0cfa112053e964818829108a34727d0c82b105e488440c96d106a227a27cecb33164217c459f4c478126311a7c5c1031f153e5e7ea8f911e7a4eec80b4f93a74a3eda7c5c2a511013d161928f449efb1dbc3d74f79a00a41ec56a8e0920b13cce02c8f330e7e234a7bac7490e8e3dce74291309edf454c90b838527153ce61d88385242d234e02c94ab1e7215ec3a88e848c5b234c3164f618eea505a7adcb3f164217dc5964cbd9aa24e1c6c34b5196a232f27abd39729da5584a9784d72e813d3e6cc8d390bee355a7a4c6a90d620d127a0caa72d6d09ae1358e0c9cf72ccc71ccbf51659255e7a089571c723f4c0d98fc69c7338e40e08fc292af3d0473d81c512ad3d067a08fcf1c723fc27a0ce7b20da06bc8244f3fa2324bd41fa4f0781f603fc7834f3bac022f1a79cc0590a0613f4898857b0ea254ea129c05504a62c2a799ce852cc925ae135896a9baf015ca9f84a31bad3cb68a983b49d573aac81981f7202d3ca608592d89d5707947554f27acd241ec7b481b120b13c6e83e90b32052416c86f810312f532f665e8d1a9e33049c0d54f1789a2596c3494f1589a24762789c1ef03d63dea720ce4120c93a6e3a283b69d333a6474d8fd49d33071c74c464184d21902788c5632d013c2e67883fb19693c169d6821c9ddb1acc9e185630d6d3b7e07f80b89db360f4b654ed5896e2732767d01704023e42766cf9f040a42a2613cc271825396e2668e5a892312448374e6ba506295e52b8e6b1f913afe79181c31f813756150829b20fd334e6698dd49d7b07240e28f1c9d73183429f40d581aa409a757c17102d63f02756c4bb096e435a755c1eb201d3aa682c9005036e3da2753c8050d893a8e1148ea31ed532de65b907c9d47070c8034e9b839a3fd274cc1d320dd3a5e07d80ff1e1938863748e209d2b070c7a54e91813e0f9c0d14e8d977e439482d81b520f939ee0e98e39037640aa56ace7b15aa40140da8fc89d0f06bc0e2904a9d0b1bbc17f86c49d072e2c5b3840117053a0677b8e75036a395a669c10319a539fe1708ab09cf72b540d781c720b12b5656a903292e325c473792809cf306dc0dc8f549ce31bbc18d4e339c662d32737c971035e39ae0e18f3092c33dac803907d12c2416a35bc6a90d6d399e1c283b09cc72e4c2ee8bb69cc3389c56b906e96c3389c5b0906c83d307a4819901703ea41ca72fc56b1c2d07a672f904f03d2403a72fc1e325cd397603c80750ba504de3a68136922320244884e5b941e174a72ac0c5062654ea06ac16b1ed203547da4e5385f64bba726ca6f082928ee183966c83bf28ec0ef8f8903ce403a478d2ad11e1391e26685489c8b479c0cc4e43856e4bba0efc1e103be3dea488c91120f539067f381af207d175e40485d69c73071c0e681b51f892b263368ac89c570524aa48027226238b2713ce271c563d4c0d890489c6b07040ea8f249c4f06cc0e68e269c6733d42ed8daa9c63069c4874e139c263dca716c6ab0d761422585ca5b16160e525b8d48b14e22dc22ebc5d716652d06a4892ef0765255e0dc903086130c24943491192223f1c0d88f1a921f243c4ab8b412d823f0a6e8c08d27c9373e0bb89c0919f36ac67a86cb119e1f326a3cd471ba237269388dc9035e373a114c229177d38ae0e581b51e51389e0e48f2c90135d8c4044b619e7606f48184b159e42070c7df42af855e4562587cafd16920ff45874b0596c22c541fe8b049c4300a4138431d8d561af418e4e1f9be60ec270ec6ab0d7a0c6a67cc6af19f1345e35496f6978f38745e38d171e2207547e94e1d9c3a07240e281cd1e353876b3a81c703963c5268bc1d32ce23cea5e3cf352ce23f3a5a8c66d0cce345a5a6c71d169922964528bc6969b2d345a8430f898612ba17dc2fb061d08a61148cf49c3713242454e19835e382270bc1892581385604f953c9c27070c0e38f0a921b093413943478d922432077c61f010a0ac407780f30e260d1a486c761121a518a708c6f530d9) (q (ReplayFast.packedGroup 6 0x202c5e8870f0a211fae7e587ea8e1f165c78d8fdc8a234aa427185a9045214443878a571575202e38e84cd003e16ec9ed856509c615845a58cd30afe077c405422984522582405c4791e22202a65bc3f70b52142c99f82291d5a258465b859711a508a61148b4c96974aa4271871d0afe3eec28a933f10363a8c5a54f798b26144cb61447988f2405a788ca5708f249ea756c68520f937de2ac8df5905221148e94da58ac63ea4788496d920625b44174a6388a21eba288d0771f221434288481b8e3a3eec285851086af070c8e99777108e0d5c92647fd8ffe1ff47a590ad2156206c7cf47ff9ed6437c86d881b1f6d1ff66fb8ead054e1ff43ff81711e3a3ff47bb881b912e024c40d80d68fff016c400912d0fea205c45380d7112e3eb23fec05b20023d8c3318fb102e237d2342cf6b200e5e647db40479d5a0a9c081804f1bee555c3fa87fd10922034453889f0d0a3d747fe81c3008e02e42f9912c8d0b11949e784968cc740040e18f6288f31a140258f3d1faa41f4832907502d2240c153810128f102060b5804b1fce3d2c85990ab120603fc0e184bb105e02045319085053a457484c427d820605ac271871d27b609f47b5900703863de213ec10302d6012c38e93db09f237dc27182a71b4a3e5c78e8ffd09761ffc3fe87f510be488444f8829029e003400980150176547423c82dd06a23f84331914b04fa3f927cbc16b0096240c0e1882f2b5a3d726d2c10302d61c749ed84e309f236947bc8f1c9b4b0a9c081816b1206298c41484bb108a45647ae480b9b4a202c0b58f79845e3c4e422884710524884aa5814e9d9f391c085821c9d2305ac117480ba01e3abc4054da59e463694798480b901608aa6d2c16b023e25d609f814e857f047c4ba40d59b5233c465a94a31b49007e00f800708e60afc38e84cd0b7603542ff8e2d2bd13a36003847327b238b429f40d58e3a3bdc73a96850c0a10ea00fc2bf309e035400f84d10b761c7408894ab27b230f42818fd31d0b13442de87751fad397e7898ece89f7153498184fb08be1e4c9e644fba606234c22f87752789035600f85bb057e1c747e9854d0eea03542cb88d329324b7c7b08e470bae03dc7428f7881ab1c7415f85bb003e16f42a68fd301aa44f47938eab157d035696f8f6101a9007e15f801f09f617fe08697fc89f716ec2ff801f057e2f442dc871d07ee15fc7cb94ab27b230f4285933f09c64aa42888fdf09f63c6c74293d51c664a3a470c8e108bd17fe00f854d0b7216ec15f871d02224f6461e85ff267e4aa472f96651d224c0c99b81a69cbf077c7468abe9b7f3be47198efc978339640fe8eda89f72ebc5df90df2a4e36fc5db401f803e16f415f84fb2522526476c44fb8b7a0afc94882bf09f62d2e38e8fbb25362b265cf8abe89f7007c2dd82bf09f64c0c4d0c9b7157d13ee38e8bd11f9e165c55f8f1b136e2f04c1389a10bae1d143ba8eed0cb22d3200fc01f0b7a0afc948401f8b7a16e42dd82bf0e3a3e5c00f81a726060fa422f913d1db203549548ac9136e042c96c8a492cc5007e38e8f970b760afc7f5856909f64364872907b204e42c47b4905909760a9c00f44fb8ad216ec2eb92a909f6397c2c987931c663c9c5a54feb8b7a16e456a8eab01aa4aa45644f978a9a4b7c94a87731f9e22742c98f970af53f7e09693629fbb26844db4fcfa52a1dcc29f8fcf1c8d3f6e9db881d198b20a46624fd79e2e0e148d64ac995862b2464740d5899a1c7461e8e471db2042c2eb80d49fa71a4c99e93d1056246b27e7c7d5021655e27e6caa707693f2e3c787c113412e7e59985f5167d08a611488ce931f263cb6b8991173d368e07d8da2968708445a14dbf8da236fa056c0ad03550f6e36783da92eb05ac4ba49638092258a12ec1c304b912561e38494835b084c0d64fc582d2500a748c1331d2133160b48cc4968b0ad4136496b8d1a25aa2a9c0511689137626e8552808713340214fb98a9e58627d9c41d25693e4e01c9300954b10fc552435981fe0d627bac6f3305d2aa63c98aa895772b3455d85f115813dce85481fd207d3c6e73b81e51cb13a1683d81e520b12f067da907b03c24162479c3e508bd234e7d481a68d2f5b5c4c897e0862f54ec7b942bf857e0c5c22894992276110c10f4317857e114418b4511a0ee549c83a4317857e0c5c38e80590b7615340ee86971f76144408585171c8e4cfc2718f610d5e54bc469873f1d091abe76c8b4d1ed641f48038bc123a50c5e15f84510e3a0afc3578317088608841119665013e04b47d946af80b216ec2dc854d25964f147b085490a7e01cc479855c862f1c7415f86af1db2077478d85d701aa0e7418b4f1b8a9a16ec76c81dd09c63d8462393e11f39311e285933f169a3e4c7b546af8a9a4a5496f87730faa14fc2bd86a90d5e227428e46bf8446597c0968032862f334c8698f69200a41ec85883171f69035666980d4862f05c462342bf8e3a1afc2a685b9057e043418b820d0bff558404e84f727b2145c28a8f750b4d0afe15f86bf0bfe3c6a7cbc7bf2e12385a78dc5b90a9a1c740888c3d09ee4f6478d809d0a2e14547ba85a71e67086422f4f1ba93208726ecd29513df104c06549ad885a088235fc2bf0bfe1c7426689ad2bd2391c29f8073021608742cb81250b2a29cc2b58e170d6b1ad435f851c935b) (ReplayFast.packedGroup 6 0x1cde1648a910e1a1cda41fc6d9058a1a82405c70b0a39200e0b187eb850e0ec2378c42d078e117a357c5f517650a3e147803286e316fc533436b86d60dc4047469d907e0ed2342c5db2625198e11183e50439197638680df265118f6297808e86b70c9c1ad462f81aa31ba29fd3691ed102f612c960a80832dd4545401f803e010430e861f0e3a0fdc227845324125a1405e97091c663bda05ec5d50e3a187c9048f150b5213349ed93df0aca4a5430e861f0a7e200c05e45119d7e405a1abc6cb09d109562dc85bd2aa508a607d819a835b1b2caec8a6c808316f400f84cd0082111422781171c3d010600f871d099a4f7c94a801f0306014c51985970b2a197454b84cd0b2208a4bd5871d0ce64a6c22993df09c6010412a8ed90b763d845cf86ae8083007c0c1805314660acc2cb85950cba2a5c2668a6f04521644bd581930e3a19cc22993df09ae142c2718117069e0fdc2d485d509fe13e42b2863d008202f42b18fa911a606b40ee851d0d0a1bc44d18daa8083060c6f980530b2e11142278041045b1d141d94229845a08a438e801f099a19cc22284530a2206241ab4511803e133411681171be6007c227844507610d5e94d8ad5043e2b22116c2290e3a16547e7822c84ab165c2b58e170b764aa46df422d803e060c02984cd14de08a4222871d0ce64f7c08b8415045a0df479f422d8f86165c116837d278508b626b85090d62465a114c71d003e13349ef85e70e3a007c26693df09f213fc9ed85d50ce6111422984e3022e0fdc2d485630b7615342de85651be63f5c4b091ad2552233c67a8229169a08b411080eb2e5639bc39d8abb0b2e057c12a875a810307ec7c64047843229ca00fc081008e4d0c38e8511099a007c9ed861d0c3e188c03e82731df6619c6134047803e02043a48511099a159438e93db000e187430f87410baa0fdc2d4862f008e3bec6f5844109760d5c4678a631ce90d5e71e93f11c45011e38e84cd27b6001c01e85610d661aec2bf97ed0aa6504c28e84e3112a3acc77d8deb1cea388c774805b097605c402383568c5f1c7404084cd003e4f6c30e861f0baa0fdc2d485bb0aca14fc6e488cf2d0914fe30e861f0e3a2d34b4245118e3a007c04085610e821aac30f85bb1e2d02461c6908481030244c27808109a202440c6823d070a111c2288c2889f731dc19183271f3111e610182051ef50b9e851901b170a3f9a13ecffb1eb206dc82741f385ce3f9a05dc0bb03e607d40fc8f7a83e73e240ff900e81773eac81181f3209d024600f871d0102024426893da812311e4040871d09f6024404084d1003e16ec2b085630e3a02ec51485e88177024400f854d0b76020438e879302c617a42b0856309a2295c34e93c5085a0a241d840918e3a020423c801f0ac213ec2dd85630c5e1e4c0b1854d1f520b6c2f381dd0c86138c2de84d10aca15fc7e9880b0a221894669984b00e61fac221921d082a0b7429f827d1d5e198c75f80bb012200340088b012b2e12cc77040bb8cc63afc0a9882b2442227c05d89651eb914fe4308eaf0a7d1fae38e808108f2499427d44798e3a0204268801f27b611e2317c6930dce3c5a23cc4790e3a16ec0408fd3003e15842a6856309a218bc2a4893b0f26295c2f4462f9fa615842de856309a21594373880b1e2e144466992f112e23e7223cc71d0b7602042a6801f114a134423c85491d7218bc49d44798b2e158c3f5871d1fa615842de86e7101611e42928e84957737b472c8e771e36389407f81b71c11295e3df87d308265b843ad421b885a086a452c1632fed206e0c792649017158c2b08fd309fe521c46247ff8216391a3fec4650966125a12ac4f509f23eeca94847101ce0954019453f8a7e08ba387ce951fcd14fe42288471052488429f95b11e263dea29fcf1d12063c8a288d1ad0a4a0e1223cc70f131d09f68328fd51e7a405c7d08f908103007c2ea871d07ee16a42bf85bb099a15342de85610102089c44a95e92522142c99f84e309fe4aa42f38447119e3bf486d952721be16542c985130a2a0894af78da48103007c2dd851101021c7440585e90fa61efc29f933f0a16391c08580f7010a07742b0854d0ac613342b293db0afe09f42cb8bd11bc657f43fe87ff307e0c64613427d803e1444040871d0bd21f4c3df853f0a16391c08580f703ba15842b184cd0aca4f6c2bf8ecf04460f947bc87fd08f102f6467907c810314440ee801f0ac216f42a685630b7613342b2871d27b60fdc2bf84e32552179c13e854727a203dc40d879302c611e40408f232052406c8128e3f1d7e02f46f1901881031c7426693db0101206e00f85bb0b7a158428892a903ba15fc0b184cd0aca1c749ed88a508f109f627181dd099a159438e93db0baa16a42bf850b267e206c6698c471d5a233c3fe859504f9206e27181dd099a159438e93db0a2a206c52b8213114b229413ecebf010309f40404a5792c2295c5a64511803e158c2dd84cd0e3a4f6c2888e470a7e03dc085850b267e202c55d8b4b260626da5a5c70f1d552aee00f85610b7a15945df857f20fa1ffc7518595191d202e2b092b90bd1144600f85610a9a158c2dd84cd0aca1c749ed85d509c64aa42f38b4b196e1444469878f0b2e397c4c74511803e17542dd871d099a4f6c2b285630a9a138c95485e70ac22d2c65b83f70afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2254892880a912b1bf406a89051cba0d2c2bd81a1033e0fdc2138bff16aa116c22e8ad70066293454d85e909b2261a37ec6fd01aa24142bd8dd1084e22541108d9f8306231237ec57b120a397437e80d51af20d2c7128d7b0ebe5fec48f88cd17fe367c6d3d7d11db1367e2d485e90ac6155c2b284911f521ddc3ce94630cc24aa465e4bffa8aa56fa2bdcb0f120a03545ff857b1a2b5f4456a457b81aa24145ff97d1099a3b640e285d30af64efc7374bff81aa241453485650baa13349ed85d30306063c5ff84312df52ffe6bd8e2517fe317420b86f908be0d3c0d64cf5873e0d0a677d75714ef073c53b4bff885a460a1b5c52f0e161b8c5ff836b282a5cf266ccff520de06bc8254cb38f021dfc6af4c8d95064192636c6f526a521b6636886d1a2931b67018a6d0bba3232610cf55184243321b5cbff06d6148cb364bff8a46538a585c70f20c9071674c81c5219924162168904951f412c8378e87036a3fd42b290cc8af736fc28094ab1c2a15ea482c5cd24c20354482965f152d26662e685cb14f124161e580d508bd1a76b2f869c8f0735846d38d8919de31b4659878310c90356aa683cb01a921b6bf78cb281ab10b4aa684cd0ede04540c68cf501a91ad65ff83852db9035606a954d099a1dbc08a818d28fa241404740d5aa9a133403e931f022a0634af4854701aa114c6f9886d0d6a29c4a45843d0342266402b8a9714de4aa4405893493332994585486d9332008c012886c93332a5c93040d581aa1ad466c954c926b389462e89d5121232f449a886712423a5235ad54d28fa268c54740d5899a0454aa6876f031a33d406a42859c4a31741a889d481ab133408a95e92a9a06346cf84cd0a8e135ca3e808f044a27741d3931f1cf6389462e82850f161dbc03e84cd1efa3c2c341888d0ea60352142c6b50f1611643b7807d1efa502415b8285133210526cfc4cd031a0454aa6876f1b3d0e9e35994d30a390c96144953e81ab1be4889928b22a60e9c5088b0f01aa17549ed83250359367e1068f3899eb55dc79c4cd9aaee387a625c5f719b213a4625439594ba0e52283cd7919ea367a18bc3171caa032a18bc507062d32eebe3911319753c2e96a83851ef93c0e81581f7202507860f093a49dfb0a6c15290989d9f3a5c07c8f909d7f0dbcb9e4eb3976e2e3c1fe8b86951f1dbc884837d151d0bce26282f307092a3e54783f49a475e848df42b5856a0ec2551c7410eae1d54551426b913a09ac6914eaf8116020c2a34af78ede2bda756c7bf19f2345c9a193271391286e50d82c929351a263a087490f651a1e3448687011d3a6e8d4872d0e525772741c607206537268d5915c99a32924ada47db8fb63a0a57bc5c315ee506a65ac575098e4c3261cc5230e1655bca574be18f163a6c3d844cb89960e125b4c16f02ea3ef25a4c95b0056567a56dc3672bfd29ce08b872f0b8526b608e95b92d2507e68198f9103f241ca3edcb6907f2101c5c846578126334210cca570432195c65e944d0fb634144ea8e7b2c3626b45aa827315d224224d6ce7b289a1f6cb0d8bc7027234144ea80b50cae32f451483ff14e63cd40da88751211086610c8a5726b239ec6bd89ad28aa275420590cc935b086447185d7084e06846e48c3908b5202e5a48be115b511a616696f486af11a4405421994ae3ab44718a69145235ec73d8403135a03ac62e83572192353c6be85870836407c10c90bc86af28a473d8d7b08060d5c65a4ead9212295c5148e7b1af6100c0c9837b0ece3ab441f89d49d5b295c5148e7b1af6100c0d3835721993896c0e8da686af29a4bb88a291cf635ec2018d7d1c4a31741ab981c9d47027c78c4e95a1fe35ea742c3cb2b8d39be39e98009a8b046c90a4b99973235945de85f91a8938fe916938297c32d24204840b17c12c3e5878f0b161e100c2048c7c996b54bc7138cb49c67100c1ab4e258a46175a65acf35037e40aa320c6e90c8130860e5906e95fb1df46b24adb95fa101c56d4b4998422d242028cb49c3f1e2cade4e13a89a1f6c065446b88d652ba704c1112c364bd41dc4de3a1c2409c2c490dc9b932d54538803299fb5244402962a855f03fc157463d8a5218f2664c74b0ae5202e44e880a962f2c5c58383f915c52c4e292851f07a12b5e56b81c9039a3da20e2ce9920f607148024adf95be2c4a63fc73d2b852fb656f8bed080a31fa5b2c6cb0d9e2b8a572cb6513622b92642ccfd190a100c6664b5f99922c0c5af83fd162536fe08893ac810f021cbcf4da597da101c63f4cf38f1624da669c291076132de3589650992303ec6484c8f883e2b9a63bccfd161131be3978460989b0f241e3808e97b3102c5ec4c478802101c57a4c41988e2e4420f8c40988f1074bee4c3988fe44ec2ba4c278ec21e7a578caf11872310255dd4f7013e4e72502c7bd1409295e52b8aba969714e4299808e962b0b2c0194abba0f6181c8704a8ba1a218248394a7393aa586cb448e7a94c7148c5344a578c06181483c4a298b3633ca4d1c6bd0eae1bf48ca499981b62c2a4b8c5230bd1258658a901491a702fc58548cf9c263e3a39bc5db1b2519761b784310cba10c439b48a58dbe1f52192c325114a0c8c1938f02914b3d147844325914a06dc1928323064e3dfa192cf85064a40ea452cc4d1fc60c947b84895884e087a430c10b1331) (ReplayFast.packedGroup 6 0x6c473946fd8da2100c6568d951b0e36644f6866d1b611a3e34786a58bee335a347c23f0f021a943ba86e50d1e1666b1a9657005600bc16d8383082a03242cc890e8dcb100c63a84e90d96329a352c6a50da358d49e396572c96334c01582db010e1054a4c9131121d1a9620187810d1e31d427486d119451a3e2fb8c488cfb116c726845e8c7b1024317c40318f5146ebaf88ab0a3502869f180a08b3352640c38cd289530d446e543bb8dce0eea050ce7b014235f2208c6e3059a44941b7840d09520c6a06ed1911162248453640d5882245ba050c0a101aa46940508a6301b90eee24483ba81bb03744ea85e90bae3414283c0b52c363da2254c5e929c6561c10c43bb8eea5942142d66707750286254828501aa103c21392a516aa513405082730a0e304228fc66d2675141e6508d0515d235ca254c285239a0352142cd4f01ba0a1406a91c3095229a4075918114ca235c28f8a788953175c2f48c1101925f546824285b03a0374254880b050a141c6bc428598ba31b44fd8909050a275cb178dcb285a4e1a283c0dd095203541be880b111a524488089348953202c6088d7b1aee328462e8d050b3221b21f0d0cb0b0e408206ed45501ab28a46be863d1af2035406e87732f665c4c57e86fd18ba353c53285f707c234c206acd7d0c7a35e406e85072c4e5c4c06a9627252a32841bd87631aee1ef45fd86f51a9e35d4333858311f25e0a06ac0dd0ee60354347879521ce4f1c6d08949098a47f425445078c7a03743b985e70d4a5c4c3179713085a35e406e87bf182219f453480eb0e32277467e85070e563282283c6e50fa6141cbf3472ba1da141c3499685212e5ac412f8f6b016a344a317c7950d1e368431746a5a22a0372347c63d1af219f657e8905121118f603e80dc8b031e2c21683cb0f621ed42df87450d1e308c39544838e922a8a06ec0dd145111c63ba848308e24444246866111f503766bd8d7d085a03721f0c0eb13ba235c31e40dd9036037436c8d4f18225dc42fb8d3081bb206c1f083670806277c6bc8afd0cfa037453480eb2ee25b7435289dd05163ee206ecd790ebe4a5c48f88cd124247d457e80dd06f632646588783195d03761b38d790ebe4a5c57e87bd0b02353c06e8ca08b0324848fa891f1b3a357499985f70b1634fcb7882772db903762fb891f140a233449091f50ebe1e0c2c08a851a821e74bb880dd183d19f63af80d50f2a5ad49e390e70522368433e976712924bac254846f1482247c4668a1494834a6494b86d9182528569e386612c8a1e7c2bc83bd2932334a4efc81b07c203541e592790b7e308c3da481b9036277a3c1c6650f065f7a4efccb308063284482c86518b9206e1f080d51d0a35e457e881b0836317240dcd790ebe100c4f9869e87c310b41f0457b8cce5e321f0cd7d1aee15ec1f08d7915fa206c66e8cf119ca2c3c44ac75f2ff6248448f91f5119a1eca40dcd7b0af60f846bc8afd0ebe1b2c20192971242236440d8d5f0cce5e0a40dc4030ebe1b2c94b891f119a24848fa8d750f67199c47d87838b0a1e72346c37b142915ee2bd8e248c5f2524534457b945235ec1f08d7908061b2c27486f50af6314464c93c70ba719846d8457b8d9617dc3ca84e90ba615ec31787112d42252462e462f8d961bd43ca875f2ff6247c466892111b22bf462596352c8a50bcb2b91f1090632da2e9cc3513be252464a457b8f2a1d7cbfd891f119a1b2c2748afd0af61c44b50894918d2518c2c08a048af71b2c2fb875f2ff6248492d8c4b1a7e595c336933b18110f861e58b0f07c215ec71285bf01aa174c6b18c2d1b5217dc6a1977101d6105446b89dd30d61a2c3d945d39afa18bc33085bf0ba61a2c34687830ece32642fb8c952ee203ac20a88d70f6729e4047823d08b91e0e36587648ba7198436585d30ecb5fec33bc92111b25e0a317c0d518590f862bd80d50c5e35f43c18c6d185a19841f08db118f90f8665986cb09d231446358c351866186c3b383e11242162cbe645d38ece1d94657457b879616fc2bd85d319a64f1c87381570d021a0c520823d1549174e2e98d611ac6359466e8e3318a1174e5878c5d145235f43c086fc8af71e1c06a83cb0ede1ecc34086770d0616fc53482db1086023c29285e90916573a21ac6f51b61035606a84352792035673d857b01aa51c444a40d581aa241440d85d3088a2d840c1821e8ba7241406a85d295fb1de457e4b619cba3744519481b8af62d84a38881a96c315ec4828dd101aa206c3df8773114a1b7c8d28557085a27bc534870b089e0d9c50c9723025a50ac1d849ef899a4b3c22f48959036241406a88951a29206e482834b103656fc44a80d51b4d22562bd8a630bd1206e482857b01aa0dbc2e9c4cd1036174a37ec865121115ee59986fd222e15ea37ec9050af60d2c06a86fd07ee513444a89ef130e2d847138e3493df15ec48286fd07ee2254a268773069603542b2890f2692032a44ac9050af61bf41fb944d069603549d6889529062f1a44ac905069615ec37e83f7289a4eb406a856519dd1bf6482857b0ee60d2c06a86fd252a225454785651cd60d2c6ec498793de384a44acf270faa1bb406546fdaf5e15ec482834b1ba2035494a93ad0ee64d1494a8d0513aa02d47aa948304da242476c8f430ac21f4c12f9651197915ee73d857b0dfa)) (q (ReplayFast.packedGroup 6 0x3054ba28c5e83b34c64bf78c04827710242058bdc81bb5fbc98c8bf6803b489c2cc8427014208fc00e8cad1a7a51541278c1d21fe248c42089210db2470c20487b91a2203242ee84d5016a37a488f813b18cd00762cc80a1003a08dc3808427047e51542fb8c971816313c87f82d310b2248406e853506ce1c34bb58dad1a020d140c3952f016a52445858de91e860b7c4e940dd884e08dca2a85f7189e293c06e81d90d1d096e87f8e03182d08de11b824fa8aa096a11bc23f0e0204f411b89210bee302c68082c3016a274c8e180c91bd108de11b85dd191643fc5fc42378eca4c4c9b78bde827b109c206912508ba116c0d0913b06da031447d401d814216642139455192627b45228d27003a312409e85350a3607661e5824f19ed04f64f68ed7014216642138c070db24b844918841135e312411f813b87aa07748e191ed0192064c79e8f5903b2108409e813b10ae254c4228f23046e084c74b401d814216646939455003a096e2138cc10bc222ac347401d8e061e0411f945503ba324c4f68a43147e301c4d78cff0ece277c87f82c3003a34dc490891f09ca096c43391f5119a34cc8e18371021e032469c834f1e7a5c0c4d294971a6a123c3348646940b4dbc9ad8c188f3b0fdc8b745458ede171c2f0910109123532145c6610f39095e12b828b060215141a149fb8cc20f6a4a4cccd080a30ba347c68f0eca306c2028caa8ecb102c2048bde8d1f146c64b8d591a4e356c6058d551c061d9436586f71242354c46c868f140a313a347ce03124223641ed962f0cc24aa46a8451b8d1e27ec6cd8d3d1b3232b460e851b0d961bdc70189491242236440583db140a319a4fdc5f713f5281616991f093f71bd469d8d391926301c36c8e031242236438f86610cda4aa469949ed9a76102c60349df98063b5c67f8c070f9a585cba249d7993e101460640dd9ab2302c20580dc8d1f1a3c6ca40dd9ab2349c6058d011aaa177406e49af99fe02d460349499a6a17dc6c745998b32252405046c38b9e1b0a4a4c5e3252a45b4376961b047e185432cced929063c9a177c6cf06a20b0c17743478cda0d1a31ec68f1aa9166631e8ceb0b3258b432c4901a0de3d540d8904a91f75d5c53b849090873da486681cf20091ece7ac90d303a23fea32cc0a10b3218f432c47879b8636f43338dc08d0736ac6d743ff87f60ffc5f24681893a1a04b5743258f0e1a0c192472b8e9615e2361c43f01d6597c11086c30445196632c823f08625d24b7d965f2f5e0b6c0968a5d12925eda352c49d189a23ea32ccc651b363564655878118e918f62cc962d0b3218f429580a08c7b19642cc80a1198233b431e8ce68b9f1e542e7463d8c7a339466d87b30e561d7c4d386a48f671dfc490891f23ea2334674875f0f6518f6365863d1202248446c88432f05240653685dd0d4b148466746778de6199cb4b864704ee123448046598b32196440d86768cb302842cc87950b9e206c11f842d0d4a19643308d5b1b2a319c20186f91b321d7c3be8dcb2ff60d3c48f964308bd19663ca87112d421962352c0a10f2a173c35289af0f2a173c20186cb09d2313a352c7950b9e1e043528781085a08fc3ca85cf08061b2c37a84e91866318c48f875f119a210c6e597190f3d210e3ca87112d42198432cd53f0cb20a242518843128919de05089d70cee356c6ca8c670df2100c3dc8d990ebe5fec48f868d9b1e1a34656467793be355420186cb09d2315c6298c330cce19da4efc4030f021a9436584e913a9275e216823f2cbe5d24b7d86c385b604b436149d58f02317c44a8c62935f31546c88c9b126b1de463a45d38ba65aba47dc0e101ce1e5421684a3093a210c7a08289011d1b9614489448d4b1b9463045cf9b4225222ccc5992d92166405085cf2ed60d9cafd88fb079201e432ec65d0829173e91380a10b32173c49a8ced0d4a336a49ac93513aa17744d749d59b32100c9ad8919224210b411f8c67058e32b41bd83e30326087c110949929be39aa4d7c5351a2124d649a85f7189e355c3bc8c75192d24d669c8d2718921df463a8c928b9f02842cc8371847e16041e59267085a17442e78370920b0c6420a48ab847e10b4b2f88aa91f708fc37883c9153d22ae30a85c50b9214f45338c4d148d21b63bc96d88da3023c533899c8b334f8c4368d5b244a21b42cc80a10da2336c6a98d5508061d966ab86cb0ebe199c3b246d199b6355420186cb09d21b44627486d90da366c4368599014236546768403198222ac6c7851b8d96146c6cc48ab8d9638446a48d4b0ebe199ca33929690db48942cc881b0d1e1a9420185f70f0234e444a8d349037330405046d1887e08fc987926706be10522ccc0a10b32356c9128d5519b6206c365840309d2313c37a93c7087e0a443308d570ef21d7c6e59297069e247c11f96571e922334368964516a5206e365840309d2206c62745998b32028240dc5c70ede1e1cb1a90e721f600bc23792eb28e91666216859890171984336879da552361a3c1c473183a361c330949e8e5731cc64045998b32489a37ec6ef135d1a8646687630d9219b4b868aea8d1f17dc69b459999821a3c6768cc10d1e330411f86fd0eea16642018cad1b2a34f4633876706f61b2c4fc82c71242246435088b103261cac56a8f2729322e22395c5d50bc2344426a970109e2) (q (ReplayFast.packedGroup 6 0x319c16386f901ba396c54087630efa075c507828f03b103763de8d8f0d1a199c06e41d98e221e5436296c303b2411a147cec709a6143ca22858b2185076616782cb272229347a8875b036e454c7f740dd91f2282a06ac03f003a356c30085e9051a18046cc85ad1cb6438205ec2cd01aa0074300828d0bd2103414790cc807f0374291803f003a1804c0e807d03b200fc06e801d070e04ec37a84d70c02302c64b96ad1ab202f4499892124b6173c6a98a931aa260943b68382817b302c64b96ad1ab2313c49987672c5e0d444908d51231e219c3738661017a0bb21c3c01d0c02607403e977105ef325c6ac8c4f0d961a9ca2a8cda85d7277446b85250982023a12cd42515e1037600e80dd03b201f412c828b8c02175c2f48c0b0a0e340212cc07d0e161b8cbb8836f1d7e14a4ab8927f0d2209641e582f684b310344ec8b5504e104ee09d89d684a7093c1ff8c82849f10141fd840917e1037603e803f003a18042f485d701ba0764c0e824f2ee210546ac813b1816340405a849c849f325c30085d71ab224cc48c9121189e310c66d40dd803a180401f945503b2607400e86010bae356448486f501ba248446c824f23020d3cbc28d00849f0374680892110ce302cba38c4e83b300742f6803f849e01f4129852308420074146828304b233b46cd8c1d1a220b140ec803f09cd0a0e300890884b3366c14681d91242219c60e8d11021e00fc87b82eb05860d3c8c08c66807f096412f803f1b0d094e127801d070e121c03e825308420a346768d9b183a32b453f8d9506f60b143b386cb26325cec490841711b20a2c63380eb0e3227ac6c383bb22020a0c67e425380fa109c5aa8a71051a366c60e8cad1b2a4c64490925b11b20eec1458d8718ce4cec54996a7087a4b243308d8f03421d346eb8252890f01f420a84d7003a0a340eb8d9b183a32b45408d952632248492d88d90516319c8c08a21089e266437387b52f6a361a145d62f05160f6a1c3c24f00fa00741c38486893b586c7a94487851a108430085e92199043e0878c1c870f093c03e8387082910864a489b108122f9a1c3c01d0c0201f42f4824f070e46041b2966d08a6113c32c8af6870f0fdc1278c6706e330746ca8a6b1a210c063b6868b090d093e03e824e85ef1e2c17b424f803a5154bb881d70f160f2c12792d507961e2c17b8369085a0f2c2df878b05ee022433e80850ede3df47858f391ede0adc106860118ce13ecc2389090123024485142f7885a16fc49b850502ae19f2127c42d079616fc3c587110d020c94282926708b619f418082f7300258fc3a98381049d0d8e04485bf07623cb415580db1c1d0c8e364862c86130b6c2df81ab02ba3f3216fd56129322442147c2cd0f390a362ed8d9a846f59b473540c981925e8c065401d814200743ec8598803b0384b16801c833f148cb0d410f816a3442070c01d0b32028412d80a1003a166429580e128aa41c40cf810f046e280414642378a56043c11b428d9ab2364c6cb8cab18ca363460d87630cce10141ed828d11f21ce42c14237a8aa35646c98d971956319460d87810ec608da0cfc25b0a563704a2a8c2f0d9e25240878ccd18f21be41a8819f0f0e14843918d2511ee218cba3428d86a21be436787630efa512c39088f911ee0a34b3d419fa8aa30bc1be8427047e597c3ca9801033e1984b8f8db50cf22512146c863070e0bb211bc37d084e08fcb2f8795051e6004489819f11b227ea087c427047e597c67b926710de0ab454c40e18142166400e852b051a515466080e11b2230ac3af87790842247c466828f04b6329c08784a281c302842cc801d19825154295828d01c20b7c09d97fb123e2334a2a813b05be355c64b8779051e096c0878c4e81c302842cc801d0a560a3466094550f0203843b2825b061208dc654425b884e08fcb2f825a8613043c4ea428d9036166421380a1003a08fcb2f837d28aa0a342e787953002067c330830918b635bc6b8813b181e1be425443098b325154050801d01c23644615875f0efa0dc4210428d8b32109c050823f2cbe127412dc0eb23020d8c46b894481c300742cc80a1051a0382127ca5d061108de44a8ca4821f2784407825b123243ac8c3891f124223648fa88670ece1ee411b824f09ca305c6aa810f0a42342a087c2c3119a043c87b83232de2162c2c29333070e1e82272c667112a0f6c605424f84b62484433824f1b2108de6c48d8b182a0d442908236894731844ea8c4e893b166421387b91ab636546cc8d8f195a319c3af86f30cce10244fc8dcb123e0d442c18c1d06f24cda210c75f252e1b6460b42df8ebe1d9c64e428d884e08fcb2f885901d610f4b52828d03421afc2518dda81c3028400e859928aa038416f4371923e2334147c427047e597c1be87953002067c330879f077a1b941d940e18eca1b2c3af929712422364213823f2cbe0df43ca9801033e1984070978318cd0386213823f2cbe0df43ca9801033e1984365875f252e248446c86f907b6038460e419f8f2a470cb57953f051e1274144819f02ba11d2070c427047e597c5ef83710442038435285d286e3470c365875f252e248446c8427047e597c0cf88ff051f1e54b57953f09460a3a16fcc63195227e4490886728aa093e60c97470a42343200ed3e3003908de3af97fb1b96248433388671a12) (ReplayFast.packedGroup 6 0xdd405e823b08a61f5c1c38b11111502f621680bd04a6007209dc0d5003a10b4523845f047608f405e8459081e0824bd2854d252a04ec21e8507056230a206ac0bd003a0b64a41835700ae130c06a819114cd035605e842d08be0b641ab801d0b26163c22c8a4700ae130c28280d52b0e0a54104871d03ba17a4404835ba1623ed47b4835b21a5035602b84c30a0a1b84291899d0956486406a802b0c420ffc3e183e7081a3db4ac28eec86af60dc00e42e789f642a484c83291f3d0b6600e842d05f904ee2cf8057070e153498485790b42119c25f879314ce04ec17382d906ad10f60c885b91b8d0b663438c38859b16ec50f413b8a9a121c27240d58a463f1a05ec01d017a0dcc1b3836f06ea04ec028952f059a10f4229823b041a141416c849d28e2035224ec1490b72009c2cf849b01e110f605e813b059a46ec00e441183624afa166c36f2a5e00741088445084e398448782830e7a1f5c09e8900827702f41ba836706e6007409d823b089a0b340b18df32e9a10c2166c01d017a04ec2268c2881ab04f406a413b8436007205ec01d24ca02f409d849d087a007493280bd0276116411f823d04761f442a682cd0822141c1c284cb11a9141e36f87310e161e342a084c70c71104609d8410893b3ebc452443da52a02f2166d265017a0074614813b888e51c205ed265047608fc00e843d085a116424e858b0a0e558416685290dc6449412880bd2e1604ec3a286752355141e22c82cd0dc2148c028823d0476449405e94df0aba0944b8587450a0d02f605e92588b174994216849d041a0ec22aec6e10632382c2659832817b133c05e4529ab66052224ec01d085a447221ec01d0872499411f801d047a17a43708523085a058c3cb82fd17860ec4112952d099a02f443c42e78a9a16843c983870a4610f42bc85330939024617380911fcd0d8e82b81b11ecd032694a80c88507153414142538872094a135c36304d5094612896b88a37007421c879702c610b410f82db0d3914663298d688a0f3724155974d0a09139e23284b32a4a125a272c38726110fc60e581c71dfd06462de819087b71e6c31f42d987de1d341f882d9239e51f411283db01e112a63cd957c894724542f4449da9321594a4492d10b3d121e21e83870af110f62b0980688631e5c49b4411ab66522210dc16304350ffe3e196c487d30fa420a43db96aa29c41e4c03314fa5f3a165c59f00ae2a2209bc4a101ce1464165813682775c2c3ac879702c604ec2d343878e7a1d0c2d0437182525c2a17bc10b05ed0bce0b18fc284a70b6c0b187970d39057eb2f81630f2e057a127c2f30ca624ea09bca7d151a04dc019415fa74e057a09ec253049e04f216fd06b05be411a17ec79705d90bde28a81d8835710e400e415faf5e2a240af81aa85e3187c2ae42eb82c60bac10f42ed82c64de48be42eb82c610fcb6642df83623d42166c43908290a3e5c68fd907123fa2145c64d0e350a0ea4c85650b41076626085468277227450840d581aa412a06ed441056e1b9c75340d59cf23fd201fc25f0daa0bc200ed7bd003a00fc91f40bd86ce10c422f84590476197201fd62d017a00fc06a813b01ba0a0c00e40dd851646946ad8a4f03b20372145c01d0c0224246ad828b2fe20a3a145cd5b003a0a2c6ab87791aaa037468084310b9e354c333943311f2239433b428b91ba4a9420791c116aa09cc3008cbd15d2340209dc13b01aa02f4291828b003904ee00e80d52cc21804484801d007e02f406a8d5b051604ec147c4d7149e037407582eb2f2104ee00e803f017a03546ad88dd051604ec6ab84d70c0260743678d590f9a248492d88d90a3e35443738ad3189e50b41ed428d8ee622920ecc0eb08625d641b396dd099e0ac429786b50a0a0f2422f40d5803a17b406a413d88062f6206ac0d5252a0074300890901aa148c00e803f017a0a3421080d51b321df42d687631b2a366c502880b28d9035601f80bd003a180409e8909122e366406a85ad0f7e180408781d90ee61f5c1b88c6714461c6472d8ec883b318040ec87730696032c6e88917051e22942b28f1d2a9a39acbd7826d1e860e347a6844f088627ba147c6011cb507666cc85ad021e3d9cb2693690192415c8019078827b00fc05e801d0c02175c21085e91b3216b409e841521920d2c065810f1ea504f600e80bd021e470430085e90bae3da206ac707146902f605e86e30e1603543df934306de5ecc20987711d7e148cbb982fd056e011206ac1d9017a00fc2919771003a180409e9125081a2aec06a41d9817a07643b997b283b302f401f85231ab6007430081d701aa5dc4656801d051a32146338d9b0c0217a49898919124644843fc8d990b5a182c676822706f62714b7684170326087c16f822081ab1c2c3e182cd2286104420696f50696605205ec0bd10d2035206ec1d919b5035606e803f003a5154bb885ed05ee035206ec0bd10d202f401f801d1ab636543008909051a36646cd87632626247c4058bc8817b00fc00e80bd01ba5dc409ec5ed027903566c88c9b0ef2035209ec601027a24240eccd570ef231d4627413d8c02166a06ed1cd0c0217a42eb840d224a04f411d9587227a210a06accdf18ea315205ec03f003a02f406a97711ab632b468884130dda1efc3b98d9519da36643b185ad06f60fec3de86010d9a)))) (q (q (ReplayFast.packedGroup 6 0xf430f8621296e562c39194bd30aa1fd42b888291cda38dc15f8e50860f477c89d83190885006e00d921b003601d401283070b1611448ef893f02920daa00dc3070736184c0c6801a87371d3c241830707360634308801ba5221b3c08a83c50e921aec3a0804308b2006c108984b14260e9a1cdc6cf0eae1a241cd808905620c1c308888d25211b3e18381150d9e13341e846cf860e062c08a8989241d0f1618387410e0e063426681150d9e0f1402c84471edd0f163678707099a0c1c0c68115011e1d243a084530f5e0adc2b283c48e0f5f6c18346cf88a20c1a18ec31d05520a74747431d9d820a6c74f43078796486c36785cd060e1d243a083cb0f5e1b3c268871a8083001c239861d0c3e232c02042e9863a001c30e8ed11df637ac1748e8886d73b44711838f1d110c1ec38830719861b3a183c6cf000e11cc3a4874f06d61c1c3b881890f0e38b408b83071c551c1e3b686cf099a1c1c1b587490d661aac3a097a90f1a1cc43d78e8d00b2175c0c3802516251e3636785bb0f561e1c271861f0c425f1ca5b87231dd239d4003803d0002545c0bb8ec28f0f0dac35597a90e0e175c3b6477186d601623b6c36b1ded1d668ef86a486d71b3c2b287490e820f2c1b5885d0f5d0dae3a4874107961ebca5b83cb08be01f4367860d0eb2133435e86ab0b9a0dac18c842308290daebbf836b0c7d1d663a487410f5e1b3c30e861f309a0adc1e2c58b0f321d243aa87570e8237847118ec330ca0f12352c6bd0d560c6400384730c3a1a9239cc6b30eaa1d0461b85012efe28ecb9e40498092262c4da46398c72001a391c723179a0a7c73e46e5964e1b92024c04f009237fa023c15d008d110e22184148b171c1c367858b0e57063400e92908b171b3c2c594830e551cde00e88e28e57162c36785651d01162e02c858b1a8e187c31086cf0e0e16ecbe387490d661aec3ab8623256229a4471851d2f22084c10b82848b17187c31086cf0e0e16ecbe3862329ca5dfc01180272686162a36ac00709721d243aa85a100321b54a6998548dab001c01e935102f21b52391cbcd1d491c6e53392088e0f171c36746e59cda1b560b78e288d9f1d243a092228887110c1fa46c9825a340a35fc64514b11ad625e960e8d4b232cc338c128d3b1acc355924f0e611a3e03c807721f1070e73a8e23035e070c72b97ab1bd51a3635986ab0e62493c22f42e39eb2423c17190a88d17032c7354681a6ca3f12202c37316950d8e0b68177202d0a661b1907883f33bf414c41ed880a2e2a0f1c1f903da078c7c4467d8116022434d46798e120ee233bcfc103ce3dda1bbc11306ed09c668b831519f245fc1384285850a0ed233ac40908162d9a334c3b1291e0a4a32ecad718410fc646783f11e0119660148023004e0b3c5764653898218fa2d6d2950b590b665df90e28323336416c81911fa9191e8398ffb035e413a12ccc85083e09622e9cc850ba6096231fc501281518e625984b91dc518b620484031705182e014826c8ba7106c620840918610edeac883b68b9f207c46045ad8ee64b7c972459b810a0224a5d458f824e340a2c5c8d30bd1157608987e085bf0b7c5ce81c903663caa2aad20b0c510f261e489008a532dac5cb451b880a0fec5f7450781160e5a272c73d0e55132e0d38e6a898b293407342ed84e60bb224ec10d2e59121e9ce8315143603b471089c884eb20148c28274825f0594016812f28a506865d685db176d01ae0d483931286131401a401d80d608f400e40bd96e20684019401d817a062c00e81630f2e0f1c21ec54d2a5a2c442d042eb8ef24ddc3d0421baac23c12035c01d02c63f0c03580bd031e0f1c462415faa0637144a1406b803a01ac0af80a5026d01ae0358e6b29325fda035c01d00d6027c09bc1630f2e10e410d406b887a00740b1879705d6155410e859f0b4201ac028952f2ac21d44377813682bf057c00e421baf5e0b2a0afc439085a057c10d443d803a52649d843ff853a2552022d12900890fb601c803d1ff90f261e4975120650f260d981c91e610dc63cb8fcc86b741a485b81cd21750d5e421835b03aa074c78e425386ae094c0e081d31f910d6e7aa81d11fe90d5e8258ff503764332184c8c704a90bb6b42986507d90b6674381b9206509ae22282fc84ab1244127cebd1e7a073c7ea41c79d2e3b3c79e41ab8a9a1304263859d0e7a235205ec0bd003a146c11d823d089a058c3cb83b105da16e46f9419183663f22073c4890eea15e206dc38d203102f605e80db252a499411f82d9047a391a06dc01d1426036c93280e7040e08fc05e801d085a11640e384e5003e06ac1048459047e07740d0840d2b0a064439b8d7683570074216845924ca036c0e380bd047a08ec127841481b706ac2168459082a49940738207047a08fc00e85e90f2e0c241d882ed01b60aac12a40e7803a10e493280bd003a10b422c81c7047a08ec20a80e7049f058c3cb970b05da0ec43cb952d14222c44127826a81cf10b4a3e9265047a08ec00e80e70f2e0bb44018de481cf00740b1801d24ca08fc2168459082a51f40e3823d044a17a437787972e162f0c1d8855506fe54b443c80e70791094e8029059037243320e3c01d24ca08ec1b8814883230d6c85882a5217504ee60c835118c503567f39065038e42c205ec01d02c6007406a813b06e6) (ReplayFast.packedGroup 6 0x11a2061ca4b13fd026e15d80ee80b3243433d404982de265a023c7430f59010625a89e680371b9c57940199e76255a003c6d9124d000600c80470002063400392910eae006c02c954c80330064b8480410092001c00d861d0c3e3bec5a7843b0bb61a0a02cc98d2e15010600380470002063400d87570c3a187c18c84d11ba65ff4aa2970a800f000430980468003000402080c2800339d400c800708e6026c7168111008e13340248041003606b402c81892fa2279404782950c0a15fc000800708e6006471684e300361d243aa861f0c4210ec1b58523036a574c72785a72a4e270446d81250a1a05dc04e81871bf906b60248605008201640d6801913e22cca0d6c01b0082026c02397d10c3a187c31086930a46574c3a487552932169a02cc01900b1026e00c804100925c242eb40418032006c00384730136015402b868f035a138c7168e7510960ba48ef8040835b026c137821b000e075c2758deb0136006c34786ab0d6601cc02b86bb00a2147403c8543035a1cc2137c6b300ae1aec028851d0eaa1d24525801b0d1e014c71d8e0524923b9a10dc7550e92292c00d868f00ae015402980190c3e3bd474e8ee530ae1afa0ebc01b0c3a187c51b8a310cca28b204dc0192e1239d40eb80490d66011c26686ab043614f42958731013617241378df3000e11cc30e861f0639086e30f862104361484ae9821b0a6e001c23984e3099a187430f85c90a620a5417491df14920c765ba88cb1afd086e35d84cd000e16dc10d84eb1bd634bcab083a68437006c10d968483af39d400d861f0c3a1a4c023852b0136610c14a86b3299a01243a487e703ae16dc17492250bba3d6a174c001000e3ba46e78ec28437006c30f861d16a23464a2c8d1e8387046c0f394fa8093006477b40478fde006600d87490eaa006403c8049008e183c52593d28093006402480c2808f0064bf2801b0d1e015c02a80530c3e011a0d6c0550c3a188c95380408187006c347805700aa014c3a487550c3a187c5258e5d30aa297c5288a5514b219948ce8bc48093006c00c868f00ae015402987490eaa187c525860d008f615458f4019835a011c00c801b0c3a1aac30f87410436070c18e80490aba061422a89a321e62d5c76885e9080a5a145a78683080633a2024c31d0386086c00c801b0d561d0487980c300920ba218ec1ad08a606b422781c30436006400d82e996ae120c6bc41ad835a4d0cbbf81c30c3a0f1210dc565008d070e02387490036187c30e869323aa00641418e7b008e00643a482830e6d06b60238019043606140e19291003a06b210dc1c3008e006400d86b30d561cc473a85651df63bc4303843a8387011c00d861f0c3a1a4c00c87490d661f9c2b289712baa29a2023c21b0d561d04879804708a6070a10dc21b0186070c0238d6b08a60ba210dc3e5008f011c5ad821a85db1f5c349421b808e1af435580c306360bb410d86b30d561cc418e42ed808e030c30e801b0c3e1a4c0e180190d3a610c9888b4308b1011e00d86b30c3a1aac31180472686110419887310eb20bb2198c04708824d0c00d861d0c3e188c34997f50d3a0cc2220d3432efd011e0e180190186011c00d8007007a1d2435987550eae1aac3a087e7035a1cc43ac81d71bc2388c77d8deb1d8612ec220843b020206dc0b985f50be217b472b94951d42013440091e3102e20bcaba89031c0e154c71e40478386030c00c801b30860adc98889a3008d0a8e3328d8083870a8c22181c307ca35ac17441c385460f9450c81c2890739d43038ef088875dfc9a180c287cb006c2aa436b80362d1a18cc01b19950a8e00c86b30eaa1aac3a082a306321cc418e821b186e387218cc01b0c3a187c349924f18dd0a8e15180190e7260ec0d642a38036610c15b924f05464d0cbbf98653076619c56742a38036187c30e86930d1a105cc2182b70d661d243f381d70baa030c35e86ab063260ecc3382a28187006406143318d7a1aac18c986530ce2f7a18ecefb0036001c239861d0c3e232c1b58cb8860f045c2668a9a8547006c30e861f18262b8c5708add0ebe46ca10dc61d0c4609ca0d6c01b0d661aac39894d8808f1af435589048033011c08b8443003214ecb9a8a6702fa39a2024d1df05d100663558741035a43cc221804710ba183430886010e92187c311801916ae116c198831d0506217400d94d304360124c2a86d5198e3bba00cc443008e045c42e860d0c22001c01e91df2e6a1304744804929320064c2a8e751de23bec15187c8835b178c0d6421b8d661d243f3801b2c820384a6c41ad808e2174306801b089e2d5c1fb834f0d661d243f385d5035a14acaea8f4e835b075c00d861d0c3e364437a8efb035a1a0a023c6110036110c10d869d08c2006c308844304361a34183860d0d5614ac04d86390d661cc434e95d50c02011c1f2839b885a069a023c39b008e5902183c4430d56086c00d86b30e6214ec87c85350b35086e30686110036187430f869304360c1c3ac8460860f178c306861104360c1c241801b0c3e187434983c58c460f12241c6bd0c3a1aaca618318860f1af43ab86ab060d086ea72809d004e231c08885010036187c30e86930e92061c5ab8d9129320a0c10d81df29a62efc2428ba68887183431441c38036070ca6c43c584e61a921cdc7550e9216843728019000e)) (q (ReplayFast.packedGroup 6 0x1442324c5c90b8a299a31cc06b0c2918a679b92d514cd188e33d86c68c431a04481455d80a63f422aacc890a39154e1bd82c52fc515163c4876f0a9a199220cc419083e2c622a1cf59037a413a29ec6d9252d0f1626a84ab17950d1e2db85e3252a1dcc3ea86ed068e1f643008599034e586c3098f26868f178c3b987d50d522f542f187730faa1bb495194490b8e16dc2d483c516762ce456c8afb166a097c1a343c5878a2cc43be8b628a731cfc3a885768a5b1dec44a451f859e2c52288c55d162d021e29c80868a1f05bc08d885289e73b7467644f1aace431a276c60d00d5138622d83cf08c1057e0af8eaa895712ac6ca44d589562e942fd8bb2895717ec6aa44a3a0e607ac81144378d5646a48eb43e582e256621d3d76b0a7a14ec626406b8bc601aa184c30903210c5e05295f082af26e4270406baf7a01ac59e801d02ad0bbe69488f482af1784177815700d62edc2fe8d3a85df0bbc0358157198214ac2a6975d176e365c6878d931b1a18a436686672f0623e447a88e521d65a3432a8555091a07f483e83e520650bbe035861d176d057e96c8e5e82af366c035c15f0a5614ec29e815702be14ac03582a391be2cfa035c15f054614d4295853b0a7a175403583170c720e9c2fe8b93171e1b5c20184e905de2dea1d3ccff19ae31345eb86d7080613a462443178a6a14ec29e8d991a222ee43af86d7062e33b420187cf1232448427982ef18cd0c5e2958d3d0a6a344426a86d7195a5fbc49088b109e202c4077810e82af31345eb842d148e5b540ab8a6685df31345eb42a382be14ac30082a301c23d6a151c52b049f57443f6855283c74a7c1a0873482bf178412781e302be128c1d3424f83c6057c21b82ef003a0a8c00e854d0baa1e5c8e5859d0506058426085431a5e59e40858e6b049e095458581a713724eac5369303081a61142559407124226dc5b78baf0276496c28f8b8685df078c0af854d086e14b4bae801d054600742ea84ed0f2e0bbc2ce82831e3606448a8850f062e39aa276cbb517263dd45d8443783c617546888d95086e36640afc06b0a5a057a21bc6d70ebe3dd49558d8f12425d7445888d91a7a46442768a250f065a0a0f1c5e10a2210dc0f186230baa2ce455f86f519ee188459d8f5b084e1d7c293852d0f8e248446c8725069e1d92288c1e3167d10de0ee81e319820e9e2ea8b390a8a2cfa177c8c705de5264096864904a90bbe0d38e5f014a4b640d28437074d078e177860101c2078c288861f8fda2e6a288c51103c70bbc30080e10baa196466081e30a5a149c5da8b9317661d7c36b86f50c3e248448c88d921d61c948c4834f082e1d96626845e8cb30bbc30080e1198214b429385d5189a196478d8eab293239ac0c885fb018a028c18b8d011aae35547ba87111aa519660d3945508460e4c4db88ad014a47141d843a7824e0e9a288d78f0c02038432c8eab29321d921d3c3a70a210bbe30080e105de57423b2c1651cd6009c9c746598cb24d3472f465982164aca177c60101c20bba1d3c20323050e4e479846085df17545dc8d951a2233046cc875f1eea269c6c789211232219c89082ef034e33b475584f329320e9c63342efa8aa15f40878765183a0bbc633406b8726284c15e806a82bf06a41c9949902bd000600086588edb00049f44679800219e213ac00104e91d6e00096ba81bb000406e475980024b0218bc001062d1d5e00089aa8eab000474d474f800238223a6c0012e1d1d26000956c8e830004b3747398002394a188c00106210bee00082fa8e6f000470b4735800236ca399c001129d1c8e000958c8e370004510470780025d4a380c00110c11bce00093b28167000405946e58002605236ac00113091b3e00095dc8d8b0004c0846c380022c0235fc00115d91af600091428d770004af746b38002576a355c0012c6d1a9600095e28d3b0004a94433980020ce2347c00127711a36000947e8d1300049ea468380024db21dcc001077119f600089c88cf700048ab467580021b12332c0010eb5195e36597828c93069498180a5136d191e00098188c7314f429d837d084631343cb845f07660ed40ad8df28c531bd437d8db68c471b2c36b8b1c8c430f1459c8b0d0dea3d6c2218b3b167a2c6c3af92ab12321b0c875918708362b9a234c469157d187eb9b89a7172907b630f81ed16e5187e00e86748c3b5db46cd42a38546342a2dfc883063d162e2018fb30e661cd4a53444388862afa2aecc4715a20ff456740bda91602f22aac1f1235d154e69385fb17350d365d8834d16f50a8e36b8bb31b221d7c4d38921123e47d446685fd1a6e17ec6aa854d28ca362437d8fb319ce1e5cc2282a328d515160008b3b0ebe5cdc48c90eb157e1bd43bc86552e2a110c20b841d15ce1534586834d308a4db459b8b4d0c9111063bd8440890b4cdc5b744838e8a1d3414187b688d32cfc221c5fb16591106379972484a30944149443b9e0607940f5900a87cb16742cf87930cfa4b8a1e2c779165d078e3bc8781174d02060f183c5010240b21e2c1e503de3e121d3c42b1cd6191cab081e286e31c4443b436b800255a2198c00122110c7637a870116510c66185966c80d701ac50941e3882e078a174c5bf06e109be377854484373cdc78541ab899a06aa0f0c1b103c1075e07c8656835b10fc40140ef881a) (q (ReplayFast.packedGroup 6 0x17ec656427ba8ee035a0a2c09b20360514a4c8fe683a7026ca4c901a8303133c1c241458b52052c30a8145029642c42d4809b2036014c3008aad216612f40c0857f2a1e16c481f88bd116e0e74103845110be207c1cf90a9214e42640e9829d0282004c13d940f06423ca47cf4181a16612f408a814b2162026c80d86012aee40fc0dd9607023a543c40e8585106a42b4260818103ba08340cc80971f3d06060c0946f005e0e846684145829642c42d490a305ca581c81f83df0136406c103812d028a4d8c7a541458296026c80d82072aee42c40e881450716429c4dc84470ae21484ae28ecd157d15c609c850f8a9a32d21efc14b0b521852172c5a90296185485182e51e96180441388bf0b6a42cc41188510136406c0bf810d07be133c54e8385052a0adc84c9085009a0e34a8394f926ea189485582dd09fa58821efd0a305ca3d2c04d901b029642c43008827117e226440e883500ce16c42bf9577207e06ec08e814b216218042ef84e32ac2321c7cf42e58c02209c45f85b5103e211c41288850136406c172806701fe03e42d890651f3e15fc1068b490b0a42b2172d0b3029642c40e8809b203618041ef82e520c90f7e15d823085cb133c54e82b7063e421215fc2a912a9052e0a5860d215d09ce139845e8297026c80d80530b52184403540d9825a4d8204dc6010296026c83282bf05761834857858701b201ac02880230aba53944bb8f4b0b32072433190a681b3026c15f860d215e161c035855d128d026e30086130c2242bc858816f0b0e026c85584b907be1f8c7f3903f08fa485400a88a309c613acac38f4a8137184c85785870c2242c43008eb701b2119c04d8fe72a020f7c81f84bd0ae242cc7a586332ab2074435d850f03ba08044ad8f9e81370364233814b01360b94acf87932395026e08a81850c2642bc2c3816f0c22052c7cf97a5207e5e1c00e809a8ae313f4ac340d98c2642bc2c3816f0c2242c430090ad096a0f7c7f3847d01b215c47cf92150b62143400a8b81116903663008613215e184485890ad096a0f7c7f3847d0b0e036481f4571824e08249b0447d83ee5e9481f43df8b0e3adc08d950f1a8a494481f820103a23e7c3918f4a8683292484c42bfa0ca0aec04382be807700ec85942bfa07e047c83280d521620afc7a5847d012a391215fd03f20ca03540a58eb7057e0f7c290833d2f7a093a19ec21f043a537c19e834107710f7e300906501aa40fca88906501f655847cf42bf8c0215fc15f88292e7d08d60df80953025073681f80878396035485882bb044e44ec7f38171039a42bc3048233108e212440f922f276e406c0298181046a15fc4d4857526121dd42d884bd096a42cc8568d2b010e22720e6ceb707be03fc07d8f4b1f3e1a2410981cc87bf0f7c2bf81cb22763f9c0b880d5057608bc42288291206406c0e5839f216218141ce80d505760e648db85b715810f7e0e580d504e607360e6901a857b03ec157c8c51f3d09ce1ce839f2abe42a484c8f9f06860ca457342358c32185405041cd839644ec7f382bb29823f9c06a8bd283975bfc21682270726089c06a82bb21465bfc0e5846107ee105c0bb81931d6e2adc11a837b07be47dc4928931039a2b2c20a90ff253250647018ac30dae2b1cb818ab9055e2b147a591af05fe19e456641cda5be589c1398ac322d62ac20e5d6ff01aa0aec2168ab481ab42c411380d5039a06d40e590a7207e3d2c89d8127003a238215dc2bb03d6406a138d0a7071e09c45a29084857707740f781e503e23e7c81f90a9025a0e7405282270726068a132ceb702f205dc0b58171215e428c80d8fe704c759041d083990ad6164433242398d123e7a0e0ceb7022213f43724001a9ca5dfc9ed863f0dc60002099c8c1214e44dc186860a813742c4122903f1be207048538451088e406c81f811f214628ac41888850c2642bcb0490b3099e399a020c1a5034e04cc97d403b89c60aec01d90ab09d6010201dc2bb09c6026c13182390ad200ec857409b83960106ab08f4a8077182415d82bd214605dc15b908500760ac484c804d052a55847a581cb01fe010404d8d07215908e627182bb057a428c0bb82b7210a0ac484c8249044e175406a8fe704c6579ca06881f05ba211c9af8f4b01fe181411c426385620aec84c804d057a428c15b9085052a022404280770baa214441182630d0e09942b495e71fcd099604282270c2a170a131c8511046215445f81770076227485695e71fce15a42b890af00ce18242c285b081370aec15e90a302ee0adc84282b121320924026829501120214131826505ba0e349af8fe71e9644f404d903e8ae315a485786090081032e27181b503260aec15e90a302ee0adc842803b056242640268295010a033407d867f0d9a032c2b846cd85760af4851817705ba1814a64859b1e9519fe7cf903f012e3f9c1c689ac8ae33d2c27590ab0ad242bc304899f00822114856881308ce22746f7850b2751026e07f82951d6e00dc2b490af0c12010404d90ac808312d402095990ae2406c0ee857f2c81026e233851505ca18cc04d867f03ba33ec27194c682b7056c3cb85bd0b411a5e34b898e8d8f3cf43038f668d030d1c2f191350c2a1d2c9eb81850a4e052401785ac8cf7090c120808e8b8f2a542e383cb00a601545f0465983fe1f74a9b4511827a) (ReplayFast.packedGroup 6 0x4542c3823b023e01fc41988bf105e22840b785a9001601bc0448603214e116485882111f3e024426384c1215642b428688968123026c75b808f000215744a381bd1e950226031901b004208ec0ee903f023e002c22384750952133c859406f8b5202842d8855d0962023a010c063203607740e9400b83ba0a5405883bd001642bc0bd802100de018c80d858701220f6c221406f80de5c5c058406f80423f9c058800b215e05ec037903f03ba082c10a821720ca406c0438f9f0b0e181c07d85591052231c422870f04610086037903f011244f2005c0b1001601bc81f80b1077a022404681dd013641940e585651fce008480d80cb003a2fa2065c06f207e02c41de9065039615947f380212036046c14a81dd01950086832806f207e0084058829503ba026c1098bd11f3e1e6407d801d110101be03784bb20c9032e3cc901b02da55ea037c06f01961404858860500de032c27e90ab007a140406a81e11f3e03ec02d80b102ee008414a81dd01360284acc857f09723bcc85785952035078603780cb0042026c75b952f03b3027427b82f70d560b02037c06f0042026c00e82f70a2a5b247ce406f816201bc7cf8f4b0196138c0c98021010a023404d8a8303c2142c0ec86e1133a12bc8d88f9c8197064c01080b1010a02340ee809b1d6e0c3c7cf84bb20ca05dc2a083290a163d2c64695750ae220543028607216242bc2b280ca865330f4a0585130dc90c3e010809b1281032e7f3811d27dd0086058802100df002c832403b80c6406c0ee8a2a8043077414a80b1215a0c3c81f83291e962a0c01d80ff006e013c03790b3056e42142e180ff006e05dcacc91e30c0e208c8578021068101be0588177009e0a540ee84b723c900ee1948f4b01fe00dc18780b102ee40fc03790ad052a021404681dd013642c401d8f9f0a82142c0f09383102e555c06590b280770ca47a580ff006e0c3c54180b102ee40fc856804f052a077430291e5298e12dc01d432980de0ca4046809b1d6e0002194c085130e42c404d85d6861f01bc85680b10652406c0b6833d061e406c0ee958704123d2c7cf850d0b1a20f219ec32900de42b404293ad1e960cf483283850b8712d425990af0ac242aa19ecf4b01fe406c2c6901b03ba0074313432980c602c41de82152dfe4192037d0ad01620ef4194806f00c60cf47df903e867b018c83280d5016205dc85884e3077a0a540ee833d0b86182485789c11c3242ac2b48fe68b87018c83281dd298e3d2c2758585838242aa275c04f007a12ccacc433d80c6419407d8f331f3d01be19490b109c642b405881dd1d6e406c0b684bb20ca0354187903f023e18142c68ddf298e25ec0088f4b00de142c19e44bb801602c223bc447214d0ca6058832920ca018c80d85011e96138c85681dd09f242ac2598465070a40fc08f8a2b257a20aa1c2c0b100c6406c0b6829503ba08247cf80f912c614349ee43298a023d2c27190ad01620a540bb80ff09f2270485541c181361bfca55870b038107ce832870f22763232058c3c72145002e14a8063077a002c7a5832903ba02c410595c108b20c342068ea3012102c6194801d011a0ef40058f4b06523adc04d80010162018c80d903f023e42c40ee816d052a02240a688311056221446183c30f3205242cd812909c6026c2ef86032e164f4c85740b183ba018c80d8fe70b863482005c08901364a440058063203605b414a81dd016242cc15b81f3207e047c04a814d105620dc00e819883e707741de80632f4a0242058c1dd00c6406c058903f03a75e947f3801d1a4102c60ee80b100c6406c08f8193095228ac857882b0ad2207c7f381f3276d002e85581d321660ca400e81dd0976018c80d829500160e14690811929123f9a1c2d01b0952348485783418aca3f9a005c1dd00c6406c0b690b109d6002c07c8f9f041240fc08f8095273611dc9f18bf486530224107c09b2521074e044809b2522018c80d81d3023e046c81f97a51fcd074e0ee8063203602240468115070a426415b9085049200dc0b6829500960534418882b10be22144fa831f07820c847f383892f4a0524853903f004e111c04a90a90fe20ca42328f9f058242b2031c17f028a045404d8a172522083c1068f9f1fce40fc08e85850b86025c85481dd03a620e441d88211032050403181732a6e0d0485145c3a07e3f9c04d8eb7037607cc00090b08b0b3f9c25884cd098e130485790ab215a05d4232850d0b0a124c45485b5903e00740a04443856e42ca1efc38b214d074e81f8f730331052e18a8d1719f2286a0a2c1252911026e0a2809b215e05d40e98fe6813705140a5906502ee428c04d901b02e23f9c75b86d4829708fc2da85b707be3dcc0a590b1207e026c80d964127923f9c5dc81bb088516d60a2809b203616dcb208fe702e60e7485143df828a026c80d94991fce05d485785b70136406c0a59577061f021c832414582960f7c83281cd0b6a18041ef90650576052c06a830f0ae205147cf45b587be419415d814b01aa2afa2b8c0fb1c7e368a187c14b07be419406a82bb157e0c3c0a2c09b2036051485783df03061bc4462430f8a16052c0a290af03260f7c83280d50576026c80d86011f3e088404b8da30a1a21148568835100e165418781990c860ea41ce8013213207e413f43df828a184c85742e5992e))))) (q (q (q (ReplayFast.packedGroup 6 0x1de434f41f380ae014c6f141e180aa0144b7e41d3802a0d0c27d8ae6839b0774444805100a6077a0e5c6d909d22b9a0e1d3d7261215d42ce8775113907062fe8d9a83631de44968654835f41cc0f2904e83532ecc5da866d175d065e99f91ad05621e4c38896a100f617044a2413f923a087a099d1130aa9048e0288057305260aa090c59f070e1534bb292e8802f12dc3228017092d035638c917281a341a40f290428197526439b85a081730a9415487208163111c05d409b820e1f82043c0a12f7a2b22041c7bf0dbe1afa03dc8d105e101be3cb91f10522439c389942f05aa12945548aa702c24d3a031c1b51de500ee39e8cc8804352ac385940a802b005483280632036002c01081f7207d0086005801520ca018c80d8eb70402080c7cf90a90e4611f47a58fe70042073c23b4021802a4194031901b001608047cf847d1fce046c10190a90896428c4f1833f03f2111c1ef93fe80170054832800b013600847f381852521008600a90650136002c9888063203600ec853806f1e96073c0108ab50716428cb96912f089603dc0838f9f0126196484c824b292209c468b95cb17aa2aca037c03b214e002c00a90650136018c80d849d2146046c51585cf105500ee00a906500c6406c08d800b01364c4422890a3145620c44158885103e0c7c842806f010604cc00a906508a2111c031803b215e406c08d90a3095242cc515882f1062221418f908500de22847a5808700f63e7a043c01520ca018c80d811b214642a4515882f1032026c04980f90cb255d44f490990a160c841258eaf10ee1c9c3289703291901ee005801520ca026c2288063088e471c988803b215e406c75b87010a2e46a428a850b0b3e0bec856858725de12d424c8abd16da225c32180b528e642ac34c8d0080df002c00a820f20c900ee00a9065031a002c1074015802a42bc01d80b10aca3f9c0438f4b01fe01bc15d8d1d04ba211a01dc015215e00ec81f80b10aca3f9c0438f4b01fe01bc0058265057602e47cf80a512b642b403d901b023616344ba407b801600ec81f80b91f3e029404d8015215e138c3ff810b01da13340968183095a0a1c03d81a28173021c7a5806f007640fc00a90af0016099415d80930172406c0969405215a143464840b9810e3d2c0498015215e02c42b28fe701fe01bc15d81c3276e2f6c40e88130bd6035a058c03b039902460c492e3074a02ca043c03b207e021c01d88c7207d01be01d903f002a032c857403b80163adc03780ff01f600ea037c00b0576026c03780d5158201bc30290b080df005485785651fce0aec70c403b84723d2a010c3151cfd0056113800b002a15fc2c3901b2c820084720870f0c320e4c36440218016181c15d809b1581005630385a90016099415d809b17460054856859f096a00ec36985b101fe03ec45a8f4b1f3e229c0e093972156142c44b40158c0e026c15d800b091a2b0404d82bb0c0e002c5d185a904ca3ad475880d50076406c01081a91af2157c2b685a121561ddc3c7879309722ef45dd85b1242a22dc00a81210246227c23d97df0ec24ef2010c0d5044e008201dc0d5044e5264010c0b11c81002e04d8eb703ba0084832803b1f3e01bc80d804b02d6002c85780911e9600dc07f80b9207e029404386070b0e03444a082f7058213fc27a84f90e1a42ac33a84b906761b4c2d881f3117607e48f140d1801642bc037802120ca181c04d859f014102e601d8f9f004241940488f4b01fe02e4910800b215e01bc80d816b03ba026c08f81b10456138c4a090ad027e5482048c091001642bc03785872035024601d8f9f2ac2024441988bf001642bc010906500de406c0b581c10a0242ac85884b90c1216c205cc82b0123002c857802120ca01bc80d816b03ba161c0a9400b80424194037901b00763e7c00581dd118a06240c78fe72146046ca608831105620a4442881f108a0c7c06891d3210a429ca548f4a80df00ec7cf800b00de3f9c0be88c5215e0084832860701360242037c03b1f3e0084832813900de03fc7a5809d12be0084832800b03060af2037c0b900763e7c109903f004241940d7806e81730084832803b1f3e084c6dc903e8077065c2bf802120ca00ec81f80b9010e15947f3801d01f607740e58fa52035072e0b181978172007401d903f0042065c80d821504e5065e01d903f0042419404380b90aca3f9c00e80cd83ba348205cc02120ca007485781790c0e368c424922f108e48844228813007640fc04385d501f6077404d8eb51d62231c7a58093017202dc4a895750db60b0c38288ef097216c42bf80a0819703542b280b1918e1c3a048c163014102265ac8152807703340108193043a007401d80890042419404d80912be642c2048ceb70ade157c1b540898326008483280fb03ba3f9c7208089103e211c68e40899fce0084036906480df077468e403b8042064c06682208043002c03790af031a0abc03790af031a018c80d800b0042163485681151621008603790af099a002c282802100c60334112901b207e047c0ee8057215a1434044882f0076112c851408990322284aba88970b0a3d2a037c0632036161c0b7800b03ba026c010903f023e01fc4158833106e22fc11d81150112112c03790a9044a114430190a721620f640cb94e71e950226851809b03ba018c80d8021207e) (ReplayFast.packedGroup 6 0x25c41c8198824b184c092816302bb05fc9484125824a55dc0bf8165041a05747fa8ed309da1d5a0aed3e302720574086821d1ba21e2c1e689091efa0adc946415da09604747d3809703ba3d5473c824c824b55dc82581251fea057413d8249020e5ff2124cf55005e3e9c0fd82492aea142c28684f084933d547d380f91cf200b440b88150492488485b8d6d08aa0b745a282e084f755dc825815d1eaa02540928ff51cf204640ee820d1f4e093607c8b33165a17ac13d415d82ba17fa124c821023205cc0a0410589861eac3d2839f0de611bcada40eba16e0a842a2908c80933fd4300861106ae494200bc1150a921c74ab08f550a2a431c2c6804b0a163b4c08f81f7029e20c441788731142225c8608105216e005c3aa8048802f142c28a90c70b1a047c0fb814f105e228444b90c11062217c439871d2ac203ac0248a73219e0aa425b80170926126484e84630c8621dc28440499eaa00dc00a8101054a0afc1ae8049219e0b8412690ca820b0c5403b90cf002a0a9c76a40c782ce05b402a83c7216d02769af82dd013a041476980c705f20c2c846869d29be18c419083610666433c67d87f3213a430486382492c1a21349fc45859da6040c07d90a70adf3e9cab0952f0dde13dc17c869d0672537a2a2d0b705360aa484e977d219d1426af694ae877712d425c90c708ce430206ec01d1c61015e29192a900ae1dd424480dd0ea215e426886e7290e1a6c2e6817c81bb0d6404580570dce1dd424494870a424aa4880880501ba1a9434d950304f10d6637387750912521c954817d899e149402a40578a4614242b285e70dce1dd424494872552440427184cf0a4a140434d805700aa059c0be8185077652442a287c31c5e1054bd785111d96399475d8e931d8a392c6ee829b09720d622a2d1012552037472185210a8a09e206ec4d70f821c5406e45098dce1dd424494872552135c2848523022244c426780292d561a6a2aec4fd2ac115663b695b6838715340e140218222131c27e8021295614e43724555aa424f9c2c487fc8a63079455f451f898e045c01a42658c1e5ff2126c4c904ca556c31b82b7006209341388e7129d11416bde8b3f16425ef42f88b330bfa2afc48a8f5a89f716dc1c244ed8b2e1e2cbe244e98fbe39ea05eca71017913163ef8e388977107400344ad8a9a0484a4c81c286d318440354079847e499c616836d06d201e2254d2e30765125e26b871a85cb0b945c344818d5e35da13cc27911c511f626b91450ce90fc610283f088f70fec963447786f6529a23ac7972615110e03d88e288831bb47ab8eac856b0b3c26f867485570aac15a4355b03a365213cc01d1cf506c63bf841b2db224bc46c91f50d961a9c3af866708825a5cb4e81b1138609e41aa84b51165101615e8bd685e314ec178808503a90f7e3b187792e510f66347813e85231ae4358810b0cf9086e70f886f07961e2c211837d28aa1f0c10d845f055a0f443da95d72bd6068c397896f0522221a10dc3cb0f16045410d43d1830609ca191c66d00df097c1914023804601ba1d3c0230c510e560118648870b008c31c4341804619ea072c02301c9020e0118082867f008c1d3433d8046147a19dc02309d901ae011806a817b008c05e430780460c1a18fc02308090c560118a38861f008c262430980461412137c02304dd0bc601186d08587008c1ca421980460862160c02316950af60118c4c8577008c55642b180462512157c02318450a0601186fc808f008c0234273804628ca138c0232b25099601189be8087008c021425d80460a0211cc0230d8508ae0118af88037008c00d42258046169210ec02315dd085e01186be842b008c240420b80462a9a0f9c0230a6107560118a9e839b008c54d41c5804654aa0d1c023152d048e0118a7c81df008c53c408f804629ba03cc023130101de01188b880eb008c53340738046296a02bc023229d00ce011803280ab008c047405380460f42028c6bb0349009618481c48047253400e897f00f224a402b805100a601cc2cf81dd129a009401180550a4203bc0d281df0c2244d4a34934b0e7a111c03a90f3149e01dc51385dd14f503be02b805300e6167c52785fb1501015603c805700a601cc2cf8055024603bc2fd85ef150d03be52885f514c101e602b805300e6167c52785f9148901d64a68195141101ce0ee807500e650440e6407780ae014c82a90530b12403202ac20b042a184c02a820b00e6253403b8447042a068c02b802300a2014c2cf85350c220314b638403081601e450180ef132901e64a6805700a607cc0ea8d2c80ef0854300820b288e068c3e2894d00ea01cc02b805300ee01e4309852b0b3e03844ae898280ab0154012802300a2014c0d280bb12fe015610a8601288e068c3e2894d00ae01548bb80e0842b082c4a6807500e6083e00e82448417008c012820b034a01cc03a807700f2371c213965e84170144029821d00a2014c0ef897e83c31c2433a41a3834629ec20787d70e7a1d1421192348347068c03e8a7a834707840d18a1d138e511c4fb8aab155e1de463a894c834707844a68025004600740d194471412253400e820b12d2272c2fa85fd137614ac4d9420b93b629d44a6801d00ea01cc03b8079041624d44c1420b929a007403a807300a2014ca24824503bd078621581e083f3)) (q (ReplayFast.packedGroup 6 0x20c4442882b000a4084026909d009e431c26080772c1242da027c6450aa901360048115030a0014810804b1da637cc15684c1218e11942aa87f10c86091c1498335065a0ee43994043812e0014810816f105e2064415811f001204540c2804b1e1e0c8402190a70346433ca89908d0566015426384c12182431c01e84650aaa0ffc3f88643213a091c1494043800a40840b78819001204540c2804b29de42740c090cf097a0a9ca8994f90c56423486087a31ea9003e00497a5001d00463089290801f0044860800f219612e4002902120961f8c2bf800f21960014810904b023e07dc03f882f0b3e004486084b902de00240c2804b1da6180430190cd252213041848001052a3d544e6862b214e3e9c03a82f6801f010c007904a808715948668005204207dc08f856b220616e42db8011218215fc00481851da6175c2718115018e053c415889f2b4e431c2c98756802315a4002859f097e119c0048ed300223d54086856d09fa56749b493910916048401480270dd2085c3624011800a432c2bf90210ada4334007904b03ee08d2007d7a5001341bc0988009001e520c547400f966600242db906f0012001481081eb02d6003c008802f024e567cab3904b151e3e9c2858570802300240c48148801f00242b290cd20de05140029021218e16340319483209500261c2800507c2432c810906f03d605ac5d680a1070e00242b690c109720222004d06f1666433432e81b52096027cace92e8800b0494002804f0012003c0b29640801f04940128009024a0e140278005010d0026008804f001200140ba812520de010c2668bcf028a01341d683af074242fc84e90b7053605dc119884500da204c4038ff5001e15a42b28fa7218213ac863851512950136092906f000a010c2668bcf028a060c008804f00123b4c0348231009a01b6423881f108a204c008804f001200140ba812520de53ec036800d2096035caaf8fa680d3060c092906f1da605c4026c7571fe9010e2e5878b0022013c0048005024a41bc7698043073e0e643d580530f52427486780f7020a02cc026829d218e3fd425b803907c9010e3c5879900220024092906f216e3e2c853876f0306010a027c005024a41bc76986010c0a181c86690cb099a060c5e7876f0aae159401284ed0de6087485b4011800a049483781dd03ca54c48254009800a0494547801d2a6100160278207000a431c76984c102220ca4027800900221404a4c8574809f049483780092196181c10381790afe004486084b90b6222d44098005218e05d47aa804f0a2a042c59196130791013e0ba81251f4e5b4caba4011824a41bc00490cb0c0e081c00884fd09f219745994011800a431c1038941040e049483780092196181c0274005824a41bc00490cb02f2181c103857f02ea123425a85b1116a22dc4539221112e124c860801100d200144a18d7880d341bc27184fd09f23d5432e8ede800b15fc00490cb096a05d4092906f02f2181c2d888b5114e124c23188972182126445d8069000a040c07f80fb214e3d5404e8fa680d30a5433580eb0a3e433c00a94e9053e4232027d6d302c62eb2004c12520de3b4c0278009020603fc07d90a70ade3d52027c595218e15fc0ba812520de3b4c0bb8171216e3fd42b282630ad243340ee90c10c0a225c00e88a72e7d002615f8595218e013c2c885970afe05d4092906f1da6002430290cd0aca15842b18ff5004a43041f68665112e22a4453889f0fea259414a80690c4a20448464009857e081c0b18183024a41bc7698bad2da607c40f288c5217e412c14a80911fea009400442bf8b2a431c103812520de12cc86085690ac20094af990cc849303fc2c28f54843b1e640c1812520de3b4c021836b002a42fc0f88f8a840f049427d4145820603fc07d8145214e3d547d38521013905d6103817502c608720bac125070a05d210ed499024a0094103850b0b2a431c2868fa7253e1c5c151420782ea04941c29499024a0094103906f2a6214c48254207824a5264285820704263e9c28690c7004a130425792f11eb5081e0ee81750c02049483794991fea142c8258191023a0514a7d417582ea081c050820702ea526409285eb0be200949f18b30840f05d4a4c850b024a081c2f98025157d081e0928bad173223c4b694175824a41bc0b181752196181c5d696d303e2079485f904b073a13820bac1630a163b4c2ca90c70a1a3e9c266870082cb0e1405041459da6040c07f80fb214e3d547d3956129be13dc28183388263181430390cd0aca432a092c145026209248258207024a432c7698ff5035605d408e821d049a0504410816484f7145486341658492412c103817f2522077410681651f4d09360008e78843b3fd482590cb219a094c301821c8493081c08a8a16840f04c4092817f0c2209248258207293204b497193631eaa0d5c86586111fea05d42ba81c30a9a11fc27181f30a421674ae982952b8a190c1448fa7213a56c4406882110b60504009827e849318440c982492932094a124c61102624334300812521960874a4c8ff4843b04e4b038827038622641264131824a432cabb904b043a51bcb20802f02623fd412486010c2243341299607104e226465a824d89c6177a124c15d043b55dc8258125041a3e9c0a2801d1fea04748658175012e0774adc814082cb) (q (ReplayFast.packedGroup 6 0x8b203bc04d048208fc2298455089a43f41be83ef00ee0ddcb7384a9092901de22991070d6211341be83ef29160134120823f08aa0dcc17880772dde0eca03bd2e30f2a5962036cf59039e3fea034cabf15ce106400290b91eb23fec7d5805b160a2d7c63b8037071605cc07c86550df22c1ca8d892f0d96236405c4067809a090411f845302261154226873d0f2e1e543c8887707624b8ca379359005a0d24b0f93490606019a004cabf15ce106400290b9213e413c7ac8ffb05360e2c004406780ce2afc5738419209e07ec7d5406780ce09f412c820503fa3e0a033c00504fa32143168c4080c72ed40ca8ce8809b114ca99804c80c32fb456f40538a3632a2026c35f08a601348788510809b114c000400b803a002c77c8688808716dc090400ba0b2002c79340398a2e1cd4148869c80173aa4083800b0422010c3f086130071010e083821129321f849b38433008616dc12740438242093a01cc00b020e3aa410884470086526401c87e10c02145402684b50fc5013ebbc8ce6809b43140de8f5e8017002c869400f97d606545b7400b9d523c9c7b481bd001e00dc0c28107003a52640a487e1204e009c08c845308a2012c0fa80ed001642ec152810102da28ac41791e309621fac1a040498f122832021cf65037a432201ccf21037a407a012d15328a1005e34e94de801304740db93fe80030004002824920dd001600080171f4e03f485380f91eaa019c02190cb000a40840048ff5023605a41f096c700fe20cc45f8025219a5dfc1818455251a1882012c6030b61005e02190cb000a40840048ff502363b4c00b87230d12558482581dd07c201fc415881f2c0e140486640178086001481080091fea0f8400b81dd0412412c73c8bda802f00047aa8101214e019c02190cb001200148108ff502363b4c1f0804908aa42dc0328169238e1d5438091a9089a0bdcaf48517217e51a42cf86cf04060f6c5d58ba50dd62e1421a8ba88003005c7d3804f0c02010c8658005204200247fa811b02d2000401290c707c25b1c303860300fe41bc866882b105e20cc08a8653103e22fc5ed86211eaa018c2d9862b077e0074b9690b6804b005c7d380432196001481080091fea12d44de4001802e001402190cb2042000486385890a163e9c0048ff5004a5b1c4b640018a16005c7d3804f0c02010c8658005204200247fa811b1da613041f096c70c0601fc866882f103255d40008f54804b005c0278043219600247fa8005204216ac01296c717b5005e02786010086432c7698069002e12c425a827b0e01005e02190cb009e01a48d4810b0c064334303906f000a0f84300902100123fd408d81690072012c036850b0a2a145c863859f009a126424988970c86118c86084c709f2014c09994af002e1fd436e904b1052018403f404d808600141f090cb204200247fa811b02d200e402588a9114e22bc40f88b5106605040a185b300fe013485b83bf0fe901b60048ff5000a4084ae29397209639e40fb8bda80d3010c865800507c240840048ff5023605a40ee807f0b6a20aa029c4c700a5018e002902100123fd408d8169004a0502029c29501d6062c02a404f808600141f0804e809b077402680052042080c029404f809e009402190cb000a40840048ff502d216c466288b4804b010c8658005204200247fa811b02d212e425e83bb2182433c012831502a220ac40f8063251a3f12031d4e91b0a13e41ab4053889642fa027c053008600141f04043809e010c031906f028a1804002902100123fd408d860d28764332027c04f00c7184c021404d80123b4c344849080871334021804d000a40840048ff500c641bc0c68115019a0912031c043209613340268005204209240cd404da09600247fa8ed3049a094a021c009009a010a030c1dd000a408476995c513c6145c39a8203217d014e002902100123f6c7fa404380a60454021857f00123fd400290212ffa07745ed4053808615fc0048ff5000a40845ed804fa0de00140f59020808700240268043009e0d2c94a94711c8d013e004804d0086013c8378ff5000a40843b5910511d64a744638eb90ffe3d542858fa71e0e4eea027c4cd00fa4f4a026c72b0049010e0048ff5000a4084021804d022a0334132404d8086021c4638f55000a40840048ff5023605a4837804d009e07ac86385eb0282207440995751f4e1454590404fa0de001481081eb001237dc7fa404da0de001481081eb00123fd408d858d1bea550a021c0052042433402190c70b1a5ab2021d0cd0012010c8378605010d010e266818d27a6045402a876f197e0c9465d40098012003cbd2904a801f001481081f7000a408408f8009022a003c02184cd018e0532021c0052042432c1f0807e801f20c444280432196002408a8185099a015414a80052042031c007954d0f32014c1e190b680870014004800f030a16a402190cd00220f8400e8b2c808720ac41b8005204205bc0218fa7009a430425c804f000a408430087e2809f227c41b8ed3009e3d54a97956103b2138cad390c6809f0014810811f012a013a026c0052042047c2ae8f55012a0134866804f837e0662026c4c70012045400290210c2213e400b854080870014810811f001204540c280970086018407c80fd1eaa429c02690c1098e13f42cd8054809b00240c281a3219e) (ReplayFast.packedGroup 6 0x29e00280a703be526400280a7010211140c840a7823207741b3837501da44cc0148027014e020c4b84119800a0e5403540ad815a1a3208acd370bd63552089c38b15f5043e00e8575031a4a44309857481f31e5c8bc400b8226187423480f90bf6093c471800b0a42025cb0d8d11021e17747b4400b849e238c29088e3012e044c30e846901f217ec68885dd28aa33b427981a70806002c8248f87040a07bc82684472061044e94a80f90bf611a44718d110bc6003a07cc8e3174203e425581152892356207ccba101f2045430e40f99742356c471946100fa54cc66d8d5708261074089970501f104562348ba11ab604541e286f50d96162c66d81190816515408941199ab604541e2800108d21bd45d086cb0b16336c2068115078a1b2c6ad86f508d22e8412781130976336c07c89f91242246446c90eb0436355c3bc9715189e15f42bd8d52822b093c29588e282272dbc60e85fb181500fea48803e819b0334085d7bd167d033606685e116661f7c58685f5157e10e473d40cd8bce2cf406685e116661f7c56c8b210802072c2fa8abf044a39ea066c5e10be22cca064c90700ad027625381970b3d01665998a57058217a201fc65f2c66196a007d62709c6003c113803f001e089c0858f26805f1dcc3df8759005e131c01d403fac9a032456a400fa5be003c2ec807d051a50a41fb840f00b200fc04e97bd1af900fe00e8b6f170e2e3c5d781a9016a0b1499d9273007d02763df87730faa1aa43a7809d2852016414692df019a2f5460e40cd803a103c0d383f700fa02d40668ca3195231ec656866d032a3cbc7928693088e47ea066c0b5003a069c0898d8719c61a043de82c5019a0654699888f1b9a1bdcb394113816a040c6748ced0cda4ab4b8f8c3e82070b1406687fb007d027602c87730faa1aa41468bd51b290166271961b02061dcc3ea86a92852103c1fb828d00fa007496f805916de2e1c5d781a9016a097c7b594411e8501663bc8059182e2fac5ef86f508ed016605a8059013a3604651970519c5027605a801d034e462c0278f3080b3105c20e809d19c631ec02c8b24820750a4207807d003a4b7c6548ce91832360c04c841d1769003e081810b016a007482c9461001d042e00e9429020b103c0d3410389c614fc83d402f829200bc2a885ac80ff18040d382db0b3252bc9744049a64a04140248007288e0f2c3c581150dc601fc93f8ae7003a042c2dd81190ba2040c0978cf28207044c0814119803a2eb463885fb18a1045610d807d082a040a082c21b079601f42158115082a0252024c07d0436012403f8415020901260908601000e1b8c93f81190092048c08d8113888e044a091d447187617d45bb411b800e1b8c93f811b043630fc1fe80008093001c371927f0796012422f4121843601f4044c4150111046e03e944718f2180408c85f516fd04660039267085a012637180070796042c573801d009104561e9842b152249e4157843680ff04141e5800706421b8c93f810b0226171c22380490b021334184404999e605fc3c5812f048a0124086825100fd044e003926707961e2ca23932b21f6238a085c3cb0f161a447be4105a64a040e1e5800708c2171c04a842d309d040608d8b5c81f31f7c17240f788861a5a079c42115c903ae51e874c81af00740f640cd87f2154a063c01d0c59030e26c942681731b0414840a18a9a056a04bc60d06d1025622c800508b5024667c8486810f0dfc12b407791921a82036c0fd1bf501a609180c280cf153c23840618ea61ce2018c5cb0b9a0152003c3cb0f160e9a002c09108a60014003811308aa11341a780970062018424a8c7f17860ec404397fd157e5eec03680bb066603cca8480ed00d22b9c38884df014e144420c8707140e0dbc033809480db11542298031012e113424a8087034d019e85c8389211d01860188113000e1f84bfe9311238e025c229800508aa113463f83b1010e5eec033912921e64a743eb934900d201dc18c8061115a014c669897300da073c7bb90071f8207fc5df4067800e044c0188455012e113422987e12622021c002813d06be069c0044031803a077404b8453000a1154226849518fe0ec40438031225201f4879929d0fae4d24034915d063222b456f832119a6019c5a690971f6e1da47b54087a91643c43344031812e1254184844d08aa0ec40038b3308a600140508c7700620a4c2f68087165900c6018802905d21312050c453000a0d7c2884097800e025c05081631cf502860bf80072661027620e841f187d025e0bf80070226083a043c54d0b72127c2d1407788a644a403e961c80d3114c9a287d706ed019e89482ec809b1d144c94007800e02742299533012201dc026823f089a069c00080098ba6021a003c09d08a654cc0488cc100ee013411f8455089a2afc5738419000e0acc0338341168212c41b78303060a01a476d89e326ce1acc1b88008800f024403b804d15ce08fc55f8419013a114c22a844d012e001a04ec04d0482115422694990292125463f8bc3076204aca154007812201dc0268ae7047e2afc20c84532a663304226834f127232a4583893d15ea2c2443682c70e0624bc002908f000e45a4288832b06de0a5c0d88b02812f0a3c5f94095960632a4584941d15fd024622693c8811314440004087a09e06e47fd407f8e7a)))) (q (q (ReplayFast.packedGroup 6 0x515406540cd98a217ec5d640cb801e032c5bc8b7d01ae14b41a640cb8bf6313a05ac00f18b217ec5bf403f8b921714047401180223f240e88f30805f1dd401f400f805e003a01cc03903c50266b1881a5025a0b2a046c1830119020e868860720e500fe8808383007d00be3b985e5012e4a8c1a3802f010615da046c78b0e91021637a82ef0e3d01fe5db81c11a7501f626e803280f7080c0f8901680c7080c4b0402f868e178c30a8185005d005e18582f9002d014e267876d0d3a151a020c00f019a17a2007d46100a6007400780631322010400780778fbe09e2020c053003a069c03e807700a601ec020801f0f2e1c7400e84130f7e1dcc2a689fd0cca032c2ce804d2392128424d87d30bce359c31d808526221a2a020c053003a010400780630ef21f7c03f85f50d5e09e44c88b870dbe001c385852f18ea1cc42678b7b080a0284948407f80a60074031807f001d01de029801d001e018c03b807f8bea2e3a03bc00f00c6014c03b83fb000101de00e85f5170d01be07b8bb080c73384031800f0ee6014c00e8bad11da10746bb8ca10dbe2294bd9847b07f64a542ea8c11111e3414162809909de35ca031c00f00821de437a805319c2018c1fd8ca080c700745d689f3294d014e02992951635014e3b9946100c6003c3ef8ac9001e018c3ef87bf04f210b4012879702c60f640294063a5461414a30800f00c62ccc2fa806f15f6018c55f8b330082003c3bc8b39161a51c41fb886515ce0894262406f80822bec007806316661de43dd86f5166a19b48c588e72866105c23988f91192233403b9463184e152c2d484c5077a50842fa848322fa2afa031c00f0082512457d934516722cd456c866d0dea1d8c037400f8216003cbde8773268a3072007c063001e5ef448b82dd016a007427981a72efe3cc2031d7bd252a3442020d2950081014e21680252375010603e8b3b28c201f40208d790ee64d1403f8ca9003a014c031980d255a33a403e837b0d2a0f8c4488841011a43a45da408d80fa306203fc07d1a1901063b9934500fa1f64a9985e3068e4a8c65483f7011a0074007804100fe018c66a8d1b172e21d412f81030272074481b8e011a45023603e8b3a808301f4b13800f180100960128041085a0252020c23b00820234048823d0f2e10f2020c23d057900962288091059a08fc00e84470afe001411d823d03ba005417e8c29004a03e402084c316220aac0d6828915ce034c193812317b6036c80e41238e763dda069d02317d23fea056d08921261e6c84b4091847e058cbde827880db001400a405f8de6088a022c3fd161900d60568afb047e2afc225824308a200140008edb006a04940228e4900be52640c397a50176009c344814b01d9017e228844b15f600d400083cb000a090c11f83c7024a01145828edb002a0af42588abf077a3fec1c881230296017c7ac8d1715ce2d7c04882e70e060d4c7d5839f05d6034c5b4806c824708fc55f844b000a1a240d38122808b0f1c55f9193088201149d68122824b54cc044403580020f1ca2a9107006a201408ccffb071e423a056c23f157e112c228800503160004056945521e2518464780f2815b000457d83c707962afc1de841915ce0754a99851116be392458280ad2cae0b2420e87630232242c672412381760e7c0e94121a9322b52075c5db157d00260c58008813f1e6c85d4041803a2bea008c1bf03763c72004c01d08a2002400895c10896027c020401180125e94228801d00220d5a004c009078e114400e80eb093904661a19615068903ae086801d002207cc06280270292094a004c4510012000202fc4511a2e0c54b9e4009889611449ac800900be0f1c00e800501d6345c0228bd50ba6150a075c45126b2007428895332521017e00280ad00be517c288400988a24d64225801d000a041c12280eb001202b4a998510801300742258107048a0464075845101da009c0a49359003a54cc0044119a55a1e44a91936681d7114400040ad85920c6c356814a814f397c55f408388d615d201ad13b030e04a41f74019844202045d64007806a0dcc0288019000e001476c4019803211141b780052c0254bc110837506de4bd4b36913109b61b84041819f0a6a1a5a041c7c103c1006601a8373000a0dbc003801900a306241394035800e0014a23836706ea295c30a801d175a057ca4c88e30d2e148c0e1400780a2511c0538601000e25c40828a68800f014405386010bd2511c2918a69000e014405386010bd213e42728533063e13d4075837306ea15340aa87b70b421cfc01a80830241029e05381190159046e1e8821e820b16f42dc807481d703ac00380051cd503ae00e836f000a067ca23833b0d2d0146a23836f003a0414028801d01d6103c003800509950416075801d000e00141b78535020a08da075c007000a0dbc0759461232659b406e40eb800e00141b780eb2c020952075c01d000e0014a23836f121e01460cf8696800f0014a2380a7003a1594035836f175a01441b3977f2bd6046c0538005000e0dbc3638299079214a4741844f08210146028801d147902b600e8bac80a31cb43948127003a0142041c0050e5a1ca4035844501d61a3405684f516aa109c0ab80830bd103ae1f5801d01d504861b7809507d21a32053c1dd014e04640d39461237217a408dc5230d2d) (q (ReplayFast.packedGroup 6 0xe2029c017008a001407e8065079e036417a830506da0d7c06883630566031c2228001089239dc8198101023e1a747ea957b01e2014405492bf070a014a07ec3cf01b2005c022830305ba031c068800501fa3cf4819811f1ada484451540fd81fa066c79840fd9d2200364239221108a20a405b800d1455036600b804506060b7400280d106c6031c80b8f2301fe03641178847244202dc9c68093201e0f3c7bd40fb83ba057a06cc42b085a001472f810902bd005e00b8045888a0004211814e802f108c06884450002031c1af8045020603640998e8b01f603fc00b40fb879e049a06cc10301a201140bb82dd018e1114000800501b210b409990191f2a03f40f380fb0b1e08bc0ce813a81b3040c068804505ba031c06c413387122bea081c3a901a201140bb82dd018e11140008dd52932040c6128fe0808b0b740688445000211240028e7720c20e241508045074a0ea41d69063026602cc9ba9079109e05ec30b404581a2001480b816d20c20a84222800107120b7406383c110fa21fc414884f04c2004c022815082773e54a9a8f4281b31114000800502ee04ec1c482a1078221f443f8829109e098400993ff01b228ac7e0413ba0323e546f38fe082070e241e0887f103e213c0814133a0c2418c7ea8a530b7e4dd200bc0171e85049e80c819b2071040e1309375002653c47f240fda0c240647ca82292071031e222800502660f2400e80fd03220004211949903be031c08181268267108c1cd40d1888a0004224800520d203441ad81b30392410c4638f4c81fb0cdca7640d18892001408d906901a207bc07e411b885a2afa07ec3cf1f4503be0c4808e81b319dc7ea40a7804a01e204ec8e3013a1a5a050c7a7209d02461c0802d0f2e21ec1424075820e0834c0580ec80b3084c06c4019af7a09e40028059088a04cc00c80db17590066227826b000a016422281330032042422785b90b7a37cc06d8c291759016602c80750142007c04840a180ea001452b80a106be029c5078eaf09fe125c09140a78142029c07740a180ea113c00280a103461ed408b8a5700b20d3c1fb80d72552046c43880fd1be619cc5da91ad257e024430382d88237023c053c13b293206aa03ac005000e0dbc082804114ad016603a801d000a295c00f844516720dcc02c811a80eb01d42de85b9011e00740204075889e09aa02cc44f088a0014003805900ea2b6c053407586ce0dcc002979b013a10c202cc373000e00140aa815900ea16e402c415586ea0d9ca588007088a00144d04133888a00140aa8133175a03644db4155888a001403d8133175904ee260859e82670074599408d8c260234012984e812312046ca408d826601e43e1954d01221dbc0464091826601e4aa680911c3d04ce00e8132811b023470f41338c26076a074c2051f1101f6074807c823b04742958b9a823b04745d097bd0bee2ee208ec52b012e047427185b70959047629a8b9282070fec0814119812a00d422e408582320002007cbb32f7a003c042850b012e0472042c7450eba1dbc3ba8bb9170e2ed436586f703522ebc0428db10646105c2428144801f142c007411d8b6e4c24a4c8042821f187c5dc407b80f6128a070c43901c101e60228b2c807f00fc035404582161e040448b0d008a0f2c097807906f22bec3b383fd27261a7c573841d06be2afcbb4813280f301143c580890bda17ec5998abf047e01e4c0081a324cd01163c08b0d021e2b9c57d804510c9043e0978089021e5dc408e410f821e17b4599811d0f022c3419f831d230e24ac3518afa821f04cc0448b0d083a2afc19f841d157e5dc4b2b812f1672043c2fb8b2a826717b4599411d8bf62afa08ac33d140d0116022812e82231dd42448641050215ca038d1f511b25a5cb4e8277069e01c2087cb370cce043c47c8656821f199c36580850ebe2334b4883bd11ca5a5c13b86670dea1eec20b841d07622afc0b18b2d0b060f5c296410da8aa04ea07ec001002a001422280db018b57fc4db40a3858e106c38187e480b7339c1bd8ca6808f5ef473d402b822a35da010c25315aa004451d9369021a558400a82dd061a0c4c17f80c500b600ac051810f00423be482c90051f6a42543a0811d01fa0a7c0238111031a386c2b384c9038a1894a828267217621440b995f48223401477c90e11f2612c425a930d091643743a1855922a10086008813302220082023c38d001242ea010c01115aa0434062802b26d2043c01084c91c3609c44b5954c80432b5408780110042004456a810d04a64da418985390e824f5c8e4810f018a009c014802b061a007465a84c7295e51bc0238e0d05760eda088c1110b6e070a088c111018a009c0aa85c90291055608880c5004e522430a40f5a93200460088ea8806b002401a407f85a603d2007c00f00fd0226007808880b3003c02c414f801e1442079c00f01e505360078e488297003c0d040e1801e03820a2c00f1d65050e00787da8283003c5af413d801e2d9209cc00f1cc504ce00788088263003c632412f801e2cf2095c00f176d04a60078cea824f003c5c84125801e364a091c00f0829040e0078b8a81f3003c65540db835e07c40fe903281af003c2f485b700d5034e00785e8819b0294065c127034902d605a85ed189d02d605a86cb0dea032c61f858b16f5032e05a80cd1982) (ReplayFast.packedGroup 6 0x38c0b08bfd057a01f4019822708e6115c877801f00822eba026c7190f2e01342ce851d0b4e060c26688c5050e08aa026c719091a126c32582770455004e5d8877f0df6186c025812b170e1d9c5d687df0f7205145c7837b27261a7c5bd841706be0b2400987cb1242247c8fa92310a961a5c43587192ede1e5c1a28277050e192c246859d1b3e169a025c7df0d2e04ac5c38bad157e1a14490925b28aa1f7c5b7807710f62ec4323980d2de661145d740498e3201c2015c71d0055003e38e800e802f047400b40458092005a003c007002d01060338016807f36b400b403d8e3a0f7201dc71d10e100e63558016806f1c3400b40318a6a005a017c52b002d00b63af8767195100ae016802f00563172017c017005e00b45bd85fd18921484bae8c4518be2b9c09885dd1eea191c631402f805a005c05a8ae6805b10a4633402b8bea2dea012c02505e500a621f80868037033c03c40178036153409297bd1b2a005c6738647308a10e434194551b2236045d98ca70eba305c203853d1242496c99d96f30bfa1984ba7401787aa36540928ca700b61d9c1fe8017176617d420e8d77198207e46c84017922a35dc00b89190146318411285f11a6d006e00d97bd1b2a607430084d501c22ce200dd7bd024a329c67383fd00b6355400d8d910efa1d9c6ca88650d3e318420b841d176600742fb80a71a6e5dc460b883f0326594a00dccc12f7a0d5200bc12525322a846c08d0b0036440495482b70912005c2f085750b9207ca00bc03909ae440495482b7002e015c388802e802f005c014852109ae006c88092a9056e1b9c3ba826906b2022c34d87110d7a050403c803b006e0074027802b06220ad417d830f27a60372015c7510ea600aa014c4d70036005c88092a9056e12244838301019209a40be85cd01ce0c3c3a88551059e02fc23e803d28aa00ea00dc01b005a032488092a9056e149401881110abe005c3ba8029066200ee03c801d034d00a600d802d0192440495482b70a4a00c40888501005201540a3818502ce0974134949909ae005c2448775007a1af40a08079003a013c01d82fb0e8e1ec201ec5130a2e56ec161403b85ba0b7c822902b20164104725803d0972012c3839201207900b600d92a922020adc014869b0e22005c26b802f0d7a050403c801d006e069c01640378e8e0bec000402f824a09d43e1803f006d00b6a4c801b2552440415b80290d361c4400b84d70eea149435e8055028201e40c48185003a0444027855f0056018421d8bb2805739643324029899e4aa200dd101005209a424487750072178414085730312006a014c0170056440495482b7005a005c28385e122024aa415b84890d3600a401d8189072d00a62f0910125520adc1368029091200bc35b8537226100b600b910125520adc31e802b04de09b401681870f0a365201fcda507fa10045f140398056005ec228016806f048c0004017802e1f0495b857f22024aa415b848909c600dc2dd8df90c863b8404684e71dd64e7c7dd8bd105e6027201bc7970a9a12243ba92e9050615e200bc79709121dd400b80370c46540a01bd10125520adc3ba87970a9a1994977838113fa01cc24480370af24b0ca4c808b30821a6c252864d022900de3cb92b722024aa415b87750a9a1994977838113fa01cc37385b90b7a37e402a82150182045c167867522823eec32780af034e007421681d2802f153424487751ec21cdc974401382962afa006d7bd0007000c04a83070006003400b8013012a001c08b9803266e4dac89d91c8801b005c0098003012a001403c84fb1666000400690d3060e2a2a00bc01300060254002801700f213ec000800d006e063c2dc808f008100de00284fb1666000c041400d961a00345734017800600143e180bd0a9e005c084836d008201ac2b1805e802f000c05e854f0572001cc01933726d644ec00b80d3018611fc026818f1621005e002803e8027000c04a800506ca0d7c0098017008201ac2e281cc802f02f453892c90a9e061c3a291c9139e0732009c14f0001003620d814c800f00140038019072a0e12003c005001a001c001836f26b2000406d8142801b001c0018005043e058c00640078026000c002845b002e001c001800d2bbe0d9c5738afb020a0dbc89d8001011203cca45961f010a107c55f80bd0082119c2ba4017801a04140028384802700340828474801b001c1ba8003000a01e48dc800d0026086404a853b0579004e1b78007000a01ac020400d80060014183845a8007031c08d800d079e001478d80170006077400689590052587c1828038801b0344002800d0006111400080c72932044c7ea400d83de034400183a91f32031c222800105363094a4c8f7680070014022835f06da03ec06c8017008a0c0c1b7835f05ba001406883630566031c2228001085e014c0e380031cee3cf47c880370126075c05b850b101a208441689d102a63f542bf800d20fa004c96e828b2c6611b4383401389a203ba006c2a90d6a014483c400380960c0c16e80011d2221144238829100e207c4e8800d1bda3c3478e862714564f7400180130a1601947a3824b07460eac05482a91ed618d428c86650ab634b2054cded23ca22042d780b31ecd01962bf829b04fe4794321848f096212bc7b14053802e0114182830301fa014c07f8ded085a))) (q (ReplayFast.packedGroup 6 0x2400140078026105c00a800d001e278c00d8417012a005400683e70026001c988842902fe04b48aa83b301ee246a003c013082e10a400c801f001e001c00582410c26003416b89e328aa00441f38451227a005c096915504360ecc43b8d6900da043401280ad040a00aca49841f17cd005e0058417003e004c00689e30045004600280268017007c0068013001e105c79489b6800f007c0098417000e00340168011002e00bc22f80312cca3ca4005402f882e007c006800f002609044f1802f269a006a017c613000e007c0068017137200c404b850e805b001c013c4290231007e300842901c2000a00cc015003e00640098417004e5ffc1218966804f009c2148034804f26dc007401f8032105c2288003003a003c00689b7001e114402c807a8017003c001889b0016035c30c401980060074006800f0026105c00f89e300360064001801d001a105c009801f0c2609041f3957725c60ecc14483410a9a5d52012c3510055007e00780c508bd006620b80948027006400f80130f2e00641698dbb002a47b420b80050486598c14381ab0681004e00c801523da003c20b84290026090c01a95770fd6006c1a085272565007e19d800323da515400a800f082e009400f800b2932009a00fc003001e01640164019802a47b44dc841721e2515421487c30032007c01b803f015601640d2813511c6000c20b879705d208e42d080090ac600ba00fd1ed21e2005400c842900661e5c00f8099014a035434b4033885209e2017c003001e105c44d952f005b00b40668062805b003c20b889b014a000c06581f104063c7a00ac01d0005004e8f6841721e2000c00e800f00260054016805919e900b6001801d005301ec0074027803a28bc00740258006007400784172a5e3f7c44d4015882e47b48788003003a003c1c98013889e004c02c89b68007005408584e9000600540858b2d0bee009200ac029002a2ccc001810b001e17f4012c02f1641005608585f5001d000e0018027008d000e0138079084600cc01380790852515401c8015007a00ec012809500060ae4007899b136d00960198ae7004e01e40169455002a0fdc1a7813d0df21c9447b87f7004a04ba00ac033004e01e4a2a80148073009c03c8429047e11a2019c033004e01e4214825b08d100ce013807908523d6a016c027043601e200acae7002a0d4456c40278002086c013402988720002013c001087200042148b3f0dea515456c8b3b025e1b2c0078afb07be43fc5cf82a3082e107c490975d15ce012459b4025805a4a5a011c00f003711e47d5820120450036007802903ee07ec0118f7b0036008400680230c260004214802f00fe093c9bd83f5088e0fca011c025004200a400781fd03f600040138faa803700040108005001a090c014800f03fa07ec21191190036008c05d9499232e3dc416992f500563c241a881b715b1006e211801a8053003c01280a10052009400780e9209d00a601080250002009e8f68074804b108c00040218002003c21180da801b0004006800f0042466421180b901010086006800f084a006c040400d82ba00043e1800f2332108c8f686b10d7200343ad80ba80370df41fa82d30171005e89d97a5072500462068000801b07a410f800e80170fc44494001801a069c000800b001a003c0088f1b0d110046006800f0002002c00880210036005a010c50101a50046000833b0002002c00b800d001e0044344801b8242077a008cf1b001d002e00b80011cd6003400094991d56003a000c01b0002002c006800f088e004401040239f3607f47c04021801a003c7c481fd1f5500460fd8205209d002e00d800d001e0004223800b17821a22005c01b0002111c0838017001a003c0058245013605fc3f4827c8017184400b800d0046041c005949902fe091430985390d1203d2005c023020e005c006800b2ffa026c29c86890021002e00b8023020e00340078613004a148428a859f048200840a4802701da4ab40054025801a010c9b3800d255a093a011c08d0046009400b808901ea008405f895e8047006c0068023001d009600d800d001e5264011c0b10001006e00b801b0c5e03e200dc40907f604a200bc00d001e2c3457d837b002e011400d812f0ece0ff459d8b3f083a07e200bc12f15f62c341fe8e03123243ac49088d9001a003c47e8ae70d9601e4bde842b167e107437a91af00462cda006c01d00f2003409180a702c610b410f93a7026e16dc00f8017004a024409f4025885a058c10f83170049005e012842d0f2e058c11280e501be00a403484cd00720af45e1400d803a029c006805c80270ec4199889a801f5ef45dc8013002e00cc5cd800f021d00ce00985210026025c5c98013006633045da40338026005c37a812b0d9618043af8779157e04e44d38921123e2364466897d12f2010483d80330e3d0106309824121c20ac41e3809f0e3d00ce4d286710cde525c3924017802e004ebde8bb90fbe004c321806e80272eb409580eb175a2ec40958b870ece012c00981430f96246487585f1173646bc20b892123ea496c48f877f0df6186c3ef87b9171e2dbc435837b27261b64162923116f623a42a584d3009a0b4416a80410f2e1234250864b041600cc13b97e880831bec3bf804d05aa0b443cb812b170e1d9c5d6859d2bfa169c2d484cd065e) (q (ReplayFast.packedGroup 2 0x34005842306fa5154003800300220014ae097a500120ed41d887972922023417190231ff6423c85c90d1071a161c5ee40118016108c03d400b83ba108ca2a800700165704bd2800302ba025c3d9400b83ba3f7ca4c80030846460c003c007082e00540148015001e001c20b89b700b200540108007800e) (ReplayFast.packedGroup 0 0x6000400e800f03ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36692 : (runProg 6 (evenMask 217) (s36692,get4 s36692 0) p36692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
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
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h45 h47 h64 h78 h90 h91 h96 h104 h106 h109 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36692 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,(R (R Z7157 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u47 Z723 47),Z4386,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1509,Z5135,Z1509,Z1509⟩,⟨Z2454,Z6082,Z2454,Z2454⟩⟩,⟨⟨(R u68 Z167 68),Z3583,Z7502,(R u68 Z167 68)⟩,⟨(R Z942 u27 27),(R (R Z4648 u45 45) u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1744,(R Z5337 u90 90),Z1744,Z1744⟩,⟨Z2700,Z6366,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z346 4),Z3832,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1113,(R (R Z4794 u78 78) u90 90),Z1113,Z1113⟩,⟨(R u104 Z1965 104),(R (R Z5672 u45 45) u109 109),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u53 Z2820 53),Z6716,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4102,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4936,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u47 Z2190 47),(R (R Z5824 u45 45) u109 109),(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u57 Z3011 57),Z6920,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3415,(R (R Z7256 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z755 u111 111),Z4478,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R Z1574 u27 27) u32 32),Z5176,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6162,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3635,(R (R Z7632 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u4 Z984 4),Z4706,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1802,(R (R (R Z5390 u45 45) u90 90) u109 109),Z1802,Z1802⟩,⟨(R u53 Z2724 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3877,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1129,(R (R (R Z4851 u45 45) u78 78) u109 109),Z1129,Z1129⟩,⟨(R u104 Z2058 104),Z5699,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R Z2881 u64 64),Z6760,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z639,Z4170,Z639,Z639⟩,⟨(R u91 Z1377 91),(R (R Z5021 u45 45) u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2238 u111 111),Z5842,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3075 u64 64),Z6990,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3456,Z7343,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z803 96),(R (R Z4522 u45 45) u109 109),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u91 Z1598 91),Z5233,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2611,Z6234,Z2611,Z2611⟩⟩,⟨⟨Z270,Z3742,(R (R Z7747 u64 64) u128 128),Z270⟩,⟨Z1023,(R Z4744 u78 78),Z1023,Z1023⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5408 u90 90),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2750 117),Z6526,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z462 u42 42),(R Z3993 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1175,(R Z4883 u78 78),Z1175,Z1175⟩,⟨(R u104 Z2078 104),Z5733,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2932 121),Z6802,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z662,Z4238,Z662,Z662⟩,⟨(R (R Z1415 u27 27) u32 32),Z5044,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2275,Z5871,Z2275,Z2275⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7052 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3527,(R (R Z7410 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z885,Z4620,Z885,Z885⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5288 u45 45) u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2666,Z6306,Z2666,Z2666⟩⟩,⟨⟨Z316,Z3784,(R (R Z7845 u64 64) u128 128),Z316⟩,⟨Z1087,(R Z4765 u78 78),Z1087,Z1087⟩,⟨(R Z1919 u109 109),(R (R Z5559 u45 45) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2782 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4039 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1212,(R Z4901 u78 78),Z1212,Z1212⟩,⟨(R u106 Z2173 106),Z5798,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2948 57),Z6867,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z707,(R Z4289 u90 90),Z707,Z707⟩,⟨Z1471,(R Z5081 u90 90),Z1471,Z1471⟩,⟨(R u106 Z2385 106),Z6002,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u47 Z3230 47),(R (R Z7094 u64 64) u128 128),(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3372,Z7173,(R u1 Z9 1)⟩,⟨Z733,(R (R Z4392 u45 45) u109 109),Z733,Z733⟩,⟨Z1519,Z5141,Z1519,Z1519⟩,⟨Z2467,(R (R Z6100 u64 64) u128 128),Z2467,Z2467⟩⟩,⟨⟨(R u68 Z171 68),Z3589,(R (R Z7521 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u91 Z952 91),Z4674,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u106 Z1755 106),(R Z5354 u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2705,(R (R Z6398 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u68 Z366 68),Z3854,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1117,(R (R Z4798 u78 78) u90 90),Z1117,Z1117⟩,⟨Z1975,(R (R Z5682 u45 45) u109 109),Z1975,Z1975⟩,⟨(R u117 Z2834 117),Z6722,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4126 u90 90),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1299,(R Z4946 u90 90),Z1299,Z1299⟩,⟨Z2198,(R (R Z5828 u45 45) u109 109),Z2198,Z2198⟩,⟨(R u121 Z3028 121),(R (R Z6931 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3422,(R (R Z7292 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z762,Z4486,Z762,Z762⟩,⟨(R u96 Z1583 96),Z5186,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2580,Z6174,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z214 65),Z3644,(R (R Z7659 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u4 Z990 4),Z4722,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1813,(R (R (R Z5394 u45 45) u90 90) u109 109),Z1813,Z1813⟩,⟨(R u117 Z2737 117),Z6466,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3881,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1146,(R Z4855 u78 78),Z1146,Z1146⟩,⟨(R u104 Z2062 104),Z5718,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 Z2895 104),Z6769,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4186,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u91 Z1384 91),Z5027,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2242,Z5852,Z2242,Z2242⟩,⟨Z3094,Z7007,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3471,Z7358,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u1 Z814 1),Z4538,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1637 96),(R (R Z5260 u45 45) u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2635,Z6250,Z2635,Z2635⟩⟩,⟨⟨(R Z279 u78 78),Z3749,Z7759,(R Z279 u78 78)⟩,⟨(R u117 Z1053 117),(R Z4748 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),(R Z5413 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),Z6550,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4017 u45 45) u78 78) u109 109),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1179,(R Z4887 u78 78),Z1179,Z1179⟩,⟨(R u104 Z2082 104),Z5746,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u121 Z2936 121),Z6827,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z666,Z4250,Z666,Z666⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5050,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u106 Z2281 106),Z5958,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3180 u64 64),(R (R Z7067 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3533,(R (R Z7443 u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z897,(R (R Z4628 u45 45) u109 109),Z897,Z897⟩,⟨(R u65 Z1692 65),Z5292,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2674,Z6318,Z2674,Z2674⟩⟩,⟨⟨Z323,Z3800,Z323,Z323⟩,⟨Z1093,(R Z4777 u78 78),Z1093,Z1093⟩,⟨Z1933,(R (R Z5563 u45 45) u109 109),Z1933,Z1933⟩,⟨(R u117 Z2786 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4056,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1219 96),Z4907,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2177 106),Z5806,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2955 57),(R (R Z6880 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z711,(R Z4294 u90 90),Z711,Z711⟩,⟨Z1481,Z5103,Z1481,Z1481⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6025 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3259 u128 128),Z7119,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3378,Z7191,(R u1 Z14 1)⟩,⟨Z739,Z4398,Z739,Z739⟩,⟨Z1535,(R (R Z5165 u45 45) u109 109),Z1535,Z1535⟩,⟨(R u104 Z2495 104),Z6114,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z175,Z3595,Z7550,Z175⟩,⟨(R u91 Z961 91),Z4683,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1782,(R Z5362 u90 90),Z1782,Z1782⟩,⟨Z2710,Z6410,Z2710,Z2710⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3861,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1121,(R Z4820 u78 78),Z1121,Z1121⟩,⟨(R u104 Z2007 104),(R (R Z5686 u45 45) u109 109),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u117 Z2844 117),Z6733,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z595,Z4144,Z595,Z595⟩,⟨Z1307,Z4977,Z1307,Z1307⟩,⟨Z2219,(R (R Z5832 u45 45) u109 109),Z2219,Z2219⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6945 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3428,Z7303,(R u65 Z33 65)⟩,⟨Z780,Z4496,Z780,Z780⟩,⟨(R u96 Z1587 96),(R Z5194 u90 90),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2585,Z6186,Z2585,Z2585⟩⟩,⟨⟨Z228,Z3675,(R (R Z7684 u64 64) u128 128),Z228⟩,⟨(R u68 Z1006 68),(R Z4733 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1818,(R Z5398 u90 90),Z1818,Z1818⟩,⟨(R u117 Z2741 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3886,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1160,(R Z4875 u78 78),Z1160,Z1160⟩,⟨(R u104 Z2067 104),(R (R Z5725 u45 45) u109 109),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2907 u128 128),(R (R Z6778 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z654,Z4206,Z654,Z654⟩,⟨(R u91 Z1388 91),(R (R Z5031 u45 45) u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2264 u42 42),Z5860,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3101 u128 128),(R (R Z7021 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3493,(R (R Z7376 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u65 Z849 65),Z4596,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1644 96),Z5278,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2648,Z6274,Z2648,Z2648⟩⟩,⟨⟨Z297,Z3762,(R (R Z7790 u64 64) u128 128),Z297⟩,⟨(R u117 Z1062 117),(R Z4754 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),Z5526,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4025 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1186,(R Z4891 u78 78),Z1186,Z1186⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5790 u45 45) u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2940 121),Z6843,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z670,(R Z4265 u90 90),Z670,Z670⟩,⟨(R u96 Z1438 96),Z5064,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2287,Z5970,Z2287,Z2287⟩,⟨Z3203,Z7073,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3546,Z7457,(R u68 Z159 68)⟩,⟨(R Z914 u90 90),(R (R Z4637 u45 45) u109 109),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1706,Z5297,Z1706,Z1706⟩,⟨Z2684,Z6342,Z2684,Z2684⟩⟩,⟨⟨Z330,Z3809,Z330,Z330⟩,⟨Z1101,(R Z4782 u78 78),Z1101,Z1101⟩,⟨(R Z1948 u40 40),Z5570,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2806,(R (R Z6686 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z557 4),Z4066,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1224,Z4918,Z1224,Z1224⟩,⟨(R u106 Z2182 106),Z5815,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2977 121),Z6892,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u47 Z715 47),(R Z4303 u90 90),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1497,Z5113,Z1497,Z1497⟩,⟨(R u47 Z2409 47),Z6034,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3319,Z7133,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3386,(R (R Z7214 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z748,Z4410,Z748,Z748⟩,⟨Z1567,(R (R Z5169 u45 45) u109 109),Z1567,Z1567⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6130,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z192 1),Z3613,(R (R Z7577 u64 64) u128 128),(R u1 Z192 1)⟩,⟨(R u4 Z976 4),Z4692,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1790,(R Z5383 u90 90),Z1790,Z1790⟩,⟨Z2716,Z6422,Z2716,Z2716⟩⟩,⟨⟨Z387,Z3873,Z387,Z387⟩,⟨Z1125,(R Z4825 u78 78),Z1125,Z1125⟩,⟨Z2016,Z5694,Z2016,Z2016⟩,⟨(R u117 Z2848 117),Z6740,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4158 u45 45) u109 109),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u91 Z1370 91),Z5003,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2230,(R (R Z5836 u45 45) u109 109),Z2230,Z2230⟩,⟨Z3052,(R (R Z6970 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3445,(R (R Z7319 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z784 u32 32),Z4505,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u91 Z1591 91),(R Z5206 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2607,Z6218,Z2607,Z2607⟩⟩,⟨⟨Z250,Z3727,(R (R Z7704 u64 64) u128 128),Z250⟩,⟨(R u68 Z1013 68),(R Z4739 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),(R Z5403 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z6494,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z440,(R (R Z3985 u78 78) u90 90),Z440,Z440⟩,⟨Z1165,(R (R (R Z4879 u45 45) u78 78) u109 109),Z1165,Z1165⟩,⟨(R u104 Z2072 104),(R (R Z5729 u45 45) u109 109),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2928 57),Z6788,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z658,Z4226,Z658,Z658⟩,⟨(R u91 Z1392 91),(R (R Z5035 u45 45) u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u106 Z2270 106),Z5866,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7038,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3500,(R (R Z7394 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z864,Z4604,Z864,Z864⟩,⟨(R (R u96 Z1654 96) u128 128),Z5283,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2660,(R (R Z6292 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z304,Z3778,(R (R Z7814 u64 64) u128 128),Z304⟩,⟨(R u117 Z1069 117),(R (R (R Z4760 u45 45) u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),Z5535,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),Z6594,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z526,(R Z4031 u78 78),Z526,Z526⟩,⟨(R Z1203 u32 32),(R Z4895 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2164 106),(R (R Z5794 u45 45) u109 109),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2944 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z677,(R (R (R Z4282 u45 45) u90 90) u109 109),Z677,Z677⟩,⟨Z1450,(R Z5074 u90 90),Z1450,Z1450⟩,⟨Z2363,Z5986,Z2363,Z2363⟩,⟨(R Z3207 u128 128),Z7086,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3568,(R (R Z7482 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z924,(R (R Z4642 u45 45) u109 109),Z924,Z924⟩,⟨Z1735,Z5312,Z1735,Z1735⟩,⟨Z2696,Z6350,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z335 4),Z3828,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1105,(R (R Z4788 u78 78) u90 90),Z1105,Z1105⟩,⟨(R u104 Z1961 104),Z5582,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2810 53),(R (R Z6700 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4089 u45 45) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1235,Z4928,Z1235,Z1235⟩,⟨(R u106 Z2186 106),(R (R Z5820 u45 45) u109 109),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3000 57),Z6902,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z719,(R Z4310 u90 90),Z719,Z719⟩,⟨Z1505,(R (R Z5130 u45 45) u109 109),Z1505,Z1505⟩,⟨(R u47 Z2419 47),Z6050,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3337,Z7141,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,(R (R Z7166 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u47 Z724 47),Z4388,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1510,Z5136,Z1510,Z1510⟩,⟨(R u47 Z2455 47),Z6086,(R u47 Z2455 47),(R u47 Z2455 47)⟩⟩,⟨⟨(R u68 Z168 68),Z3585,Z7510,(R u68 Z168 68)⟩,⟨Z944,Z4654,Z944,Z944⟩,⟨(R u106 Z1746 106),(R Z5338 u90 90),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2701,Z6374,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z351 4),Z3833,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1114,(R (R Z4795 u78 78) u90 90),Z1114,Z1114⟩,⟨(R u104 Z1966 104),Z5675,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u53 Z2821 53),Z6718,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4118,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 Z1279 121),(R Z4938 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2191,(R (R Z5825 u45 45) u109 109),Z2191,Z2191⟩,⟨(R u57 Z3013 57),Z6922,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3417,(R (R Z7264 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z756 u111 111),(R (R Z4481 u45 45) u109 109),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5177,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6166 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3637,(R (R Z7642 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u4 Z986 4),Z4713,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1803,(R (R (R Z5391 u45 45) u90 90) u109 109),Z1803,Z1803⟩,⟨(R u53 Z2725 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3878,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1134,(R Z4852 u78 78),Z1134,Z1134⟩,⟨(R u104 Z2059 104),Z5704,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z2882 u40 40),(R (R Z6763 u64 64) u128 128),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R Z646 u78 78),Z4174,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u91 Z1378 91),Z5022,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2239,Z5843,Z2239,Z2239⟩,⟨Z3086,(R (R Z6991 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3458,(R (R Z7352 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z804 96),(R (R Z4523 u45 45) u109 109),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1633 96),Z5234,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2613,Z6238,Z2613,Z2613⟩⟩,⟨⟨(R Z275 u78 78),Z3743,Z7749,(R Z275 u78 78)⟩,⟨(R u53 Z1027 53),(R Z4745 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),(R Z5409 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z3994 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1176,(R Z4884 u78 78),Z1176,Z1176⟩,⟨(R u104 Z2079 104),Z5736,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u121 Z2933 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z663,Z4242,Z663,Z663⟩,⟨(R (R Z1419 u27 27) u32 32),Z5045,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2278,Z5872,Z2278,Z2278⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7053,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3528,(R (R Z7422 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z887,(R (R Z4622 u45 45) u109 109),Z887,Z887⟩,⟨Z1659,(R (R Z5289 u45 45) u109 109),Z1659,Z1659⟩,⟨Z2667,Z6310,Z2667,Z2667⟩⟩,⟨⟨Z317,Z3786,(R (R Z7848 u64 64) u128 128),Z317⟩,⟨Z1088,(R Z4766 u78 78),Z1088,Z1088⟩,⟨Z1924,(R (R Z5560 u45 45) u109 109),Z1924,Z1924⟩,⟨(R u117 Z2783 117),Z6634,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4042 u78 78),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u96 Z1213 96),(R Z4902 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2174 106),Z5800,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2950 57),(R (R Z6868 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z708,(R Z4290 u90 90),Z708,Z708⟩,⟨Z1472,(R Z5084 u90 90),Z1472,Z1472⟩,⟨(R u106 Z2386 106),Z6010,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u47 Z3231 47),Z7098,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3373,Z7178,(R u1 Z11 1)⟩,⟨Z734,Z4393,Z734,Z734⟩,⟨Z1520,(R (R Z5157 u45 45) u109 109),Z1520,Z1520⟩,⟨(R (R Z2480 u40 40) u64 64),Z6102,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z172 68),Z3591,Z7522,(R u68 Z172 68)⟩,⟨(R u91 Z954 91),Z4676,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1761,(R (R (R Z5355 u45 45) u90 90) u109 109),Z1761,Z1761⟩,⟨Z2706,(R (R Z6400 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3858,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1118,(R Z4814 u78 78),Z1118,Z1118⟩,⟨Z1977,(R (R Z5683 u45 45) u109 109),Z1977,Z1977⟩,⟨(R u117 Z2835 117),Z6727,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4127 u90 90),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1300,(R Z4950 u90 90),Z1300,Z1300⟩,⟨(R u47 Z2200 47),(R (R Z5829 u45 45) u109 109),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6934,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3424,Z7297,(R u65 Z30 65)⟩,⟨Z771,Z4490,Z771,Z771⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5188,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2581,Z6178,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z218 65),Z3647,(R (R Z7666 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u68 Z999 68),Z4724,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1814,(R (R (R Z5395 u45 45) u90 90) u109 109),Z1814,Z1814⟩,⟨(R u117 Z2738 117),Z6474,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3882,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1151,(R Z4856 u78 78),Z1151,Z1151⟩,⟨(R u104 Z2064 104),Z5719,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2897 104),Z6774,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4190 u90 90),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u91 Z1385 91),Z5028,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2247,Z5855,Z2247,Z2247⟩,⟨Z3098,(R (R Z7008 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3472,(R (R Z7361 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z840 65),Z4540,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1638 96),Z5261,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2639,Z6256,Z2639,Z2639⟩⟩,⟨⟨(R Z280 u78 78),Z3750,(R (R Z7762 u64 64) u128 128),(R Z280 u78 78)⟩,⟨(R u117 Z1056 117),(R Z4749 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),(R Z5416 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),Z6552,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z493,(R (R (R Z4018 u45 45) u78 78) u109 109),Z493,Z493⟩,⟨Z1180,(R Z4888 u78 78),Z1180,Z1180⟩,⟨Z2083,Z5751,Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z667,Z4252,Z667,Z667⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5053,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u106 Z2282 106),Z5962,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3181 u64 64),Z7068,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3534,Z7448,(R u4 Z156 4)⟩,⟨Z903,(R (R Z4629 u45 45) u109 109),Z903,Z903⟩,⟨(R u65 Z1694 65),Z5293,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2675,Z6322,Z2675,Z2675⟩⟩,⟨⟨Z327,Z3801,Z327,Z327⟩,⟨Z1097,(R Z4778 u78 78),Z1097,Z1097⟩,⟨Z1942,(R (R Z5564 u45 45) u109 109),Z1942,Z1942⟩,⟨(R u117 Z2787 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4057 u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1221,Z4909,Z1221,Z1221⟩,⟨(R u106 Z2178 106),Z5808,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2973 121),(R (R Z6883 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u47 Z712 47),(R Z4297 u90 90),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1487,(R (R Z5107 u45 45) u109 109),Z1487,Z1487⟩,⟨(R u47 Z2406 47),(R (R Z6026 u64 64) u128 128),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7127 u64 64) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,Z7192,(R u1 Z15 1)⟩,⟨Z742,Z4402,Z742,Z742⟩,⟨(R u96 Z1541 96),(R (R Z5166 u45 45) u109 109),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u104 Z2498 104),Z6118,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u1 Z176 1),Z3596,(R (R Z7560 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z966,Z4685,Z966,Z966⟩,⟨Z1787,(R (R (R Z5365 u45 45) u90 90) u109 109),Z1787,Z1787⟩,⟨Z2713,Z6412,Z2713,Z2713⟩⟩,⟨⟨(R u68 Z377 68),Z3862,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1122,(R Z4822 u78 78),Z1122,Z1122⟩,⟨(R u104 Z2009 104),Z5687,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u117 Z2845 117),Z6736,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z599,Z4154,Z599,Z599⟩,⟨Z1310,(R (R Z4994 u45 45) u109 109),Z1310,Z1310⟩,⟨Z2223,(R (R Z5833 u45 45) u109 109),Z2223,Z2223⟩,⟨(R u121 Z3039 121),Z6957,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3430,(R (R Z7306 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z781 u32 32),Z4498,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u96 Z1588 96),(R (R (R Z5200 u45 45) u90 90) u109 109),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2598,Z6190,Z2598,Z2598⟩⟩,⟨⟨Z243,Z3677,(R (R Z7687 u64 64) u128 128),Z243⟩,⟨(R u68 Z1008 68),(R Z4734 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),(R Z5399 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3967,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1161,(R (R (R Z4876 u45 45) u78 78) u109 109),Z1161,Z1161⟩,⟨(R u104 Z2068 104),(R (R Z5726 u45 45) u109 109),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z2914 57),Z6781,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z655,Z4212,Z655,Z655⟩,⟨(R u91 Z1389 91),(R (R Z5032 u45 45) u109 109),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2266 u42 42),Z5861,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3102,(R (R Z7030 u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3495,Z7379,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u65 Z851 65),Z4598,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1646 96),Z5280,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2649,Z6278,Z2649,Z2649⟩⟩,⟨⟨Z301,Z3763,(R (R Z7793 u64 64) u128 128),Z301⟩,⟨(R u117 Z1064 117),(R Z4756 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,Z5528,Z1871,Z1871⟩,⟨(R u53 Z2759 53),(R (R Z6568 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4026 u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1189,(R Z4892 u78 78),Z1189,Z1189⟩,⟨(R u121 Z2123 121),(R (R Z5791 u45 45) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),Z6844,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z671,(R Z4266 u90 90),Z671,Z671⟩,⟨(R u96 Z1439 96),(R (R Z5065 u45 45) u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2293,Z5974,Z2293,Z2293⟩,⟨Z3204,Z7078,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3550,(R (R Z7460 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R Z915 u90 90),(R (R Z4638 u45 45) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1712,Z5298,Z1712,Z1712⟩,⟨Z2690,(R (R Z6345 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨Z332,Z3823,Z332,Z332⟩,⟨Z1102,(R Z4783 u78 78),Z1102,Z1102⟩,⟨(R Z1950 u40 40),Z5571,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u53 Z2807 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4074,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1226 96),Z4919,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2183 106),(R (R Z5817 u45 45) u109 109),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6897,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z716,(R Z4305 u90 90),Z716,Z716⟩,⟨Z1498,Z5114,Z1498,Z1498⟩,⟨(R u47 Z2410 47),Z6038,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3323,Z7135,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3390,(R (R Z7237 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z752,Z4414,Z752,Z752⟩,⟨Z1568,(R (R Z5170 u45 45) u109 109),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6134,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z193 1),Z3620,(R (R Z7587 u64 64) u128 128),(R u1 Z193 1)⟩,⟨(R u4 Z978 4),Z4694,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1796,(R Z5386 u90 90),Z1796,Z1796⟩,⟨Z2717,Z6430,Z2717,Z2717⟩⟩,⟨⟨(R u1 Z389 1),Z3874,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1126,(R (R (R Z4841 u45 45) u78 78) u109 109),Z1126,Z1126⟩,⟨Z2022,Z5695,Z2022,Z2022⟩,⟨Z2857,Z6744,Z2857,Z2857⟩⟩,⟨⟨(R Z622 u45 45),(R (R Z4160 u45 45) u109 109),(R Z622 u45 45),(R Z622 u45 45)⟩,⟨(R u91 Z1372 91),(R (R Z5004 u45 45) u109 109),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2235,(R (R Z5837 u45 45) u109 109),Z2235,Z2235⟩,⟨Z3072,Z6973,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3446,Z7323,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 Z790 96),Z4510,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u91 Z1592 91),(R Z5207 u90 90),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2608,Z6226,Z2608,Z2608⟩⟩,⟨⟨Z251,Z3729,(R (R Z7729 u64 64) u128 128),Z251⟩,⟨(R u68 Z1015 68),(R Z4740 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),(R Z5404 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),Z6496,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z446,(R (R Z3986 u78 78) u90 90),Z446,Z446⟩,⟨Z1167,(R (R (R Z4880 u45 45) u78 78) u109 109),Z1167,Z1167⟩,⟨(R u104 Z2073 104),(R (R Z5730 u45 45) u109 109),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z2929 57),Z6789,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z659,Z4228,Z659,Z659⟩,⟨(R u91 Z1393 91),Z5037,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u106 Z2271 106),Z5867,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7042,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3501,(R (R Z7397 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z875,Z4606,Z875,Z875⟩,⟨(R (R u96 Z1655 96) u128 128),Z5284,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2661,Z6294,Z2661,Z2661⟩⟩,⟨⟨Z307,Z3780,(R (R Z7817 u64 64) u128 128),Z307⟩,⟨Z1070,(R Z4761 u78 78),Z1070,Z1070⟩,⟨(R u117 Z1907 117),(R (R Z5551 u45 45) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2763 53),(R (R Z6600 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4034 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1207 u32 32),(R Z4897 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2166 106),(R (R Z5795 u45 45) u109 109),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2945 121),Z6859,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z678,(R (R (R Z4284 u45 45) u90 90) u109 109),Z678,Z678⟩,⟨Z1459,(R Z5077 u90 90),Z1459,Z1459⟩,⟨Z2364,Z5990,Z2364,Z2364⟩,⟨(R Z3208 u128 128),Z7087,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3570,(R (R Z7485 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R Z938 u27 27),(R (R Z4644 u45 45) u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1736 u42 42),(R (R (R Z5332 u45 45) u90 90) u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2697,Z6354,Z2697,Z2697⟩⟩,⟨⟨(R u4 Z339 4),Z3829,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1107,(R (R (R (R Z4791 u45 45) u78 78) u90 90) u109 109),Z1107,Z1107⟩,⟨(R u104 Z1962 104),Z5585,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2817 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4090 u45 45) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u57 Z1242 57),(R (R Z4929 u45 45) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2187 106),(R (R Z5821 u45 45) u109 109),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z3001 57),(R (R Z6916 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u47 Z720 47),Z4373,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1506,Z5131,Z1506,Z1506⟩,⟨(R u47 Z2420 47),Z6054,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3341,(R (R Z7144 u64 64) u128 128),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3357,(R (R Z7169 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u47 Z725 47),(R (R Z4389 u45 45) u109 109),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1517,Z5137,Z1517,Z1517⟩,⟨(R u47 Z2458 47),Z6094,(R u47 Z2458 47),(R u47 Z2458 47)⟩⟩,⟨⟨(R u68 Z169 68),Z3586,(R (R Z7511 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u91 Z945 91),Z4655,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u106 Z1749 106),(R Z5339 u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2703,Z6386,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z361 68),Z3837,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1115,(R (R Z4796 u78 78) u90 90),Z1115,Z1115⟩,⟨Z1968,(R (R Z5680 u45 45) u109 109),Z1968,Z1968⟩,⟨(R u53 Z2822 53),Z6719,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4120,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u121 Z1280 121),(R Z4940 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2194 47),(R (R Z5826 u45 45) u109 109),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z3026 121),Z6923,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3418,(R (R Z7271 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z757 u111 111),(R (R Z4482 u45 45) u109 109),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u96 Z1581 96),Z5182,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2560,(R (R Z6168 u64 64) u128 128),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z212 65),Z3641,Z7650,(R u65 Z212 65)⟩,⟨(R u4 Z987 4),Z4714,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,(R (R (R Z5392 u45 45) u90 90) u109 109),Z1805,Z1805⟩,⟨(R u53 Z2729 53),Z6450,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3879,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1135,(R Z4853 u78 78),Z1135,Z1135⟩,⟨(R u104 Z2060 104),Z5707,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R (R Z2883 u40 40) u64 64),Z6764,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4178,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u91 Z1379 91),Z5025,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2240 u111 111),Z5845,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3088,Z6999,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3469,Z7354,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z806 u78 78),(R (R Z4524 u45 45) u109 109),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u96 Z1634 96),(R (R Z5250 u45 45) u109 109),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2623,Z6242,Z2623,Z2623⟩⟩,⟨⟨(R Z276 u78 78),Z3745,Z7750,(R Z276 u78 78)⟩,⟨(R u53 Z1032 53),(R Z4746 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),(R Z5411 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),Z6540,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4001 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1177,(R Z4885 u78 78),Z1177,Z1177⟩,⟨(R u104 Z2080 104),Z5737,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u121 Z2934 121),Z6809,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z664,Z4246,Z664,Z664⟩,⟨(R Z1420 u32 32),Z5046,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2279 106),Z5947,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3158,Z7058,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3530,(R (R Z7433 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z888,(R (R Z4624 u45 45) u109 109),Z888,Z888⟩,⟨(R u1 Z1663 1),(R (R Z5290 u45 45) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,Z6312,Z2668,Z2668⟩⟩,⟨⟨Z321,Z3787,(R (R Z7851 u64 64) u128 128),Z321⟩,⟨Z1090,(R Z4767 u78 78),Z1090,Z1090⟩,⟨Z1929,(R (R Z5561 u45 45) u109 109),Z1929,Z1929⟩,⟨(R u117 Z2784 117),Z6638,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z541,(R Z4046 u78 78),Z541,Z541⟩,⟨(R u96 Z1216 96),(R Z4903 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2175 106),Z5801,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2951 57),Z6874,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u47 Z709 47),(R Z4291 u90 90),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1476,(R Z5086 u90 90),Z1476,Z1476⟩,⟨Z2388,Z6014,Z2388,Z2388⟩,⟨(R Z3233 u64 64),(R (R Z7106 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3375,Z7184,(R u1 Z12 1)⟩,⟨Z736,Z4394,Z736,Z736⟩,⟨(R u96 Z1528 96),Z5163,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u104 Z2491 104),Z6106,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R u68 Z173 68),Z3593,(R (R Z7530 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z956,Z4678,Z956,Z956⟩,⟨Z1765,(R Z5356 u90 90),Z1765,Z1765⟩,⟨Z2707,Z6402,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z371 68),Z3859,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1119,(R (R (R Z4818 u45 45) u78 78) u109 109),Z1119,Z1119⟩,⟨(R u47 Z1995 47),(R (R Z5684 u45 45) u109 109),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2836 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4128 u90 90),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1302,(R Z4951 u90 90),Z1302,Z1302⟩,⟨(R u47 Z2207 47),(R (R Z5830 u45 45) u109 109),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z3036 121),Z6937,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3425,Z7298,(R u65 Z31 65)⟩,⟨Z773,Z4492,Z773,Z773⟩,⟨(R u96 (R u91 Z1585 91) 96),Z5191,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨Z2582,Z6182,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z219 65),Z3649,(R (R Z7672 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u68 Z1002 68),Z4726,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1815,(R (R (R Z5396 u45 45) u90 90) u109 109),Z1815,Z1815⟩,⟨(R u117 Z2739 117),Z6478,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3883,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1156,(R (R (R Z4868 u45 45) u78 78) u109 109),Z1156,Z1156⟩,⟨(R u104 Z2065 104),Z5720,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 Z2901 104),Z6775,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4192 u90 90),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u91 Z1386 91),(R (R Z5029 u45 45) u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2248,Z5856,Z2248,Z2248⟩,⟨(R Z3099 u128 128),(R (R Z7015 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3488,Z7366,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u65 Z843 65),(R (R Z4590 u45 45) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1640 96),Z5267,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2645,Z6258,Z2645,Z2645⟩⟩,⟨⟨Z281,Z3756,(R (R Z7765 u64 64) u128 128),Z281⟩,⟨(R u117 Z1058 117),(R Z4750 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z5417 u90 90),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2756 53),Z6554,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4020 u45 45) u78 78) u109 109),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1181,(R Z4889 u78 78),Z1181,Z1181⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5752,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2938 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z668,(R Z4257 u90 90),Z668,Z668⟩,⟨(R u91 Z1429 91),Z5056,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u106 Z2284 106),Z5965,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3182 u64 64),Z7071,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3540,Z7449,(R u4 Z157 4)⟩,⟨(R Z911 u90 90),(R (R Z4630 u45 45) u109 109),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u65 Z1698 65),Z5294,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2677,Z6330,Z2677,Z2677⟩⟩,⟨⟨Z328,Z3806,Z328,Z328⟩,⟨Z1098,(R Z4779 u78 78),Z1098,Z1098⟩,⟨(R Z1945 u40 40),(R (R Z5565 u45 45) u109 109),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2788 117),Z6674,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4058 u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1222 96),Z4912,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2180 106),Z5811,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2974 121),Z6886,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z713,(R Z4298 u90 90),Z713,Z713⟩,⟨Z1495,Z5111,Z1495,Z1495⟩,⟨(R u47 Z2407 47),(R (R Z6028 u64 64) u128 128),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R Z3263 u111 111),Z7128,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,Z7198,(R u1 Z16 1)⟩,⟨Z743,Z4405,Z743,Z743⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R Z5167 u45 45) u109 109),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6122,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z180 1),Z3606,(R (R Z7563 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z970,Z4686,Z970,Z970⟩,⟨Z1788,(R Z5366 u90 90),Z1788,Z1788⟩,⟨Z2714,Z6414,Z2714,Z2714⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3866,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1123,(R Z4823 u78 78),Z1123,Z1123⟩,⟨(R u104 Z2010 104),Z5689,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2846 117),Z6738,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z602,Z4156,Z602,Z602⟩,⟨Z1313,Z4998,Z1313,Z1313⟩,⟨Z2224,(R (R Z5834 u45 45) u109 109),Z2224,Z2224⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6958 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3441,Z7310,Z35⟩,⟨(R Z782 u32 32),Z4502,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u96 Z1589 96),(R Z5201 u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2601,Z6206,Z2601,Z2601⟩⟩,⟨⟨Z248,Z3725,Z7688,Z248⟩,⟨(R u68 Z1010 68),(R (R Z4735 u78 78) u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),(R Z5401 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),(R (R Z6491 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3978 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1162,(R (R (R Z4877 u45 45) u78 78) u109 109),Z1162,Z1162⟩,⟨(R u104 Z2070 104),(R (R Z5727 u45 45) u109 109),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z2918 57),Z6783,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z656,Z4220,Z656,Z656⟩,⟨(R u91 Z1390 91),(R (R Z5033 u45 45) u109 109),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2268 u42 42),Z5862,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3103 u128 128),(R (R Z7033 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3496,Z7388,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u65 Z854 65),Z4600,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1649 96),Z5281,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2658,Z6286,Z2658,Z2658⟩⟩,⟨⟨Z302,Z3775,(R (R Z7796 u64 64) u128 128),Z302⟩,⟨(R u117 Z1065 117),(R Z4757 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1874 53),Z5529,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),Z6582,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z523,(R Z4027 u78 78),Z523,Z523⟩,⟨Z1192,(R Z4893 u78 78),Z1192,Z1192⟩,⟨(R u121 Z2125 121),(R (R Z5792 u45 45) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z672,(R Z4268 u90 90),Z672,Z672⟩,⟨Z1447,Z5070,Z1447,Z1447⟩,⟨Z2348,Z5978,Z2348,Z2348⟩,⟨(R Z3205 u128 128),(R (R Z7081 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3563,(R (R Z7467 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R Z916 u90 90),(R (R Z4640 u45 45) u109 109),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1724,Z5303,Z1724,Z1724⟩,⟨Z2693,(R (R Z6346 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨Z333,Z3826,Z333,Z333⟩,⟨Z1103,(R (R Z4785 u78 78) u90 90),Z1103,Z1103⟩,⟨(R u104 Z1952 104),Z5574,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u53 Z2808 53),Z6694,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4080,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1228 96),Z4920,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2184 106),(R (R Z5818 u45 45) u109 109),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6899,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z717,(R Z4306 u90 90),Z717,Z717⟩,⟨Z1499,Z5127,Z1499,Z1499⟩,⟨(R u47 Z2411 47),Z6042,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3327,(R (R Z7136 u64 64) u128 128),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R (R Z7247 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z753 u111 111),Z4416,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1569,(R (R Z5171 u45 45) u109 109),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6142,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3632,(R (R Z7596 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u4 Z980 4),Z4698,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1797,(R Z5387 u90 90),Z1797,Z1797⟩,⟨Z2718,Z6434,Z2718,Z2718⟩⟩,⟨⟨(R u1 Z392 1),Z3875,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1127,(R Z4845 u78 78),Z1127,Z1127⟩,⟨(R Z2029 u111 111),Z5697,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2859,(R (R Z6747 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z623 u45 45),Z4162,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u91 Z1373 91),Z5005,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2236 u111 111),Z5838,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3073 u64 64),Z6980,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3454,Z7333,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z792 96),Z4520,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1593,Z5223,Z1593,Z1593⟩,⟨Z2609,(R (R Z6230 u64 64) u128 128),Z2609,Z2609⟩⟩,⟨⟨Z254,Z3730,Z7737,Z254⟩,⟨(R u68 Z1016 68),(R Z4742 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),(R Z5405 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),Z6498,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z452,(R (R Z3987 u78 78) u90 90),Z452,Z452⟩,⟨Z1169,(R (R (R Z4881 u45 45) u78 78) u109 109),Z1169,Z1169⟩,⟨(R u104 Z2076 104),(R (R Z5731 u45 45) u109 109),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2930 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z660,Z4230,Z660,Z660⟩,⟨Z1394,Z5041,Z1394,Z1394⟩,⟨(R u106 Z2272 106),Z5868,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7044,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3503,Z7400,(R u4 Z146 4)⟩,⟨Z879,Z4610,Z879,Z879⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5285 u45 45) u109 109),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2663,Z6298,Z2663,Z2663⟩⟩,⟨⟨Z310,Z3782,(R (R Z7829 u64 64) u128 128),Z310⟩,⟨Z1076,(R Z4763 u78 78),Z1076,Z1076⟩,⟨(R u117 Z1909 117),Z5552,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2780 117),Z6602,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4035 u78 78),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1208 u32 32),(R Z4898 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2167 106),Z5796,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2946,(R (R Z6862 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z705,(R Z4286 u90 90),Z705,Z705⟩,⟨Z1469,(R Z5079 u90 90),Z1469,Z1469⟩,⟨Z2368,Z5992,Z2368,Z2368⟩,⟨Z3209,Z7091,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3581,(R (R Z7488 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z940,(R (R Z4646 u45 45) u109 109),Z940,Z940⟩,⟨(R Z1738 u42 42),(R Z5333 u90 90),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2698,Z6358,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z340 4),Z3830,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1108,(R (R Z4792 u78 78) u90 90),Z1108,Z1108⟩,⟨(R u104 Z1963 104),Z5586,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2818 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4091 u45 45) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4934,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2188 106),(R (R Z5822 u45 45) u109 109),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3002 57),Z6917,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u47 Z721 47),Z4374,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1507,Z5133,Z1507,Z1507⟩,⟨(R u47 Z2421 47),Z6058,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3351,(R (R Z7151 u64 64) u128 128),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3359,(R (R Z7172 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z732,(R (R Z4390 u45 45) u109 109),Z732,Z732⟩,⟨Z1518,(R (R Z5140 u45 45) u109 109),Z1518,Z1518⟩,⟨(R u47 Z2461 47),(R (R Z6098 u64 64) u128 128),(R u47 Z2461 47),(R u47 Z2461 47)⟩⟩,⟨⟨(R u68 Z170 68),Z3587,Z7513,(R u68 Z170 68)⟩,⟨(R u91 Z948 91),Z4672,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1750,(R Z5352 u90 90),Z1750,Z1750⟩,⟨Z2704,Z6394,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z365 68),Z3839,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1116,(R (R Z4797 u78 78) u90 90),Z1116,Z1116⟩,⟨Z1970,(R (R Z5681 u45 45) u109 109),Z1970,Z1970⟩,⟨(R u117 Z2833 117),Z6721,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4122,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1290,(R (R (R Z4944 u45 45) u90 90) u109 109),Z1290,Z1290⟩,⟨(R u47 Z2196 47),(R (R Z5827 u45 45) u109 109),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z3027 121),Z6928,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3420,(R (R Z7289 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z758,(R (R Z4484 u45 45) u109 109),Z758,Z758⟩,⟨(R u96 Z1582 96),Z5184,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2576,Z6170,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z213 65),Z3642,(R (R Z7651 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u4 Z989 4),Z4718,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1808,(R (R (R Z5393 u45 45) u90 90) u109 109),Z1808,Z1808⟩,⟨(R u53 Z2736 53),Z6458,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3880,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1137,(R Z4854 u78 78),Z1137,Z1137⟩,⟨(R u104 Z2061 104),(R (R Z5717 u45 45) u109 109),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u104 Z2891 104),Z6767,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4182,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u91 Z1381 91),Z5026,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2241 u111 111),Z5849,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3092,(R (R Z7000 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z88,Z3470,Z7357,Z88⟩,⟨Z811,Z4534,Z811,Z811⟩,⟨(R u96 Z1635 96),Z5257,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2634,Z6246,Z2634,Z2634⟩⟩,⟨⟨Z277,Z3746,(R (R Z7753 u64 64) u128 128),Z277⟩,⟨(R u53 Z1038 53),(R Z4747 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5412 u90 90),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2753,Z6549,Z2753,Z2753⟩⟩,⟨⟨(R u106 Z470 106),(R Z4016 u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1178,(R Z4886 u78 78),Z1178,Z1178⟩,⟨(R u104 Z2081 104),Z5742,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 Z2935 121),(R (R Z6817 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z665,Z4248,Z665,Z665⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5048,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u106 Z2280 106),Z5954,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3179 u64 64),Z7064,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3531,Z7434,(R u4 Z154 4)⟩,⟨Z890,(R (R Z4626 u45 45) u109 109),Z890,Z890⟩,⟨(R u65 Z1689 65),(R (R Z5291 u45 45) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,Z6314,Z2671,Z2671⟩⟩,⟨⟨Z322,Z3789,Z322,Z322⟩,⟨Z1092,(R (R (R Z4776 u45 45) u78 78) u109 109),Z1092,Z1092⟩,⟨Z1931,(R (R Z5562 u45 45) u109 109),Z1931,Z1931⟩,⟨(R u117 Z2785 117),Z6646,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z546,Z4054,Z546,Z546⟩,⟨(R u96 Z1217 96),(R Z4905 u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2176 106),Z5804,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2953 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z710,(R Z4292 u90 90),Z710,Z710⟩,⟨Z1479,(R Z5087 u90 90),Z1479,Z1479⟩,⟨(R u106 Z2391 106),Z6022,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7117 u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3376,(R (R Z7187 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z737,Z4397,Z737,Z737⟩,⟨(R u96 Z1530 96),Z5164,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2493,Z6110,Z2493,Z2493⟩⟩,⟨⟨(R u68 Z174 68),Z3594,(R (R Z7538 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u91 Z958 91),Z4682,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1773,(R Z5358 u90 90),Z1773,Z1773⟩,⟨Z2709,Z6406,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z372 68),Z3860,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1120,(R Z4819 u78 78),Z1120,Z1120⟩,⟨(R u104 Z2004 104),(R (R Z5685 u45 45) u109 109),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2843 117),Z6732,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4134,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1305,(R (R Z4971 u45 45) u109 109),Z1305,Z1305⟩,⟨Z2217,(R (R Z5831 u45 45) u109 109),Z2217,Z2217⟩,⟨(R u121 Z3037 121),Z6942,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,Z7302,(R u65 Z32 65)⟩,⟨(R Z779 u32 32),Z4494,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5192,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2583,Z6184,Z2583,Z2583⟩⟩,⟨⟨Z225,Z3651,(R (R Z7681 u64 64) u128 128),Z225⟩,⟨(R u68 Z1004 68),Z4732,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1816,(R Z5397 u90 90),Z1816,Z1816⟩,⟨(R u117 Z2740 117),Z6486,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3884,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1158,(R Z4873 u78 78),Z1158,Z1158⟩,⟨(R u104 Z2066 104),Z5722,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 Z2904 104),Z6777,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z653,Z4198,Z653,Z653⟩,⟨(R u91 Z1387 91),(R (R Z5030 u45 45) u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2250,Z5858,Z2250,Z2250⟩,⟨(R Z3100 u128 128),Z7020,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3489,(R (R Z7369 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u65 Z845 65),(R (R Z4592 u45 45) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1643 96),(R (R Z5277 u45 45) u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2646,Z6266,Z2646,Z2646⟩⟩,⟨⟨Z291,Z3759,(R (R Z7768 u64 64) u128 128),Z291⟩,⟨(R u117 Z1059 117),(R (R Z4752 u78 78) u90 90),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R Z5524 u45 45) u109 109),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2757 53),Z6562,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z515,(R Z4024 u78 78),Z515,Z515⟩,⟨Z1182,(R Z4890 u78 78),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5789 u45 45) u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2939 121),Z6839,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z669,(R Z4258 u90 90),Z669,Z669⟩,⟨(R u91 Z1430 91),Z5061,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2285,Z5966,Z2285,Z2285⟩,⟨Z3183,Z7072,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3545,(R (R Z7452 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z913,(R (R Z4634 u45 45) u109 109),Z913,Z913⟩,⟨(R u65 Z1700 65),Z5296,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2683,Z6334,Z2683,Z2683⟩⟩,⟨⟨Z329,Z3808,Z329,Z329⟩,⟨Z1100,(R Z4780 u78 78),Z1100,Z1100⟩,⟨(R Z1946 u40 40),Z5568,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u117 Z2789 117),Z6682,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4065,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1223 96),(R (R Z4913 u45 45) u109 109),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2181 106),Z5813,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6888,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u47 Z714 47),(R Z4302 u90 90),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1496,Z5112,Z1496,Z1496⟩,⟨(R u47 Z2408 47),Z6030,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3317,Z7132,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3385,(R (R Z7201 u64 64) u128 128),(R u1 Z17 1)⟩,⟨Z745,Z4406,Z745,Z745⟩,⟨Z1553,(R (R Z5168 u45 45) u109 109),Z1553,Z1553⟩,⟨Z2507,Z6126,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z186 1),Z3611,(R (R Z7566 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u4 Z973 4),Z4690,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,(R (R (R Z5382 u45 45) u90 90) u109 109),Z1789,Z1789⟩,⟨Z2715,Z6418,Z2715,Z2715⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3868,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1124,(R Z4824 u78 78),Z1124,Z1124⟩,⟨(R u104 Z2013 104),Z5693,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u117 Z2847 117),Z6739,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z620,(R (R Z4157 u45 45) u109 109),Z620,Z620⟩,⟨Z1314,Z4999,Z1314,Z1314⟩,⟨Z2225,(R (R Z5835 u45 45) u109 109),Z2225,Z2225⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6969,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3443,Z7316,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z783 u32 32),Z4504,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u91 Z1590 91),(R Z5203 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2602,Z6214,Z2602,Z2602⟩⟩,⟨⟨Z249,Z3726,(R (R Z7696 u64 64) u128 128),Z249⟩,⟨(R u68 Z1012 68),(R Z4737 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1828 4),(R Z5402 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z436,(R Z3982 u78 78),Z436,Z436⟩,⟨Z1163,(R (R (R Z4878 u45 45) u78 78) u109 109),Z1163,Z1163⟩,⟨(R u104 Z2071 104),(R (R Z5728 u45 45) u109 109),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2922 57),Z6784,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z657,(R (R Z4222 u45 45) u109 109),Z657,Z657⟩,⟨(R u91 Z1391 91),(R (R Z5034 u45 45) u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2269 106),Z5864,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3104 u128 128),(R (R Z7036 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3498,(R (R Z7391 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z859,Z4602,Z859,Z859⟩,⟨(R u96 Z1653 96),Z5282,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2659,(R (R Z6290 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨Z303,Z3776,(R (R Z7802 u64 64) u128 128),Z303⟩,⟨(R u117 Z1067 117),(R Z4759 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),(R (R Z5534 u45 45) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2761 53),Z6586,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4030 u78 78),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1195,(R Z4894 u78 78),Z1195,Z1195⟩,⟨(R u106 Z2163 106),(R (R Z5793 u45 45) u109 109),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2943 121),Z6852,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z676,(R (R (R Z4281 u45 45) u90 90) u109 109),Z676,Z676⟩,⟨Z1448,Z5072,Z1448,Z1448⟩,⟨Z2362,Z5982,Z2362,Z2362⟩,⟨(R Z3206 u128 128),Z7085,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3566,(R (R Z7473 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z917,(R (R Z4641 u45 45) u109 109),Z917,Z917⟩,⟨(R Z1734 u42 42),Z5305,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2694,(R (R Z6348 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨Z334,Z3827,Z334,Z334⟩,⟨Z1104,(R (R Z4787 u78 78) u90 90),Z1104,Z1104⟩,⟨(R u104 Z1954 104),Z5576,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2809 53),(R (R Z6698 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4088,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1231,(R Z4921 u90 90),Z1231,Z1231⟩,⟨(R u106 Z2185 106),(R (R Z5819 u45 45) u109 109),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2999,(R (R Z6900 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u47 Z718 47),(R Z4308 u90 90),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1500,Z5129,Z1500,Z1500⟩,⟨(R u47 Z2418 47),Z6046,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3331,Z7137,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,Z7253,(R u65 Z22 65)⟩,⟨(R Z754 u111 111),Z4418,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1573,Z5173,Z1573,Z1573⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6154,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3633,(R (R Z7604 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u4 Z982 4),Z4704,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1799,(R Z5388 u90 90),Z1799,Z1799⟩,⟨(R u53 Z2721 53),Z6442,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3876,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1128,(R Z4850 u78 78),Z1128,Z1128⟩,⟨(R u104 Z2057 104),Z5698,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R (R Z2880 u40 40) u64 64),Z6749,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z637,Z4166,Z637,Z637⟩,⟨(R u91 Z1375 91),Z5011,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2237 u111 111),Z5839,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3074 u64 64),(R (R Z6981 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3455,(R (R Z7342 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 Z794 96),(R (R Z4521 u45 45) u109 109),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u91 Z1596 91),(R (R Z5227 u45 45) u109 109),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2610,(R (R Z6232 u64 64) u128 128),Z2610,Z2610⟩⟩,⟨⟨Z264,Z3732,(R (R Z7740 u64 64) u128 128),Z264⟩,⟨Z1018,(R (R (R Z4743 u45 45) u78 78) u109 109),Z1018,Z1018⟩,⟨(R u68 Z1848 68),(R Z5407 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),Z6518,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z461,(R (R Z3988 u78 78) u90 90),Z461,Z461⟩,⟨Z1172,(R (R (R Z4882 u45 45) u78 78) u109 109),Z1172,Z1172⟩,⟨(R u104 Z2077 104),Z5732,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u121 Z2931 121),Z6796,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z661,Z4234,Z661,Z661⟩,⟨Z1409,Z5042,Z1409,Z1409⟩,⟨Z2274,Z5869,Z2274,Z2274⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7049,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3505,Z7401,(R u4 Z147 4)⟩,⟨Z882,Z4612,Z882,Z882⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5287 u45 45) u109 109),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2665,Z6302,Z2665,Z2665⟩⟩,⟨⟨Z315,Z3783,(R (R Z7832 u64 64) u128 128),Z315⟩,⟨Z1077,(R Z4764 u78 78),Z1077,Z1077⟩,⟨(R u117 Z1913 117),Z5555,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2781 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z532,(R Z4038 u78 78),Z532,Z532⟩,⟨(R u96 Z1210 96),(R Z4899 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2169 106),Z5797,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2947 57),Z6865,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z706,(R Z4288 u90 90),Z706,Z706⟩,⟨Z1470,(R (R (R Z5080 u45 45) u90 90) u109 109),Z1470,Z1470⟩,⟨(R (R Z2370 u42 42) u45 45),Z5994,(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,⟨Z3211,Z7093,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3582,(R (R Z7500 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R Z941 u27 27),(R (R Z4647 u45 45) u109 109),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u106 Z1743 106),(R Z5336 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2699,Z6362,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z345 4),Z3831,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1110,(R (R Z4793 u78 78) u90 90),Z1110,Z1110⟩,⟨(R u104 Z1964 104),(R (R Z5655 u45 45) u109 109),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u53 Z2819 53),Z6713,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4092 u45 45) u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4935,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2189,(R (R Z5823 u45 45) u109 109),Z2189,Z2189⟩,⟨(R u57 Z3010 57),Z6919,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z722,Z4376,Z722,Z722⟩,⟨Z1508,Z5134,Z1508,Z1508⟩,⟨(R u47 Z2426 47),Z6074,(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3352,Z7156,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36692 ok36692)
