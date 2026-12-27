import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s27649 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408183) (lf 6936696429023057936404) (lf 286725)) (node (lf 15369281699) (lf 918821190502694940) (lf 15369281699) (lf 15369281699)) (node (lf 466993) (lf 927837188803641390) (lf 466993) (lf 466993)) (node (lf 64328208785445) (lf 1022399588180606988) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 11476770955) (lf 3424615) (lf 8117423164328507850784) (lf 11476770955)) (node (lf 103915728511147) (lf 963883575726948380) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504331) (lf 1026920778652483638) (lf 14698504331) (lf 14698504331)) (node (lf 1941709) (lf 1130506871300915232) (lf 1941709) (lf 1941709))) (node (node (lf 10182981044251920580612) (lf 837756401035460638) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12282388643) (lf 8264979101420431556638) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400632900) (lf 112158239785036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566549) (lf 138001460740158) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537319477269) (lf 1144027563976278094) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548349) (lf 8412553061706957799468) (lf 1548349) (lf 1548349)) (node (lf 68725987057693) (lf 123153356161108) (lf 68725987057693) (lf 68725987057693)) (node (lf 3162371) (lf 6936768482219049484300) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3547567) (lf 7969849205141493235732) (lf 1597579)) (node (lf 6715398561535624495238) (lf 1035922479140667420) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 55531042086981) (lf 1008901982096457774) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 1130524462145044492) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1171471) (lf 3424627) (lf 8117360117232259432486) (lf 1171471)) (node (lf 8707709976289488486540) (lf 117655797940252) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15906611405) (lf 9298077849736501100602) (lf 15906611405) (lf 15906611405)) (node (lf 2089199) (lf 1022438072698765348) (lf 2089199) (lf 2089199))) (node (node (lf 6715326495144419672198) (lf 1008900883457245228) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098981675520901284) (lf 9298086841542593069086) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 135804250415255) (lf 9298167931624653324364) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783975) (lf 138003474006108) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375596055) (lf 1008923970718318597) (lf 6375596055) (lf 6375596055)) (node (lf 4228341815) (lf 8265105209906579554348) (lf 4228341815) (lf 4228341815)) (node (lf 69825498701915) (lf 1008923972329013334) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 7969849200743446724620) (lf 3195149) (lf 3195149)))) (node (node (node (lf 319495) (lf 3408207) (lf 792716004097916950) (lf 319495)) (node (lf 11879653543) (lf 1144009971319816220) (lf 11879653543) (lf 11879653543)) (node (lf 8486430125394151096454) (lf 837769594302578742) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1049465172316979368) (lf 124804099981326) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7600842271574514024582) (lf 3473789) (lf 8117540271112959230008) (lf 7600842271574514024582)) (node (lf 105015240155279) (lf 126451891093532) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405532684431) (lf 8265105217603160948794) (lf 131405532684431) (lf 131405532684431)) (node (lf 958547) (lf 1022424879364341808) (lf 958547) (lf 958547))) (node (node (lf 10268893333) (lf 100064484294710) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091763) (lf 8412697169198452523038) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622509721) (lf 8486466157483194499150) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072827) (lf 7305577262904345001996) (lf 2072827) (lf 2072827))) (node (node (lf 104464276177038) (lf 1144034161046044762) (lf 104464276177038) (lf 104464276177038)) (node (lf 69823216607263) (lf 8486529189186280128556) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825364418591) (lf 9371954915616207143002) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244315) (lf 8117234003248553295886) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1187973) (lf 3391835) (lf 8560280124589605617686) (lf 1187973)) (node (lf 11611234443) (lf 981886979388424220) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 1144014369366638646) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 1022408384944848918) (lf 1958091) (lf 1958091))) (node (node (lf 1319057) (lf 112159246352412) (lf 891817186132803646) (lf 1319057)) (node (lf 97318524526761) (lf 783713204634501150) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728595) (lf 9298185936127558189114) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 124806918553656) (lf 2056439) (lf 2056439))) (node (node (lf 6107389971) (lf 981896877879017548) (lf 6107389971) (lf 6107389971)) (node (lf 8120639543) (lf 6862972516317008347180) (lf 8120639543) (lf 8120639543)) (node (lf 1810525) (lf 1135020364117508174) (lf 1810525) (lf 1810525)) (node (lf 140204310388927) (lf 6789122472035066576908) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 123156108083344) (lf 1144039658738401380) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228358201) (lf 9371765740242601426990) (lf 4228358201) (lf 4228358201)) (node (lf 15101305049) (lf 9371981940512506298464) (lf 15101305049) (lf 15101305049)) (node (lf 3260711) (lf 8117396132835138928654) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3178809) (lf 720657310548230164) (lf 286739)) (node (lf 1368103) (lf 981871586225405980) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 1008901980485746734) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 1022408384273760268) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 909820592747806859) (lf 3211625) (lf 8560172043696106668064) (lf 909820592747806859)) (node (lf 103915728511141) (lf 1144027563506122780) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124504285601153092) (lf 9298194941127789690934) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906676909) (lf 1022438072430329888) (lf 15906676909) (lf 15906676909))) (node (node (lf 47832447049751) (lf 86870344761374) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685090995) (lf 9297996769550045495326) (lf 12685090995) (lf 12685090995)) (node (lf 52232775721031) (lf 8265105227498765598796) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007269) (lf 1022438074846249028) (lf 2007269) (lf 2007269))) (node (node (lf 1302559) (lf 119855693643860) (lf 1302559) (lf 1302559)) (node (lf 33539064438813) (lf 9371783753541599313964) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718491165) (lf 1144039658134208596) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293443) (lf 792710506539778060) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 8117459186528457113620) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 819750793317302300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 9298185929530488422446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 1022398488803180558) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81604190059559036492267526) (lf 3252619) (lf 891803991993270310) (lf 81604190059559036492267526)) (node (lf 34637904994343) (lf 1026940568519524380) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 8265069188806141919290) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 1022418281623388198) (lf 16040911055) (lf 16040911055))) (node (node (lf 7896026205551422750854) (lf 1135001673023848492) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1098981675520786580) (lf 1008893184392724510) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 9076770979996205891734) (lf 9298194953222417596492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 5903597691702104670220) (lf 16577781943) (lf 16577781943))) (node (node (lf 52228882882575) (lf 1026938371845161046) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309039) (lf 9298122878036193493036) (lf 4228309039) (lf 4228309039)) (node (lf 53332690001951) (lf 1026938370838528086) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326223) (lf 7305793435686459179020) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1368199) (lf 3375445) (lf 7305757412386998288406) (lf 1368199)) (node (lf 12416524453) (lf 963870381587218460) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 8043699250522946633782) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 1022408384810631188) (lf 892971) (lf 892971))) (node (node (lf 3288473615) (lf 3383707) (lf 8117423179721670639676) (lf 3288473615)) (node (lf 105015105872015) (lf 139646433427484) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695949) (lf 9371909862027747311674) (lf 1695949) (lf 1695949)) (node (lf 974899) (lf 1022438073504071728) (lf 974899) (lf 974899))) (node (node (lf 10805780629) (lf 1135007170581987382) (lf 10805780629) (lf 10805780629)) (node (lf 101717107859607) (lf 8412724190796216795166) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311374549144) (lf 8265123242996786741326) (lf 119311374549144) (lf 119311374549144)) (node (lf 2072701) (lf 8559955859918876213260) (lf 2072701) (lf 2072701))) (node (node (lf 2214846481) (lf 123154362990688) (lf 2214846481) (lf 2214846481)) (node (lf 105015911243935) (lf 1035922480349102124) (lf 105015911243935) (lf 105015911243935)) (node (lf 105785658228184424664121374) (lf 9371972930014716657754) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490079) (lf 7969669057857863204878) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1253521) (lf 3539291) (lf 6789194540624220913696) (lf 1253521)) (node (lf 12550758563) (lf 102262634922012) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 963870383869182006) (lf 1663051) (lf 1663051)) (node (lf 2056395) (lf 1022421579084578838) (lf 2056395) (lf 2056395))) (node (node (lf 172051) (lf 119855827861532) (lf 8560280146579838173246) (lf 172051)) (node (lf 11879702673) (lf 7896026205547059920926) (lf 11879702673) (lf 11879702673)) (node (lf 14698602707) (lf 9371981919621785370682) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 1022425979681292348) (lf 2056419) (lf 2056419))) (node (node (lf 10404369013426501156874) (lf 112159112495180) (lf 10404369013426501156874) (lf 10404369013426501156874)) (node (lf 101717040758936) (lf 783720901215895596) (lf 101717040758936) (lf 101717040758936)) (node (lf 53332555816989) (lf 1008923970718318676) (lf 53332555816989) (lf 53332555816989)) (node (lf 140204511707326) (lf 8117288045344570212364) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 3422855203) (lf 138547525812344) (lf 3422855203) (lf 3422855203)) (node (lf 4228325409) (lf 7896044228741662457902) (lf 4228325409) (lf 4228325409)) (node (lf 123709823844512) (lf 1035953266674679908) (lf 123709823844512) (lf 123709823844512)) (node (lf 3440941) (lf 8117423154432903200782) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 8117360107336654782484) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1134993975837704220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161584323) (lf 8043744282121173909550) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 1022420478901846028) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 80999653353768227677749252) (lf 3441003) (lf 972865486751203360) (lf 80999653353768227677749252)) (node (lf 130304812916909) (lf 125351037141020) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939107644646129676) (lf 9372080996614564446262) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 1044959918857977888) (lf 1957999) (lf 1957999))) (node (node (lf 118207768879251) (lf 1008893187010068510) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685090981) (lf 8043699237328807100446) (lf 12685090981) (lf 12685090981)) (node (lf 103367511432038939215151174) (lf 9371909871923351961676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 1022438074980466758) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375612447) (lf 126452897726548) (lf 6375612447) (lf 6375612447)) (node (lf 8389107757) (lf 9371873825534146887724) (lf 8389107757) (lf 8389107757)) (node (lf 139103322218701) (lf 139646433427540) (lf 139103322218701) (lf 139103322218701)) (node (lf 3547567) (lf 7969822179145682452492) (lf 3547567) (lf 3547567)))) (node (node (node (lf 303109) (lf 3342663) (lf 6789122477532624715798) (lf 303109)) (node (lf 3825541159) (lf 95663149137948) (lf 3825541159) (lf 3825541159)) (node (lf 56630687948871) (lf 1144009971320422446) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282128667113555558440) (lf 1022408384407977998) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96217938911371) (lf 3449251) (lf 8117414165925346115632) (lf 96217938911371)) (node (lf 91277957943850287122169894) (lf 1144034160575987740) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920480632667160590) (lf 963872580610719802) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040714415) (lf 1022425978204897318) (lf 16040714415) (lf 16040714415))) (node (node (lf 3825410071) (lf 95666437783598) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930775) (lf 8043744273325080887326) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348821) (lf 9372081008709192351820) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121032761) (lf 5534689831825006821388) (lf 8121032761) (lf 8121032761))) (node (node (lf 105014166282391) (lf 117656804851798) (lf 105014166282391) (lf 105014166282391)) (node (lf 8523341871) (lf 8486484153190006341676) (lf 8523341871) (lf 8523341871)) (node (lf 52232909938767) (lf 9371981935014948159574) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162391) (lf 8117540246923703418892) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335889) (lf 3424599) (lf 8117423158830949711894) (lf 335889)) (node (lf 15637881001) (lf 1035927976698888220) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 9371864823832450269238) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 1022424877485293588) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9731956877) (lf 125353251864583) (lf 891816086621175868) (lf 9731956877)) (node (lf 8781442908838841073806) (lf 8264916051025648255006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101173961) (lf 9298140900131284402234) (lf 15101173961) (lf 15101173961)) (node (lf 811059) (lf 1022421581366280248) (lf 811059) (lf 811059))) (node (node (lf 14563942553) (lf 102263507550266) (lf 14563942553) (lf 14563942553)) (node (lf 9076653869361651925158) (lf 8486529181489698734110) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376104027) (lf 1008919574282502222) (lf 6376104027) (lf 6376104027)) (node (lf 1139548161054703836) (lf 7010438364923710062604) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 87046200935750735069642768) (lf 1144037459110920199) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 140200551833775) (lf 1144008871808794668) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690051105) (lf 1135026961187274842) (lf 53332690051105) (lf 53332690051105)) (node (lf 3277089) (lf 7969714093854136991758) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646745) (lf 3514795) (lf 6936804522011184791584) (lf 1646745)) (node (lf 26941055131685) (lf 963882476215304220) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107553867) (lf 8486484158687564480566) (lf 6107553867) (lf 6107553867)) (node (lf 8389501029) (lf 1022438071759241238) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161191059) (lf 126450682527751) (lf 990899676470018116) (lf 14161191059)) (node (lf 3959873587) (lf 819742001653530654) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 8265069198701746569292) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 1044959920737026108) (lf 1859763) (lf 1859763))) (node (node (lf 6241394717) (lf 113258623828046) (lf 6241394717) (lf 6241394717)) (node (lf 105016045559979) (lf 8412535047308448284716) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725718605901) (lf 1008926169741606996) (lf 68725718605901) (lf 68725718605901)) (node (lf 1040509) (lf 8117306059743079727116) (lf 1040509) (lf 1040509))) (node (node (lf 8338730055520019054755) (lf 139647037456504) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 516129) (lf 837765196256067630) (lf 516129) (lf 516129)) (node (lf 811075) (lf 1144039658134372452) (lf 811075) (lf 811075)) (node (lf 3359023) (lf 990869989656068110) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 828743701605318676) (lf 1204359)) (node (lf 127005338443943) (lf 94563637493788) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 8486484154289517969454) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 972854491970469900) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 774698310208405636) (lf 3285391) (lf 8117396144929766834212) (lf 774698310208405636)) (node (lf 130304812884109) (lf 139646433132572) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 8043699252721969889338) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 1022421580024102948) (lf 8523735119) (lf 8523735119))) (node (node (lf 100615985488019) (lf 1134993976576671774) (lf 100615985488019) (lf 100615985488019)) (node (lf 16443187349) (lf 7896134291938117009438) (lf 16443187349) (lf 16443187349)) (node (lf 119311441748167) (lf 9298140910026889052236) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800631) (lf 118753900347480) (lf 8523800631) (lf 8523800631))) (node (node (lf 52229017165839) (lf 138547525812308) (lf 52229017165839) (lf 52229017165839)) (node (lf 16980091067) (lf 1026915279752036396) (lf 16980091067) (lf 16980091067)) (node (lf 138553297944780) (lf 981902374564741206) (lf 138553297944780) (lf 138553297944780)) (node (lf 3227913) (lf 7010609501709550452748) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1351813) (lf 3457357) (lf 7969714098252183502870) (lf 1351813)) (node (lf 7046766629) (lf 1026916379263352860) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821735768226848774) (lf 7896044233139708969014) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257865) (lf 1022424877082640398) (lf 15638257865) (lf 15638257865))) (node (node (lf 6420178585566483398790) (lf 3375485) (lf 8117414170323392626744) (lf 6420178585566483398790)) (node (lf 105015240155307) (lf 1135030259721961500) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893197967) (lf 102262635135034) (lf 13893197967) (lf 13893197967)) (node (lf 1941681) (lf 1044959919260631078) (lf 1941681) (lf 1941681))) (node (node (lf 5972893717) (lf 95666438078510) (lf 5972893717) (lf 5972893717)) (node (lf 93696104730989123407855638) (lf 963857189729648670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103971162662587912732344344) (lf 1144027563506171982) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1024123) (lf 6789068428839538032652) (lf 1024123) (lf 1024123))) (node (node (lf 87971601760398) (lf 1008926172358901850) (lf 87971601760398) (lf 87971601760398)) (node (lf 69823216705591) (lf 8486511174787770613804) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909873183) (lf 8412724223781565628506) (lf 52232909873183) (lf 52232909873183)) (node (lf 3293463) (lf 8560280119092047478796) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1187975) (lf 3211609) (lf 891795195900248086) (lf 1187975)) (node (lf 3959808043) (lf 918836583665713180) (lf 3959808043) (lf 3959808043)) (node (lf 1646791) (lf 9371873831031705026614) (lf 1646791) (lf 1646791)) (node (lf 1941707) (lf 124804502634516) (lf 1941707) (lf 1941707))) (node (node (lf 10805715085) (lf 95666571690012) (lf 7305793463174249873470) (lf 10805715085)) (node (lf 1450033) (lf 9371720695450234617886) (lf 1450033) (lf 1450033)) (node (lf 1679505) (lf 9298167921729048674362) (lf 1679505) (lf 1679505)) (node (lf 2056437) (lf 1022435875017654328) (lf 2056437) (lf 2056437))) (node (node (lf 3959660563) (lf 1144016568860000314) (lf 3959660563) (lf 3959660563)) (node (lf 9076653868811560468630) (lf 9298194927933650157598) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 137453719216338) (lf 1026933972792016974) (lf 137453719216338) (lf 137453719216338)) (node (lf 9335178535360133824700) (lf 8559964867118130970636) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1008894837821472912) (lf 125353252028516) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1144019321196298414) (lf 8264961095818015064110) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6510321753) (lf 9298185957018279116896) (lf 6510321753) (lf 6510321753)) (node (lf 3260709) (lf 8117315068041846112270) (lf 3260709) (lf 3260709)))) (node (node (node (lf 106507) (lf 3457381) (lf 7969840204539308245024) (lf 106507)) (node (lf 90673421238059478307651620) (lf 112158239719452) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 1008906380142968886) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 1022408385615937568) (lf 8389500973) (lf 8389500973))) (node (node (lf 1220629) (lf 138547525812252) (lf 990910671586295896) (lf 1220629)) (node (lf 1532083) (lf 7600896314765679738910) (lf 1532083) (lf 1532083)) (node (lf 51133264076821) (lf 981896874993287244) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389599349) (lf 990896378270679102) (lf 8389599349) (lf 8389599349))) (node (node (lf 4093878285) (lf 1026933973664432206) (lf 4093878285) (lf 4093878285)) (node (lf 1126004373065261234) (lf 7600896322462261133356) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 68725987057749) (lf 1135026961187029076) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389599329) (lf 8117315066942334484492) (lf 8389599329) (lf 8389599329))) (node (node (lf 88255274378863047984037892) (lf 1144052852877934716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094042145) (lf 8043699246124900122670) (lf 4094042145) (lf 4094042145)) (node (lf 1859779) (lf 9372081023002843512934) (lf 1859779) (lf 1859779)) (node (lf 3506479) (lf 675621314274443284) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 155659) (lf 3424567) (lf 7010483405318030360596) (lf 155659)) (node (lf 11611218085) (lf 927828389891653660) (lf 11611218085) (lf 11611218085)) (node (lf 466977) (lf 9298086850338686091310) (lf 466977) (lf 466977)) (node (lf 107598678076773038304280644) (lf 1022405085738827788) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13624254603) (lf 3457383) (lf 855771896439357472) (lf 13624254603)) (node (lf 103915460059301) (lf 981897974504865820) (lf 103915460059301) (lf 103915460059301)) (node (lf 8043708269824413548682) (lf 9298185933928534933558) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941677) (lf 1022424878290599968) (lf 1941677) (lf 1941677))) (node (node (lf 10268876947) (lf 837756401169678366) (lf 10268876947) (lf 10268876947)) (node (lf 12282388627) (lf 8412553054010376405022) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 1135019264605585484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852564565) (lf 1044959920871243838) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537319477261) (lf 1144027564110495822) (lf 33537319477261) (lf 33537319477261)) (node (lf 4094124077) (lf 8486340038001930223660) (lf 4094124077) (lf 4094124077)) (node (lf 68725718556749) (lf 1135030259721961556) (lf 68725718556749) (lf 68725718556749)) (node (lf 3195139) (lf 7231916387398939181068) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3195205) (lf 8117423157731438084116) (lf 1335443)) (node (lf 8486285992611741450374) (lf 94566053412892) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926090784102505085681668) (lf 9298167915131978907694) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8781695141208057757862) (lf 124803965763596) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 25840603766799) (lf 3473779) (lf 8117396146029278461990) (lf 25840603766799)) (node (lf 8707709974640019669132) (lf 1135024762163740700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832738445) (lf 9371864826031473524794) (lf 14832738445) (lf 14832738445)) (node (lf 1958095) (lf 124805576376356) (lf 1958095) (lf 1958095))) (node (node (lf 7895918115861830975622) (lf 1008900883591462956) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098981675520901268) (lf 9371873817837565493278) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1108004270019068102) (lf 9371954907919625748556) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17114783959) (lf 1044959922884509788) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228112399) (lf 1008923973201428566) (lf 4228112399) (lf 4228112399)) (node (lf 4228341807) (lf 8412679162496524402732) (lf 4228341807) (lf 4228341807)) (node (lf 53332690034719) (lf 9298167937122211463254) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162383) (lf 8117423153333391573004) (lf 3162383) (lf 3162383)))) (node (node (node (lf 581639) (lf 3440975) (lf 7969822184643240591382) (lf 581639)) (node (lf 12416524455) (lf 837769590141796380) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 9297996782744185028662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 1044959917650018318) (lf 893027) (lf 893027))) (node (node (lf 1187857) (lf 3506557) (lf 972878680890736696) (lf 1187857)) (node (lf 131404458762415) (lf 1135033558256893980) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071970524325265550) (lf 8486466146488078221370) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958515) (lf 1022425978875985968) (lf 958515) (lf 958515))) (node (node (lf 10805780631) (lf 981884783251111990) (lf 10805780631) (lf 10805780631)) (node (lf 105015777091751) (lf 981871588239163422) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866687688) (lf 963883578008715342) (lf 123159866687688) (lf 123159866687688)) (node (lf 2089211) (lf 7969660049559096819724) (lf 2089211) (lf 2089211))) (node (node (lf 1318945) (lf 1144034160575987719) (lf 1318945) (lf 1318945)) (node (lf 105015911309487) (lf 1026915281094344748) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364353055) (lf 8486529214475047567450) (lf 69825364353055) (lf 69825364353055)) (node (lf 3277083) (lf 666610816484802574) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253509) (lf 3440987) (lf 8117306070738196004896) (lf 1253509)) (node (lf 11745452195) (lf 1008908577555300380) (lf 11745452195) (lf 11745452195)) (node (lf 1777865) (lf 8043744286519220420662) (lf 1777865) (lf 1777865)) (node (lf 1958059) (lf 1022413882503069718) (lf 1958059) (lf 1958059))) (node (node (lf 1450129) (lf 113258623778844) (lf 8117540274411494113342) (lf 1450129)) (node (lf 97318524526737) (lf 9297942726354516951070) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839167571) (lf 9371972912422530613306) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 1044959920468590648) (lf 2023651) (lf 2023651))) (node (node (lf 6107389963) (lf 1008918475643289676) (lf 6107389963) (lf 6107389963)) (node (lf 11511308765289750265880) (lf 8043564137036567134252) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555817045) (lf 1144027563506466894) (lf 53332555817045) (lf 53332555817045)) (node (lf 140204511772910) (lf 6936696424625011425292) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1335331) (lf 1144040758115811430) (lf 1335331) (lf 1335331)) (node (lf 4228358177) (lf 7527109347266800336942) (lf 4228358177) (lf 4228358177)) (node (lf 123709890961569) (lf 1135030259722158176) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309863) (lf 828740403070435342) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548899) (lf 3277113) (lf 8560009907512451268628) (lf 548899)) (node (lf 30239724216359) (lf 1008893184392282140) (lf 30239724216359) (lf 30239724216359)) (node (lf 4765294659) (lf 95665565368366) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 1022413881831981068) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1155085) (lf 3309929) (lf 891800693458386976) (lf 1155085)) (node (lf 97318390243469) (lf 117653516222492) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249052438445024641036) (lf 9371981917422762115126) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16980484301) (lf 1130524463487221792) (lf 16980484301) (lf 16980484301))) (node (node (lf 84022336846697872777953286) (lf 963857190602063902) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416606357) (lf 9371783745845017919518) (lf 12416606357) (lf 12416606357)) (node (lf 52232775720983) (lf 8486466156383682871372) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 124807723860036) (lf 2023543) (lf 2023543))) (node (node (lf 2214846487) (lf 123154228576340) (lf 2214846487) (lf 2214846487)) (node (lf 68723570860077) (lf 918828887621337132) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890977997) (lf 1135033558256894036) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326211) (lf 6936804511016068513804) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3211591) (lf 8117540251321749930004) (lf 1089541)) (node (lf 1384489) (lf 837765192095219740) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 1035923579860729902) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498697) (lf 1022399588314824718) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81605370651179753903570950) (lf 3375481) (lf 6936804530807277813808) (lf 81605370651179753903570950)) (node (lf 26941189316623) (lf 1035947767908483100) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 927843785873408058) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 1022420480646676518) (lf 16040911023) (lf 16040911023))) (node (node (lf 1253401) (lf 1144008872278605868) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 86869472346142) (lf 1499191) (lf 1499191)) (node (lf 1108004270018969750) (lf 9371981929517390020684) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16577650871) (lf 6936615359831718608908) (lf 16577650871) (lf 16577650871))) (node (node (lf 52231030431767) (lf 1035945570965700694) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228309023) (lf 9371909854331165917228) (lf 4228309023) (lf 4228309023)) (node (lf 69825498701903) (lf 9371972927815693402198) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178773) (lf 8117450174931155845132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1630343) (lf 3424597) (lf 7969840199041750106134) (lf 1630343)) (node (lf 15637749925) (lf 981884780365135900) (lf 15637749925) (lf 15637749925)) (node (lf 4899528773) (lf 8265060179407863906358) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 1022413882368851988) (lf 909355) (lf 909355))) (node (node (lf 2214731789) (lf 3408255) (lf 855787289602146364) (lf 2214731789)) (node (lf 131404458745999) (lf 1144052852273938460) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695945) (lf 8265123232001670463546) (lf 1695945) (lf 1695945)) (node (lf 1007699) (lf 1130524464560963632) (lf 1007699) (lf 1007699))) (node (node (lf 12416393365) (lf 1135007170716205110) (lf 12416393365) (lf 12416393365)) (node (lf 105015642841239) (lf 1008893186003435550) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008925627905540248) (lf 981897976518230094) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389369917) (lf 5903633720499123699724) (lf 8389369917) (lf 8389369917))) (node (node (lf 6509830175) (lf 1135030260460388448) (lf 6509830175) (lf 6509830175)) (node (lf 140200551866543) (lf 9298194935630231552044) (lf 140200551866543) (lf 140200551866543)) (node (lf 1843297) (lf 1035947769116541018) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 8117243010447808053262) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384593) (lf 3244383) (lf 6936768493214165762080) (lf 1384593)) (node (lf 12550758539) (lf 1135009369000722460) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 9298122883533751631926) (lf 5302231115) (lf 5302231115)) (node (lf 2056363) (lf 1022424877619511318) (lf 2056363) (lf 2056363))) (node (node (lf 188435) (lf 125353251864604) (lf 1044939574134685758) (lf 188435)) (node (lf 11879686313) (lf 8043600158137004769310) (lf 11879686313) (lf 11879686313)) (node (lf 14430134467) (lf 1135009369001230394) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 972880880249536572) (lf 2056403) (lf 2056403))) (node (node (lf 2214830101) (lf 112159246712908) (lf 2214830101) (lf 2214830101)) (node (lf 1531963) (lf 9297942734051098345516) (lf 1531963) (lf 1531963)) (node (lf 51133398294605) (lf 117655797940308) (lf 51133398294605) (lf 51133398294605)) (node (lf 1148555360443678910) (lf 720652912501719052) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 11208532131) (lf 139646433427461) (lf 11208532131) (lf 11208532131)) (node (lf 516153) (lf 8043618181331607306286) (lf 516153) (lf 516153)) (node (lf 1859683) (lf 9298194966416557129828) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 855762000834707470) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 792714904586289172) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 1144001175226662940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624729795) (lf 8265105211006091182126) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 1022421578413490188) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000833945388945089052676) (lf 3457387) (lf 990879885260718112) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 126450682986524) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124504285601103884) (lf 7600977394952135344186) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8523735143) (lf 1022408385884373028) (lf 8523735143) (lf 8523735143))) (node (node (lf 100615985504407) (lf 86870345056286) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685090965) (lf 8265060166213724373022) (lf 12685090965) (lf 12685090965)) (node (lf 103367511432038939215151126) (lf 8265123241897275113548) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 124807858077766) (lf 8121147447) (lf 8121147447))) (node (node (lf 18144022421519) (lf 8926462036) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389107741) (lf 963864884029325356) (lf 8389107741) (lf 8389107741)) (node (lf 123160135155916) (lf 1144052852273938516) (lf 123160135155916) (lf 123160135155916)) (node (lf 3383707) (lf 8117396131735627300876) (lf 3383707) (lf 3383707)))) (node (node (node (lf 565253) (lf 3375437) (lf 6936696430122569564182) (lf 565253)) (node (lf 7046766631) (lf 963865983540641820) (lf 7046766631) (lf 7046766631)) (node (lf 98530627489893313900199942) (lf 9372080992216517935150) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757367775272) (lf 1022413881966198798) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 113810124955787) (lf 3473785) (lf 8117423173124600873008) (lf 113810124955787)) (node (lf 91277957943850287122169870) (lf 1026943867054456860) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920488879339945998) (lf 981886979388637242) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1958121) (lf 1022435873809694758) (lf 1958121) (lf 1958121))) (node (node (lf 5972893719) (lf 963865986695086126) (lf 5972893719) (lf 5972893719)) (node (lf 31339772698647) (lf 8265105202209998159902) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 981897974504915022) (lf 66526426882133) (lf 66526426882133)) (node (lf 8120901689) (lf 5903624713299868942348) (lf 8120901689) (lf 8120901689))) (node (node (lf 105014166282383) (lf 1144031962022789206) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341855) (lf 981879284820557868) (lf 8523341855) (lf 8523341855)) (node (lf 69825364451415) (lf 1135024762164019286) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211543) (lf 972854491634925580) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598033) (lf 3473751) (lf 855766398881218582) (lf 598033)) (node (lf 1400875) (lf 100063611633692) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 8043708257722201391158) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 1022425976996937748) (lf 1958125) (lf 1958125))) (node (node (lf 10805715087) (lf 86870478536732) (lf 8117540273311982485564) (lf 10805715087)) (node (lf 8781505959783715651726) (lf 8412490003615593103390) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1679561) (lf 9371927876426256826426) (lf 1679561) (lf 1679561)) (node (lf 679987) (lf 1022424879901212728) (lf 679987) (lf 679987))) (node (node (lf 14564139161) (lf 963872583764852794) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651925142) (lf 1026907584512950302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376087635) (lf 9298167932724164952142) (lf 6376087635) (lf 6376087635)) (node (lf 1139548161054703804) (lf 7969669056758351577100) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 123705863954585) (lf 1144037459715145824) (lf 123705863954585) (lf 123705863954585)) (node (lf 140200551833759) (lf 9372080991117006307372) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510338137) (lf 1144034160576233562) (lf 6510338137) (lf 6510338137)) (node (lf 3178789) (lf 8117288046444081840142) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1646761) (lf 3375461) (lf 7969822190140798730272) (lf 1646761)) (node (lf 26941055082509) (lf 981896874993221660) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 981884782378696758) (lf 13893214411) (lf 13893214411)) (node (lf 7315693645) (lf 124804636852246) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013723795) (lf 126452897726492) (lf 8560280149878373056580) (lf 12013723795)) (node (lf 3959840803) (lf 9297978755151535980574) (lf 3959840803) (lf 3959840803)) (node (lf 981902380672499858) (lf 927853681478058060) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1728691) (lf 1022424880303865918) (lf 1728691) (lf 1728691))) (node (node (lf 1946329101) (lf 963883578881130574) (lf 1946329101) (lf 1946329101)) (node (lf 103916399648939) (lf 819749698234925100) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398229021) (lf 1026940568519524436) (lf 51133398229021) (lf 51133398229021)) (node (lf 8523817057) (lf 8560027917512914272268) (lf 8523817057) (lf 8523817057))) (node (node (lf 1351717) (lf 1144052852273938437) (lf 1351717) (lf 1351717)) (node (lf 4094107697) (lf 9297996778346138517550) (lf 4094107697) (lf 4094107697)) (node (lf 811043) (lf 9372081021903331885156) (lf 811043) (lf 811043)) (node (lf 3408175) (lf 7305586274501646270484) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 7010609506107596963860) (lf 1597575)) (node (lf 127005875314855) (lf 963864884028997660) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734412128323) (lf 981880384332185646) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108608413863) (lf 1022435872064864268) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918813498284261508) (lf 3482023) (lf 8117414159328276348964) (lf 918813498284261508)) (node (lf 6936768500368374268044) (lf 981902372551442460) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849485) (lf 8265060181606887161914) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735087) (lf 1022424878559035428) (lf 8523735087) (lf 8523735087))) (node (node (lf 118208171532435) (lf 1144001175697211422) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684927125) (lf 8043708244528061857822) (lf 12684927125) (lf 12684927125)) (node (lf 119311441748119) (lf 9371927886321861476428) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 124809066037336) (lf 7986798679) (lf 7986798679))) (node (node (lf 52231030448159) (lf 139646903238740) (lf 52231030448159) (lf 52231030448159)) (node (lf 16980091053) (lf 94566053740588) (lf 16980091053) (lf 16980091053)) (node (lf 138553499295948) (lf 9298140915524447191126) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260681) (lf 7305757406889440149516) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1613957) (lf 3490125) (lf 8117288050842128351254) (lf 1613957)) (node (lf 3825606697) (lf 1035923578652311580) (lf 3825606697) (lf 3825606697)) (node (lf 127008023060679) (lf 8043618185729653817398) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257833) (lf 1022425976594284558) (lf 15638257833) (lf 15638257833))) (node (node (lf 7600770206283894702214) (lf 3391869) (lf 8117423177522647384120) (lf 7600770206283894702214)) (node (lf 97318524510351) (lf 1144037459110920220) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893165199) (lf 1135009369000935482) (lf 13893165199) (lf 13893165199)) (node (lf 1908913) (lf 1022418282294476848) (lf 1908913) (lf 1908913))) (node (node (lf 3825475609) (lf 1144009971790233646) (lf 3825475609) (lf 3825475609)) (node (lf 93696104703966975552176150) (lf 9298122870339612098590) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103972048137830297584074776) (lf 8043744299713359953998) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1040507) (lf 6936642381429482881036) (lf 1040507) (lf 1040507))) (node (node (lf 104464343359638) (lf 1026940570734198874) (lf 104464343359638) (lf 104464343359638)) (node (lf 69823216705583) (lf 1008900882584829996) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451359) (lf 8486511200076538052698) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326231) (lf 1044912086343991308) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1253511) (lf 3277145) (lf 8117540252421261557782) (lf 1253511)) (node (lf 11745468587) (lf 927843783054671900) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 981884780365381686) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 1044959918052671508) (lf 1941675) (lf 1941675))) (node (node (lf 11879456909) (lf 100064618266652) (lf 7969876249829001691198) (lf 11879456909)) (node (lf 3288719405) (lf 6862972508620426952734) (lf 3288719405) (lf 3288719405)) (node (lf 1843401) (lf 9371954898024021098554) (lf 1843401) (lf 1843401)) (node (lf 2007267) (lf 1022438074040942648) (lf 2007267) (lf 2007267))) (node (node (lf 3959660555) (lf 927853682350473292) (lf 3959660555) (lf 3959660555)) (node (lf 1515577) (lf 1134993975838441502) (lf 1515577) (lf 1515577)) (node (lf 137453719216330) (lf 9371972923417646891086) (lf 137453719216330) (lf 137453719216330)) (node (lf 2089087) (lf 6051252709085342334988) (lf 2089087) (lf 2089087))) (node (node (lf 123156108132504) (lf 1135032459483644004) (lf 123156108132504) (lf 123156108132504)) (node (lf 1144019321196298398) (lf 8486322024702932336686) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 53332555800609) (lf 9371972933313251541088) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309861) (lf 6936768483318561112078) (lf 3309861) (lf 3309861)))) (node (node (node (lf 122891) (lf 3506533) (lf 8117414157129253093408) (lf 122891)) (node (lf 90673421238059478307651596) (lf 1135019264605519900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698537163) (lf 9298167919530025418806) (lf 14698537163) (lf 14698537163)) (node (lf 7315497005) (lf 1022413883174158368) (lf 7315497005) (lf 7315497005))) (node (node (lf 46731190509587) (lf 139646903238684) (lf 1044953867785846872) (lf 46731190509587)) (node (lf 1466531) (lf 837756397747126302) (lf 1466531) (lf 1466531)) (node (lf 48933972254741) (lf 1008918473160163404) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131109) (lf 1022438074443595838) (lf 8121131109) (lf 8121131109))) (node (node (lf 6241361933) (lf 1035941172919189582) (lf 6241361933) (lf 6241361933)) (node (lf 1126004373065261226) (lf 7896044227642150830124) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 53332555767837) (lf 1144034160575987796) (lf 53332555767837) (lf 53332555767837)) (node (lf 1024121) (lf 747674510265991180) (lf 1024121) (lf 1024121))) (node (node (lf 10773348921001831055364) (lf 783713199668314140) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 499761) (lf 918829989548884014) (lf 499761) (lf 499761)) (node (lf 1859747) (lf 1144052852273938552) (lf 1859747) (lf 1859747)) (node (lf 3522863) (lf 6125039689778361270292) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 286731) (lf 3473719) (lf 7969714097152671875092) (lf 286731)) (node (lf 15369347237) (lf 86867055984668) (lf 15369347237) (lf 15369347237)) (node (lf 401441) (lf 9371873826633658515502) (lf 401441) (lf 401441)) (node (lf 107598678076771388835266596) (lf 720652914447876108) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476787339) (lf 3506535) (lf 7305793446681575456800) (lf 11476787339)) (node (lf 95119232770189) (lf 113257751363612) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 9371972910223507357750) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 1022425977802244128) (lf 16980484325) (lf 16980484325))) (node (node (lf 83572884127876) (lf 927828393583034398) (lf 83572884127876) (lf 83572884127876)) (node (lf 12550824099) (lf 8486340030305348829214) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726246480931749908) (lf 1144026463994544204) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549861) (lf 1022425980218163268) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537050976269) (lf 117656670355540) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094124061) (lf 837764096744439852) (lf 4094124061) (lf 4094124061)) (node (lf 51132995575837) (lf 1144037459110920276) (lf 51132995575837) (lf 51132995575837)) (node (lf 3227907) (lf 7969786150348663422988) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3260741) (lf 855765299369590804) (lf 1597587)) (node (lf 8486322021408760414342) (lf 1135001672419213340) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907840311491) (lf 9371954891426951331886) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 137998105296908) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 43433863553039) (lf 3506547) (lf 8117414160427787976742) (lf 43433863553039)) (node (lf 8707709976289488437388) (lf 1144031961552699420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906480269) (lf 927843783457488954) (lf 15906480269) (lf 15906480269)) (node (lf 1958063) (lf 1044959919126413348) (lf 1958063) (lf 1958063))) (node (node (lf 7896026202252887867526) (lf 1026915281966759980) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1098979476094877844) (lf 963857187447930910) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 972895731106496662) (lf 9371972922318135263308) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17114783927) (lf 127558583386206) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375596047) (lf 1008923973335646294) (lf 6375596047) (lf 6375596047)) (node (lf 4228341791) (lf 8486466138791496826924) (lf 4228341791) (lf 4228341791)) (node (lf 53332690001999) (lf 9371954913417183887446) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244303) (lf 855760901323079692) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1171591) (lf 3457359) (lf 8117396137233185439766) (lf 1171591)) (node (lf 15637749927) (lf 927841584031383580) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489772093574) (lf 9371783759039157452854) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1007725) (lf 1022405086275698708) (lf 1007725) (lf 1007725))) (node (node (lf 1140973581) (lf 3539325) (lf 990893079400251448) (lf 1140973581)) (node (lf 131403519221903) (lf 1144040757645852700) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893214409) (lf 963872582892437562) (lf 13893214409) (lf 13893214409)) (node (lf 974947) (lf 972874283179769904) (lf 974947) (lf 974947))) (node (node (lf 12416393367) (lf 1026920779524898870) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091735) (lf 9298140884738121613342) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008925627905540248) (lf 9298122896727891165262) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056411) (lf 8117234002149041668108) (lf 2056411) (lf 2056411))) (node (node (lf 2214846493) (lf 1144034161180262490) (lf 2214846493) (lf 2214846493)) (node (lf 105015911309471) (lf 9298185928430976794668) (lf 105015911309471) (lf 105015911309471)) (node (lf 105784551419033653416149022) (lf 1026940569861783642) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440925) (lf 5903633721598635327502) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1384581) (lf 3473755) (lf 738678306127511584) (lf 1384581)) (node (lf 12550791339) (lf 1026922976333217820) (lf 12550791339) (lf 12550791339)) (node (lf 1908937) (lf 8265105215404137693238) (lf 1908937) (lf 1908937)) (node (lf 1859787) (lf 1022418280549646358) (lf 1859787) (lf 1859787))) (node (node (lf 1204243) (lf 9060384796) (lf 972881979425620030) (lf 1204243)) (node (lf 11879702701) (lf 9371729702649489375262) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 1035930176930496570) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 1022421581634715708) (lf 2023635) (lf 2023635))) (node (node (lf 10404368998033204068362) (lf 1026932874152804428) (lf 10404368998033204068362) (lf 10404368998033204068362)) (node (lf 12416639145) (lf 8264925065921484406828) (lf 12416639145) (lf 12416639145)) (node (lf 53332555817037) (lf 9372081009808703979598) (lf 53332555817037) (lf 53332555817037)) (node (lf 1148555360443678910) (lf 7010483400919983849484) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2617548835) (lf 1144040758250029158) (lf 2617548835) (lf 2617548835)) (node (lf 516157) (lf 7600896323561772761134) (lf 516157) (lf 516157)) (node (lf 15101304993) (lf 1144037459111116896) (lf 15101304993) (lf 15101304993)) (node (lf 3375405) (lf 8117414147233648443406) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309881) (lf 8117315071340380995604) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 1026907583170199580) (lf 56628540203047) (lf 56628540203047)) (node (lf 13356277955) (lf 1135002771931168814) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 828739303894351884) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 24740957921293) (lf 3359083) (lf 8560181050895361425440) (lf 24740957921293)) (node (lf 130304007577765) (lf 119852807913500) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124496039062568972) (lf 1135007169977974838) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484269) (lf 124805307940896) (lf 16980484269) (lf 16980484269))) (node (node (lf 84023517438318590189256710) (lf 981871589245796382) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685041829) (lf 918821191039942686) (lf 12685041829) (lf 12685041829)) (node (lf 48934106488855) (lf 963882478497087564) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 1044959921273897028) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214846479) (lf 125353251864660) (lf 2214846479) (lf 2214846479)) (node (lf 68723570860061) (lf 9371864818334892130348) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 1144040757645852756) (lf 139103322218715) (lf 139103322218715)) (node (lf 3416479) (lf 7010591487311040937996) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106501) (lf 3260743) (lf 990873288190951444) (lf 106501)) (node (lf 2751782949) (lf 918829986595848220) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878448541828) (lf 9298194936729743179822) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738633) (lf 1022405085873045518) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81605370723245044522893318) (lf 3408249) (lf 8117396151526836600880) (lf 81605370723245044522893318)) (node (lf 34637904994319) (lf 119854821228572) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232104501263) (lf 9298086856935755857978) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718415) (lf 1022421580158320678) (lf 17114718415) (lf 17114718415))) (node (node (lf 1677910037) (lf 1144008872412823596) (lf 1677910037) (lf 1677910037)) (node (lf 31339772796967) (lf 1134993975838146590) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108003719927611542) (lf 1135019264605880396) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147497) (lf 8117206980551277395980) (lf 8121147497) (lf 8121147497))) (node (node (lf 86441664369572614550765582) (lf 1035945571099918422) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341879) (lf 8265123224305089069100) (lf 8523341879) (lf 8523341879)) (node (lf 53332689936415) (lf 1035945570093285462) (lf 53332689936415) (lf 53332689936415)) (node (lf 3195157) (lf 8117459182130410602508) (lf 3195157) (lf 3195157)))) (node (node (node (lf 139271) (lf 3473749) (lf 8117414151631694954518) (lf 139271)) (node (lf 12416589993) (lf 1008906378532012060) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 918834387595395126) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 1022420479438716948) (lf 811051) (lf 811051))) (node (node (lf 3288473613) (lf 3473791) (lf 8117450201319434911804) (lf 3288473613)) (node (lf 7010555477762724118670) (lf 6862963501421172195358) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1843407) (lf 8486484160886587736122) (lf 1843407) (lf 1843407)) (node (lf 1007667) (lf 124806381682736) (lf 1007667) (lf 1007667))) (node (node (lf 14563877013) (lf 1144014369836744758) (lf 14563877013) (lf 14563877013)) (node (lf 135802505322647) (lf 9298167906335885885470) (lf 135802505322647) (lf 135802505322647)) (node (lf 123159866572952) (lf 9298140911126400680014) (lf 123159866572952) (lf 123159866572952)) (node (lf 114852565098911132447113276) (lf 6493929530858903093260) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214830097) (lf 1144037459110920197) (lf 2214830097) (lf 2214830097)) (node (lf 140200551866527) (lf 9371981911925203976236) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690051161) (lf 9298194960918998990938) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211553) (lf 675618015739559950) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646737) (lf 3318163) (lf 8117360113933724549152) (lf 1646737)) (node (lf 6862972516324592599178) (lf 1144016568389681180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5167996995) (lf 9371909859828724056118) (lf 5167996995) (lf 5167996995)) (node (lf 1663147) (lf 1022425977131155478) (lf 1663147) (lf 1663147))) (node (node (lf 10134659219) (lf 125353386082332) (lf 8117459212916736180292) (lf 10134659219)) (node (lf 11879686289) (lf 8264961087021922041886) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 1144016568390189114) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 1022435875286089788) (lf 2056371) (lf 2056371))) (node (node (lf 2214830093) (lf 1144026464464650316) (lf 2214830093) (lf 2214830093)) (node (lf 4228358203) (lf 8043600165833586163756) (lf 4228358203) (lf 4228358203)) (node (lf 68725718605909) (lf 1135024762163740756) (lf 68725718605909) (lf 68725718605909)) (node (lf 8523849849) (lf 8560009903114404757516) (lf 8523849849) (lf 8523849849))) (node (node (lf 11476967587) (lf 139646903238776) (lf 11476967587) (lf 11476967587)) (node (lf 4228259873) (lf 8264979110216524578862) (lf 4228259873) (lf 4228259873)) (node (lf 827491) (lf 9371981942711529554020) (lf 827491) (lf 827491)) (node (lf 3506477) (lf 8117450176030667472910) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 6936804515414115024916) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 783720896249823260) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14161600707) (lf 963865985822670894) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 1022424876948422668) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 95117487743115) (lf 3506539) (lf 8117315080136474017828) (lf 95117487743115)) (node (lf 130304812884133) (lf 8053751836) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832738507) (lf 918836584202731578) (lf 14832738507) (lf 14832738507)) (node (lf 7449927759) (lf 1022418281489170468) (lf 7449927759) (lf 7449927759))) (node (node (lf 118208171548823) (lf 86870479274014) (lf 118208171548823) (lf 118208171548823)) (node (lf 16443220153) (lf 918821193455861790) (lf 16443220153) (lf 16443220153)) (node (lf 103367511405016791359471638) (lf 8486484170782192386124) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800679) (lf 1044959921408114758) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636831121431) (lf 9060679764) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723570745373) (lf 981879282807242796) (lf 68723570745373) (lf 68723570745373)) (node (lf 138553499295962) (lf 8265123247394833252438) (lf 138553499295962) (lf 138553499295962)) (node (lf 3178761) (lf 828739303558807564) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155205) (lf 3391821) (lf 7010483406417541988374) (lf 1155205)) (node (lf 3288670245) (lf 981880382318559260) (lf 3288670245) (lf 3288670245)) (node (lf 98531217785703672605851654) (lf 7600896327959819272246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757233557544) (lf 1022418280012775438) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 113811198697611) (lf 3187075) (lf 855780692532379696) (lf 113811198697611)) (node (lf 91277957943849737030778894) (lf 1035951066443415580) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644899552838074382) (lf 1008908577555513402) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958065) (lf 1022438072832983078) (lf 1958065) (lf 1958065))) (node (node (lf 2214797333) (lf 981880385204600878) (lf 2214797333) (lf 2214797333)) (node (lf 34638307581975) (lf 8412679154799943008286) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 1008919572671791182) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 6124985642184786214924) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 105014031999119) (lf 1144031962157006934) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576148527) (lf 9371927868729675431980) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909938719) (lf 1144031961552978006) (lf 52232909938719) (lf 52232909938719)) (node (lf 3227927) (lf 8560262104693537964044) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598057) (lf 3539287) (lf 8117450180428713984022) (lf 598057)) (node (lf 3154485291) (lf 1135007169977434140) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 927841586850152502) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 1022438071625023508) (lf 1941731) (lf 1941731))) (node (node (lf 11879456911) (lf 94567060045852) (lf 972880879913992252) (lf 11879456911)) (node (lf 8781505959783715618958) (lf 774706005379743774) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1843405) (lf 8486511182484352008250) (lf 1843405) (lf 1843405)) (node (lf 111830139851395718072385586) (lf 1022425979412856888) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3959676957) (lf 1026922978548154426) (lf 3959676957) (lf 3959676957)) (node (lf 9076626847213796245654) (lf 9298185920734395400222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961290) (lf 9371954909019137376334) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1139548161054572732) (lf 8117243009348296425484) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 123705863954577) (lf 1035953267547095140) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200551768223) (lf 6863008546213539004462) (lf 140200551768223) (lf 140200551768223)) (node (lf 53332690018337) (lf 9372081016405773746266) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195173) (lf 720654012013346830) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7379454317793767374980) (lf 3391845) (lf 8117396142730743578656) (lf 7379454317793767374980)) (node (lf 33538393350157) (lf 1008918473160097820) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 9298140897932261146678) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 1044959918186889238) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161207443) (lf 8926461980) (lf 8117540278809540624454) (lf 14161207443)) (node (lf 3959840787) (lf 9371765731446508404766) (lf 3959840787) (lf 3959840787)) (node (lf 51132995625029) (lf 9371873843126332932172) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056518695862450) (lf 1022425979815510078) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4093878293) (lf 981897977524863054) (lf 4093878293) (lf 4093878293)) (node (lf 105015911276715) (lf 9297978762848117375020) (lf 105015911276715) (lf 105015911276715)) (node (lf 68725718605853) (lf 1035947767908483156) (lf 68725718605853) (lf 68725718605853)) (node (lf 1040505) (lf 6789149493632830849036) (lf 1040505) (lf 1040505))) (node (node (lf 55528357437477) (lf 1144052852743716988) (lf 55528357437477) (lf 55528357437477)) (node (lf 4094107681) (lf 9371783754641110941742) (lf 4094107681) (lf 4094107681)) (node (lf 1876195) (lf 1135033558257041510) (lf 1876195) (lf 1876195)) (node (lf 3440943) (lf 7969669061156398088212) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 8117414150532183326740) (lf 1204363)) (node (lf 100617059360931) (lf 981879282806915100) (lf 100617059360931) (lf 100617059360931)) (node (lf 55530505150531) (lf 9298140893534214635566) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 1130522263121756172) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891447050372) (lf 3359091) (lf 8117423166527531106340) (lf 918828891447050372)) (node (lf 8707709976289488486564) (lf 1008923970718318620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14832738501) (lf 8486421110491804434490) (lf 14832738501) (lf 14832738501)) (node (lf 7449731119) (lf 1022425978070679588) (lf 7449731119) (lf 7449731119))) (node (node (lf 118209782145171) (lf 1144001175831429150) (lf 118209782145171) (lf 118209782145171)) (node (lf 16443220133) (lf 8265069173412979130398) (lf 16443220133) (lf 16443220133)) (node (lf 135804250415303) (lf 8486511192379956658252) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 1044959922616074328) (lf 7986798647) (lf 7986798647))) (node (node (lf 2080563215) (lf 139647037456468) (lf 2080563215) (lf 2080563215)) (node (lf 138551150198956) (lf 1144008871808499756) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332690034775) (lf 9371927891819419615318) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293449) (lf 7969840193544191967244) (lf 3293449) (lf 3293449)))) (node (node (node (lf 122887) (lf 3539277) (lf 720658410059857942) (lf 122887)) (node (lf 7046897705) (lf 95665565057052) (lf 7046897705) (lf 7046897705)) (node (lf 127008023109831) (lf 8264979114614571089974) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241481) (lf 1022435872199081998) (lf 15638241481) (lf 15638241481))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 855785090578890808) (lf 7600842263877932630150)) (node (lf 105015240155303) (lf 1135032458745249820) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040714383) (lf 1144016568389894202) (lf 16040714383) (lf 16040714383)) (node (lf 130857723297968) (lf 1022420481317765168) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 5972959257) (lf 1144009971924451374) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407757334) (lf 9371909846634584522782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103972048137830297449857048) (lf 8265105228598277226574) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1007707) (lf 7010429357724455305228) (lf 1007707) (lf 1007707))) (node (node (lf 104464343359630) (lf 119855693889626) (lf 104464343359630) (lf 104464343359630)) (node (lf 34638307647519) (lf 9298167914032467279916) (lf 34638307647519) (lf 34638307647519)) (node (lf 69825364418639) (lf 1008926171352268890) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162395) (lf 5534689832924518449166) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1384583) (lf 3342681) (lf 972859989193064470) (lf 1384583)) (node (lf 11611234467) (lf 102260219002908) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 1008906378532257846) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 1022405086409916438) (lf 1958115) (lf 1958115))) (node (node (lf 1187981) (lf 102263507337244) (lf 8117450202418946539582) (lf 1187981)) (node (lf 3288702993) (lf 7895990176750040891422) (lf 3288702993) (lf 3288702993)) (node (lf 1843345) (lf 8486529196882861523002) (lf 1843345) (lf 1843345)) (node (lf 2007251) (lf 1130524465097834552) (lf 2007251) (lf 2007251))) (node (node (lf 6107389981) (lf 963882479369502796) (lf 6107389981) (lf 6107389981)) (node (lf 3825655849) (lf 1144001175227400222) (lf 3825655849) (lf 3825655849)) (node (lf 1126020867820241098) (lf 1035941172046774350) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8523604031) (lf 6125039685380314759180) (lf 8523604031) (lf 8523604031))) (node (node (lf 123156108132496) (lf 1144039658604183652) (lf 123156108132496) (lf 123156108132496)) (node (lf 1144019321196232862) (lf 819750797746552878) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6510321697) (lf 1035951067651424352) (lf 6510321697) (lf 6510321697)) (node (lf 3162407) (lf 8117360104038119899150) (lf 3162407) (lf 3162407)))) (node (node (node (lf 352267) (lf 3359079) (lf 846764697184600096) (lf 352267)) (node (lf 90673421238057828838834188) (lf 1144026463994478620) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893197963) (lf 9371954895824997842998) (lf 13893197963) (lf 13893197963)) (node (lf 1941733) (lf 1022418281220735008) (lf 1941733) (lf 1941733))) (node (node (lf 10182728842672787832836) (lf 139647037456412) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1466515) (lf 7896044219945569435678) (lf 1466515) (lf 1466515)) (node (lf 64327672045637) (lf 1026932871938080844) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131093) (lf 1130524465500487742) (lf 8121131093) (lf 8121131093))) (node (node (lf 6241624093) (lf 113258624122958) (lf 6241624093) (lf 6241624093)) (node (lf 1126003273486450858) (lf 8043618180232095678508) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725987057741) (lf 1026943867054456916) (lf 68725987057741) (lf 68725987057741)) (node (lf 1024097) (lf 8560036924712169029644) (lf 1024097) (lf 1024097))) (node (node (lf 10773348923201055662084) (lf 819741997224149020) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 499745) (lf 9298077843139431333934) (lf 499745) (lf 499745)) (node (lf 57731139018789) (lf 1022395190134030348) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178801) (lf 6493974571253223391252) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 548875) (lf 3522871) (lf 8117288049742616723476) (lf 548875)) (node (lf 8412490009117514285188) (lf 963857187447488540) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806195463340117327904) (lf 981880382318870574) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 128108474179749) (lf 1022407284762116108) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624270987) (lf 3539303) (lf 8117450185926272122912) (lf 13624270987)) (node (lf 103915460059277) (lf 1135020364117164060) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132458639373) (lf 1035927977907241014) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 1022435873407041568) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237015) (lf 927828393717252126) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 837756400163045406) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 8043744298613848326220) (lf 1761367) (lf 1761367)) (node (lf 2072821) (lf 1022435875822960708) (lf 2072821) (lf 2072821))) (node (node (lf 85837127663781805736230924) (lf 117656804573268) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107771) (lf 9297996777246626889772) (lf 8389107771) (lf 8389107771)) (node (lf 68725718556701) (lf 125352379449428) (lf 68725718556701) (lf 68725718556701)) (node (lf 3260675) (lf 8117360102938608271372) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597603) (lf 3342661) (lf 8117450179329202356244) (lf 1597603)) (node (lf 8486322024707362447494) (lf 1144008871808172060) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 918844288368394372) (lf 8486529190285791756334) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 1044959917515800588) (lf 1908841) (lf 1908841))) (node (node (lf 43433863667727) (lf 3539315) (lf 8117423167627042734118) (lf 43433863667727)) (node (lf 1433647) (lf 1008926169741606940) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 8043708259921224646714) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718439) (lf 1022413883576811558) (lf 17114718439) (lf 17114718439))) (node (node (lf 7896026205551489900678) (lf 94566926450732) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1098981675118133396) (lf 981871586225848350) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1108004270019068054) (lf 1035940072535146572) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577781975) (lf 5534662810227242549260) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375858207) (lf 1026938371710943318) (lf 6375858207) (lf 6375858207)) (node (lf 8523341883) (lf 963864886311043116) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701911) (lf 8486529212276024311894) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 8560145011103226118156) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1237127) (lf 3490127) (lf 828744801116946454) (lf 1237127)) (node (lf 11879653541) (lf 100061195714588) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 918834385179476022) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893003) (lf 1022407285298987028) (lf 893003) (lf 893003))) (node (node (lf 2214731791) (lf 3359103) (lf 1044936275599802424) (lf 2214731791)) (node (lf 105015105904783) (lf 138546787581980) (lf 105015105904783) (lf 105015105904783)) (node (lf 15101190349) (lf 9298122885732774887482) (lf 15101190349) (lf 15101190349)) (node (lf 974931) (lf 1022435874480783408) (lf 974931) (lf 974931))) (node (node (lf 14563877015) (lf 100064484589622) (lf 14563877015) (lf 14563877015)) (node (lf 135802505339063) (lf 9371927861033094037534) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159866687640) (lf 9371909873022863589454) (lf 123159866687640) (lf 123159866687640)) (node (lf 2056379) (lf 666609716973174796) (lf 2056379) (lf 2056379))) (node (node (lf 53328528793629) (lf 123154228772960) (lf 53328528793629) (lf 53328528793629)) (node (lf 140200551866551) (lf 9371972904725949218860) (lf 140200551866551) (lf 140200551866551)) (node (lf 105785658228184424664186910) (lf 9298185953719744233562) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3522845) (lf 7010438366023221690382) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1646725) (lf 3490139) (lf 8117315077937450762272) (lf 1646725)) (node (lf 11745452171) (lf 1035930175722176540) (lf 11745452171) (lf 11745452171)) (node (lf 15638143177) (lf 8486466144289054965814) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 1022420479572934678) (lf 1859755) (lf 1859755))) (node (node (lf 1543675923) (lf 119855693643804) (lf 990896377935134782) (lf 1543675923)) (node (lf 11879702697) (lf 6863008537417445982238) (lf 11879702697) (lf 11879702697)) (node (lf 6107619411) (lf 9298194943326812946490) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 1022424880169648188) (lf 2023603) (lf 2023603))) (node (node (lf 10404369013426501156882) (lf 1035940073541779532) (lf 10404369013426501156882) (lf 10404369013426501156882)) (node (lf 12416639129) (lf 8412499018511429255212) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057755) (lf 981902372551442516) (lf 68725987057755) (lf 68725987057755)) (node (lf 140204511772862) (lf 7969714092754625363980) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 2885984291) (lf 138547391594616) (lf 2885984291) (lf 2885984291)) (node (lf 4228325425) (lf 837765193840148526) (lf 4228325425) (lf 4228325425)) (node (lf 15101272225) (lf 9372081019704308629600) (lf 15101272225) (lf 15101272225)) (node (lf 3391789) (lf 846754801579950094) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 7231916391796985692180) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 86869471903772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624713411) (lf 1144009971320127534) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 1022418279878557708) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 42334217805837) (lf 3391851) (lf 8117540257918819696672) (lf 42334217805837)) (node (lf 103915728511117) (lf 123151745450012) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124504285601153036) (lf 1144014369366933558) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906480301) (lf 137999447474208) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517546404981246148614) (lf 1008893186875850782) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685041813) (lf 7896125284738862252062) (lf 12685041813) (lf 12685041813)) (node (lf 52232641372183) (lf 9298122895628379537484) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 1022435875957178438) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128799) (lf 125353386082388) (lf 4228128799) (lf 4228128799)) (node (lf 4094009373) (lf 8412643133699505373228) (lf 4094009373) (lf 4094009373)) (node (lf 139103053766861) (lf 138546787582036) (lf 139103053766861) (lf 139103053766861)) (node (lf 3514795) (lf 7231952416195958210572) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 3293511) (lf 6493974572352735019030) (lf 172037)) (node (lf 3288670247) (lf 927837185984806940) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 1135002771931463726) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 1022407284896333838) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 87420906365067) (lf 3424633) (lf 828759094768107568) (lf 87420906365067)) (node (lf 34637770711055) (lf 1135026961187029020) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920488879339946054) (lf 9371873833230728282170) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17114718383) (lf 1022424878693253158) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214797335) (lf 918829990421299246) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930791) (lf 1144001175227105310) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 1144026463994839116) (lf 1777753) (lf 1777753)) (node (lf 8121032793) (lf 639588119208902668) (lf 8121032793) (lf 8121032793))) (node (node (lf 88521357582479) (lf 117656670634070) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228243487) (lf 8412697176895033917484) (lf 4228243487) (lf 4228243487)) (node (lf 69825498701855) (lf 9298194958719975735382) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277077) (lf 891789698342109196) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204817) (lf 3490133) (lf 846759199626461206) (lf 204817)) (node (lf 15637815465) (lf 1026920777309929500) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 9298077847537477845046) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 1022421578950361108) (lf 614443) (lf 614443))) (node (node (lf 3288604689) (lf 3506559) (lf 7969885255928744820796) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 8043555122140730982430) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695889) (lf 981886981401952314) (lf 1695889) (lf 1695889)) (node (lf 811091) (lf 1022420481854636088) (lf 811091) (lf 811091))) (node (node (lf 12416458905) (lf 1144014369970962486) (lf 12416458905) (lf 12416458905)) (node (lf 7010591510958326464662) (lf 9371954882630858309662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 9371927887421373104206) (lf 1794139) (lf 1794139)) (node (lf 139104127525053) (lf 6789077436038792790028) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6509830173) (lf 1144037459580928096) (lf 6509830173) (lf 6509830173)) (node (lf 105015642808479) (lf 1135001672419835948) (lf 105015642808479) (lf 105015642808479)) (node (lf 6510338141) (lf 9371981937213971415130) (lf 6510338141) (lf 6510338141)) (node (lf 3244321) (lf 7010483402019495477262) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384601) (lf 3342687) (lf 792721501656055840) (lf 1384601)) (node (lf 1417261) (lf 112155823800348) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 8265123229802647207990) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 1022435872735952918) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013707411) (lf 126450682527749) (lf 8560262135479863541828) (lf 12013707411)) (node (lf 797232803100295312) (lf 8412535039611866890270) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569923) (lf 9372080998813587701818) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 1130524465366270012) (lf 1859795) (lf 1859795))) (node (node (lf 4093911069) (lf 1144026464598868044) (lf 4093911069) (lf 4093911069)) (node (lf 94905178124558541550665770) (lf 8264961094718503436332) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398294557) (lf 1144031961552699476) (lf 51133398294557) (lf 51133398294557)) (node (lf 8523849825) (lf 6789140486433576091660) (lf 8523849825) (lf 8523849825))) (node (node (lf 11476983971) (lf 139646433427463) (lf 11476983971) (lf 11476983971)) (node (lf 516145) (lf 8486340039101441851438) (lf 516145) (lf 516145)) (node (lf 843875) (lf 1135032458745413732) (lf 843875) (lf 843875)) (node (lf 3522861) (lf 972855591146553358) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 8117396136133673811988) (lf 1138823)) (node (lf 100617059377319) (lf 837764092583575580) (lf 100617059377319) (lf 100617059377319)) (node (lf 8338874188302428700867) (lf 9298122879135705120814) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1022425976460066828) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552868493) (lf 3539307) (lf 8117360116132747804708) (lf 112711552868493)) (node (lf 130303739076749) (lf 138546787287068) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980237) (lf 7896125300132025040954) (lf 13758980237) (lf 13758980237)) (node (lf 7449927727) (lf 1022420480512458788) (lf 7449927727) (lf 7449927727))) (node (node (lf 118209782161559) (lf 1134993976442454046) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416491669) (lf 9298077834343338311710) (lf 12416491669) (lf 12416491669)) (node (lf 103367511432038389123694614) (lf 981896877006602316) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800663) (lf 1022438076188426328) (lf 8523800663) (lf 8523800663))) (node (node (lf 52229017165847) (lf 138547391594580) (lf 52229017165847) (lf 52229017165847)) (node (lf 12685107373) (lf 1008900880974118956) (lf 12685107373) (lf 12685107373)) (node (lf 1135030266232520908) (lf 8486484176279750525014) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3211529) (lf 8560117989505461846028) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1220741) (lf 3440973) (lf 7305631311597431685142) (lf 1220741)) (node (lf 3825541157) (lf 1008901980485435420) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 837769591886659638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257893) (lf 1022421578547707918) (lf 15638257893) (lf 15638257893))) (node (node (lf 113811198828687) (lf 3219847) (lf 990888681353740336) (lf 113811198828687)) (node (lf 97318524510375) (lf 123153356161052) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893198023) (lf 1035930175722389562) (lf 13893198023) (lf 13893198023)) (node (lf 1941737) (lf 124805710594086) (lf 1941737) (lf 1941737))) (node (node (lf 3825410069) (lf 1035923580733145134) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855654) (lf 8486466131094915432478) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769429) (lf 1135020364117213262) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643491687329514818043960) (lf 6493920523659648335884) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 855771900802154638) (lf 1008926172224684122) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 34638576148511) (lf 8412724198492798189612) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825364451407) (lf 9372081014206750490710) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 990868890144440332) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79791760605869320014184452) (lf 3178841) (lf 8117459187627968741398) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 1144014369366392860) (lf 3959791659) (lf 3959791659)) (node (lf 13490512069) (lf 9298086854736732602422) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 1130524462681915412) (lf 2056429) (lf 2056429))) (node (node (lf 1187983) (lf 95666437472284) (lf 990895278423507004) (lf 1187983)) (node (lf 8781505959233624260750) (lf 9297933719155262193694) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101173905) (lf 1008908579166224442) (lf 15101173905) (lf 15101173905)) (node (lf 2023669) (lf 972878681226281016) (lf 2023669) (lf 2023669))) (node (node (lf 6107160605) (lf 102263507845178) (lf 6107160605) (lf 6107160605)) (node (lf 9076653869361651826838) (lf 1035914783767707678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020867820241098) (lf 8486529207877977800782) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1139548160517701820) (lf 675616916227932172) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88521290481808) (lf 1035953267681312868) (lf 88521290481808) (lf 88521290481808)) (node (lf 860289795624386718) (lf 8043600166933097791534) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510338081) (lf 1026943868396666976) (lf 6510338081) (lf 6510338081)) (node (lf 3227941) (lf 8117306060842591354894) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138699) (lf 3424613) (lf 828750298675085344) (lf 1138699)) (node (lf 33538124849165) (lf 1035940071326973980) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698520779) (lf 9371927874227233570870) (lf 14698520779) (lf 14698520779)) (node (lf 8389501005) (lf 1022407286104293408) (lf 8389501005) (lf 8389501005))) (node (node (lf 945853788350218387) (lf 9060679708) (lf 990900775981645894) (lf 945853788350218387)) (node (lf 1499315) (lf 7527109338470707314718) (lf 1499315) (lf 1499315)) (node (lf 51133264076869) (lf 963882476215369804) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007157) (lf 1022435875420307518) (lf 2007157) (lf 2007157))) (node (node (lf 6241361941) (lf 1008919575154917454) (lf 6241361941) (lf 6241361941)) (node (lf 9224227824150620029098) (lf 9371765739143089799212) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555767885) (lf 119854821228628) (lf 53332555767885) (lf 53332555767885)) (node (lf 1040481) (lf 7969741114352389636108) (lf 1040481) (lf 1040481))) (node (node (lf 10773096719422698307588) (lf 1144052852273938439) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 499769) (lf 918829987132964910) (lf 499769) (lf 499769)) (node (lf 1892579) (lf 1144040757646000230) (lf 1892579) (lf 1892579)) (node (lf 3457327) (lf 8117243013746342936596) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335435) (lf 3522881) (lf 7231979442191768993812) (lf 1335435)) (node (lf 127005875364007) (lf 1008900880973791260) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 9371927869829187059758) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266394310) (lf 1022438071088152588) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918828891648401540) (lf 3391859) (lf 855774095462613028) (lf 918828891648401540)) (node (lf 8707655931444491223180) (lf 1035945568885194780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758931085) (lf 918836586618650682) (lf 13758931085) (lf 13758931085)) (node (lf 1958119) (lf 1022435873675477028) (lf 1958119) (lf 1958119))) (node (node (lf 118209782210711) (lf 963864887183458348) (lf 118209782210711) (lf 118209782210711)) (node (lf 846777896962130068) (lf 927828392710619166) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 119311441649815) (lf 1008918474770874444) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 124809334472796) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228112407) (lf 981902375437156438) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 8043744281021662281772) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 8412724221582542372950) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326217) (lf 8117414146134136815628) (lf 3326217) (lf 3326217)))) (node (node (node (lf 188423) (lf 3359055) (lf 8117360108436166410262) (lf 188423)) (node (lf 11342766245) (lf 1135002771930857500) (lf 11342766245) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 8486340043499488362550) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241449) (lf 1022438071222370318) (lf 15638241449) (lf 15638241449))) (node (node (lf 7600842271574581174406) (lf 3441021) (lf 891813887597920312) (lf 7600842271574581174406)) (node (lf 97318524477583) (lf 1144039658134208540) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813078204559) (lf 8043744288718243676218) (lf 113813078204559) (lf 113813078204559)) (node (lf 958563) (lf 1022421580829409328) (lf 958563) (lf 958563))) (node (node (lf 5973155865) (lf 837769595174993974) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730988573316399126) (lf 8265123216608507674654) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509769) (lf 8412679181188222074958) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007675) (lf 7231790286609372577804) (lf 1007675) (lf 1007675))) (node (node (lf 855771900802154638) (lf 1144034160575987717) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 69823216672799) (lf 9371954890327439704108) (lf 69823216672799) (lf 69823216672799)) (node (lf 52232641437727) (lf 9298167939321234718810) (lf 52232641437727) (lf 52232641437727)) (node (lf 3195163) (lf 5903624714399380570126) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1646727) (lf 3359067) (lf 990874387702579222) (lf 1646727)) (node (lf 12550774955) (lf 963872580610506780) (lf 12550774955) (lf 12550774955)) (node (lf 1646789) (lf 1135007169977679926) (lf 1646789) (lf 1646789)) (node (lf 2056431) (lf 1022407285433204758) (lf 2056431) (lf 2056431))) (node (node (lf 11879587985) (lf 102263641554972) (lf 882809986878046270) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 8043564129339985739806) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008919579920498832) (lf 1026922977675739194) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2007219) (lf 101161714303032) (lf 2007219) (lf 2007219))) (node (node (lf 6107389983) (lf 963882479503720524) (lf 6107389983) (lf 6107389983)) (node (lf 3825655833) (lf 9372080983420424912926) (lf 3825655833) (lf 3825655833)) (node (lf 137453652033738) (lf 9298194954321929224270) (lf 137453652033738) (lf 137453652033738)) (node (lf 115457101795695841518534718) (lf 6493974566855176880140) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1008894837821472912) (lf 1144039658134208519) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1144019320927797406) (lf 9297978763947629002798) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510288929) (lf 9298194964217533874272) (lf 6510288929) (lf 6510288929)) (node (lf 3211559) (lf 792711606051405838) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597722763) (lf 3408231) (lf 7969849211738563002400) (lf 9597722763)) (node (lf 97318390292645) (lf 113255335444508) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 8486529194683838267446) (lf 14698504387) (lf 14698504387)) (node (lf 2072813) (lf 1022420480244023328) (lf 2072813) (lf 2072813))) (node (node (lf 83418980732527781374738436) (lf 819742002525945886) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550856883) (lf 8043618172535514284062) (lf 12550856883) (lf 12550856883)) (node (lf 51132995510293) (lf 1035940071327039564) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566565) (lf 124807321206846) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888187405) (lf 113258758340686) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126004372998078634) (lf 8264979109117012951084) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555702301) (lf 1035951066443415636) (lf 53332555702301) (lf 53332555702301)) (node (lf 991329) (lf 6789194529629104635916) (lf 991329) (lf 991329))) (node (node (lf 11611185315) (lf 837756396002066460) (lf 11611185315) (lf 11611185315)) (node (lf 3825606689) (lf 8043708253324154880046) (lf 3825606689) (lf 3825606689)) (node (lf 59930162274341) (lf 1022398488668962828) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244337) (lf 6789122476433113088020) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p27649 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ba90dc4430bf2105437a52198dea03dc83851098cce09ac13486f5215713ac2768028a0e3199c8384859827200cc42c50718cca02248af506ba15641c4200906aa157100c20290aa908f1cec34c84b30ebe4424423521781ae12e490a44b7896e104e2098440a42b021c05d521384ca0f0c16952118e7a1cfc668520f8b823512906c2ff078a14aa6f5c5ed0bde37aa905c40320d94826200840520ed481e90385ab0b4e3512903cd530b7a368a8dfc02108fa46fa8ffc15103c134668ff8a7b1a0615bc68c5205808e01241ac52038b0a10848fe5201a07606747e951ffa3fe16142b98d78a3ff2a5c2b58aaea3fb409c0b98faaa3f747ec0e281cb157147ee5a681cf142147de2f786970e3a47da8fcc6270d7947de1068616a3eb189c16c86bc8fd7226c3f551f39c8a05cc7014ffd9ffa05cc7af4ffb84b246327aecf5d02e63fea8f8c2810cdd211644d8844a3df05ac0b98f629f7f3efc0d2900890b313ec42c45198a321bd28f6c5e503c147ae12b8383231947a601a803905ca096c14f51db85b6476a8f3c7f71029449689286d48fe323243f851e5845a3ae28f1c2bb05820dfa8f0c06100ca0bba8efc03500721af4331829ea3bb1a7c31051db84aa0ac243cc89b10f147663a1874705820f7230ac6930c291e66454879900ad46ae02b91ab03ed475e43b88b1117d47560a28074a3a70af411151d190ae1ec645a87b0a39f220c432489f917a227c36a47cf83a21f3c3da48598a7a03fc42c87ad916e1eb28e6c7710efa274a29ec4510a79472e2b391ca9a2735c42c18d12a39715c42b68cfaa393039c08651c7886237828e2d1c50b3a167c2d08d46a38b47146aa85b11b4947162d985b71a7935266a485bd1b29470e6ce85a51a9d47062d385ab1a7515968e085651a4215ac6c145658ac6159468151c19b7e34642bb8d788f43051c090416782ce1e828dfc443098546f626e8074900722c440148a19162228436a47a3916a1e8a3e7c8a90f9d46968de91a51b3546f62d985bd1a9946ee1d383ad188546e645b87a0a36f047c1aa51b582a2037c03a51b381c201d28d8c4190a0146be2d985b71a7d46b64248502a3571f543cb479b80ae1e6c42d47d791521f5a4f0c9dd13c201d28d4c0d700e9469e0a98074a34b16dc6a251a385ca468635282d2a33f08d40fb519d860e0c148b048199032208443447658e861c843538764867f1c7c19f519b81be077a428c8b110a146664388846a32f038c03a5195904220628c9c8051107226c441514f8ca2453c40a514b8e7e0ee48a5519185b60aca8c7d11f1171463639f83a1229520fe464883ea2a717bc8a9518b81aa02ea8c4c6650dde157219fc109067d461e2188614a30b19fc3a951838afe19ec8ad5107811e108424851058e8e44141be910723030c1418391628f7b22d43de517f8f36015a882c7470cda09a41359104901b21b4406517d89ce144a8bdc74707961da2449c8930ca122ee3508762835b071408480a703591e363c688baa2f30bfc3fd517784ca19ba8bac74704ca0f2c35783770dce1daa42fc8c910bd45ce036807103b145c60538fd4a2df1a843b4514d8e8e0bfc8a6516d8e8e0bfc1e283788a8f1d1c8b645438a8601c42a3516d879a1da28b5c747221914ae395811f06b1149629586e50a4918662f78618a27f11cc89f51698e461d8a8b3c3d10ec922362fb85fb04451e4e3c9888d0ca1223e32882b1111e22f43f951658e9a194445c88c91119219e12082bd05dd1e3e3c7886690c322f44305163890211fc014516188f211d4014511da23a21828afc5f90bf600a28aec8c11073226c41c515b88d6023c247513f8d1e44fa8acc4e50ad615523fdc72b023e0d4a3c8c7910ff5455e1f98336910322c4440515584b20ac2885d10b0ca1454e2188618a2a31944432914f9136224a8a6c3c506ed452e178836ea29313a4395811f0a59451e2aa848f10be2324419514589d214b28a1c85f119222e23fbc89b0fed45063fb889b11991e6e44c879a86531034220431f863e1b7c19447cd81be078204cc035051e02620b4c7ad02cf22dc3e640f189d21562001c1690006059a077c0f101de1bd2846c2f706a5077639481dca11300dc0a580748c3b17dc30e866ea10b4214846844b211142162278453210944fe3a3825f0cdd44f6024824300e944ee12d868f227311dc3375137829e075a89ac5f70e861c8437a5133806a0262366c6d10d9a1b243288617111e22f443f47d5916e1f52897c23f225d44c60a781dea25f01240f58224a25b0af4895c0490482089a414c8b5105113462688074a2531d0434287050ea50efe39d8719077e1d7a893c46500e9203e321874d11721e4c407889d06de193436a46438c86192436a836f224b228445888128aaf1d142ab5123907619443c78894a2431ac4261510f89d21d14887855f08fe110288fc8c9101d44763c688caa237047c0e0511988d6123a881d1030abd09f633d827ca22f047c293511583760b040dc46098bea182240fc791103d444e3a284e90aaf11ec2ab51118e8a443a408c8bd102109f6047827ca21f11ec886c4e90abd442e45e888e918f232446351098f1e233a883c55d0de60df2882c55d220713bc278802883bb17dc355821f0c49076e0ed806903b94406392876aa1ff16942358431095d43f612c825716d1) (q (ReplayFast.packedGroup 6 0x33aa969c81b0f754b468558526a59f1b9c966c6f30a4d0ace12c82b2a59707940fb52c98516081a963c2c101aa0bba962c08f030d4b0e0538f28a54f0bfc95352c181b2027a95fc143024d4af606980bea57703f495cc7ad0f654ade068809ea56b0f04959c69b0ebd4ac6383839905f21d4c32d837ca55f08e48bf52ad8e0249f2917c3950e0248ba955c2ff078e4a6c94e52a98ce61812953c3c3254b09941bf52a388de1242950c21f06b14a7e1d7825524c94a7639283c70ed54a6e331837ea5331aa4393843d0c3d1b26364875ea52f1c1c3a9489b8e4a1abc44d52958e1e2282949c6490e994a4612d82a0a51f096c169528d8e121bd2945c25b0cdd18162108604a513201c36a52878f221942918c70924614a1639386f4a507189c8fb5281873e1d9a93fc07f00510efe34c83bea4fb19dc3a6527b8a66144a93cc5330a01450e33b9142a4ef04242188516a4eb0504090527385f20df2938c2050c1549be10682b0a4db1c9c310526b8e3a49a610691f72327464c19b526785f20de245ec69d11794996053869d05651e663cc87a4a4c701cc037854ca2fb04248be5261828e049a92fc687040d49761218226a4b7053c1b450f78a1a43da82ec2f906453fbe82e81931fdd0a5614a866ea47f138c91f5259840a1a24308525789c6140292ac2f90de9494e1be826507bd494604280c0a49f097c1bd524d810244ca925c1ff0539464623b9190a493104421352478e421a9c3b1524590f2108a921c40d087d490633985310e06138c2bb84210a02122441c884ca44f1bec2738533247121862c89226904f21842aa40578122209c02b523f8a66144291ec6850e0a1d4291dc82d115548a63429228a47310848a3516588d6459291bc145024148d616982d504c60892919c51110a2218a1bbc26506ed440e31490fb8ce6440a863c7330e5e431a861d0fb2185451e2b591470c0548c61028320a287450c3a6522f8cf21d32916c6850c1148ae08787b10f1548a63828608a44f1a2c3a852258d5e45a2911c6af0ed148862118501109e21ea90fc68b0b1e1d428f1c47b0b1a15728e9c0d7017d47264228864a37f1ab48b450fb8e6243ea8cfc4e70ae211bc2aa51918b1615728c3c6610ec5459639c8259071a45928b3c4e522b311c42aa51478a02212c43151178a4a148c2768120a21f13a42ae51038842108a87fc6710e99210e42188510a21232606a80be917b095444548b78d5a1d8a45ac0a12321180e2378602835b0eac0d648b18e7a451a407c739101d22be022921e9153005c8df46458e8a440a321c6450c85229e38d9186914b012c88748a38d2a43fa44ec72b222d226e3a1916691331d1c8f14893807e472230ac5ef0c29224602491d290fb00c48cf46038e7a4562211c5ed0c0503f601780fc83f300c40fc41fb806207ea0fbc03103ed02460198422805b00b40484093805a024a087c03f021d043601f810c821700fc0854101805e0402054c03d015102ae01e80aa815b00f4056421180820842109c0410425083e020820e83fb00c40fe42158082085207fc02f01fd10d60218434886f010c21b4433808610ca21cc0430871185e2f786168fcf22f43f34835917a20d243ac8bd10e921c64648890905b232443e478791321e1a412c89910491f8644c87e08fb322643ec47a791321e9a410c89910591e1645487848f6b22a43da48079042201a3f7c8210fdd1f1e41087c6909f21c4427483b90e220ea3e4c8710f91222e44d889290ef22c4457484b9162212a437c8b110ed206e40d886e904f206c413485d90362172418c81b106121b6436888a8fc721b43f147db90da1f6a3c1c8b70f05208e45b88228f7f22dc3df4781916a1e023eec8b50fb91b5645386d4912f229436a489591461b52448c89d0da9194644b86508f3f2254328479d9122194202bc79f00ad1e5e3ce80568f2b1e5c02b478b8f2a015a006c78b00191e1e3c3800c8f131e2400647858f0a00323c1c78300190dbe39f836e8e9b1ce43a6475f8e761d7a2aac73d0aa918162f686048827012c20944b7809612da90ac04524291e8602387a0a31701148c551dd8bee47728d1c25b234545be3a1916ea30b1d048c248bb8e8622ea8bdc6af22f545a63a191688133036c04c432980960ca2886c745221903c63a280f08443012411042238092088a112c049044908a602482288887012c22144478096111a220c04b088110fe025843e888b012c22247678e861d9a3b4c7430ed11dae3a1876aa2031d0c88042278092089a103c039040d156e3a2855a8ab31d142ac437f8e8e0dfa2afc7450abd15763a2855c8eab1d043aa409d806a027204dc035013507c62fd81f0882f17e420b4105806e041205ec0450179030602280c08c4b17dc3124123808e048a092c047024904a60238128824f011c09340bf808a02fa05cc045017102ee02280ba813f00d404f4121808e0482305c5f50c15183e2fa860e8c4717dc31146218bee188230fc5f70c3d10a601d8428884f00ec213442d807610b2215c03b08550dde3a3837686f31d1c1bc437b8e8e0dea1bec74706f918362fa860c8c2317d430847598e821d623abc7410ead1d4e3a087528ea31d043a85217808a485a908c739242147a634191e8a3131d148c4488d809222323b1c7430ec51e063c0800ca43f02e4042921d810e) (ReplayFast.packedGroup 6 0xbdc94653f3881a115c213409380f2024a3e7c12f03161f3c08653f184a201d29f7c80d0f714fb633e86bca7d74cc409153e980fe034404d53e781da06d40914341868e0d0437a491d923a246c03a53e58d5a1da29f1c011003201d29f0c00f002e01d29efc0ef02094f76034806d0a994f6e23180e109bd015e021840b00ad4c9e1288640810704d499340818102020c33753d9833a4b8a21ac40b0c2610d29ebca03141216dc50953d581a244ca9e9c03501b201d225cc4b9260f12f433748238896102c2198091104620aa8e5c6ad0ed534661cd93069a27104421645659a32159468985790afa33e268cd1cb0ac9130668c84c127a6161c2c18a72a7a71304546858919f113062ba856d0ae229ba25fc4bf098219ba162c2bb058a19ba9e8c50d02194f3e0f287e30fb607dc16d820e84271f8c10952af806204cc01f8455255d4f3611681e503f54f2e12882490c154bf609680e7034205dc97e40ffa57203fa9e4c085057602f20b4c1d102d203fa893c0e3224d4f1e019845122fd4bee22f92faa78b01ec05453c382d605bc79d53c18d1a1b6c9dfc39b0ea54ef614e82a301b6026a75ec50d1ce921d643a887e87f30fe475e83ff1d9d0fe61fa83f91d754eee78e85d51e491e9606387a4a773011c02492f2a76f04b4073810aa75f1b8c37881b3035e0d628f2d3af23ca3a929dac0d100fe02e2016c07900594ece0a6854ca76305040768104a5c34b841b453af847208cc74953ad806600c474d51ab83ca46aa9d5c16f02d639329d2c02f006639420c0c1811c2205fc726418183024e929d4c343251d4e9e03f80bca74b060c6ff53a38f6e04329d0c16b1d051e6e0b580e910b114f63cd853ca73f05c478f539d89f639629cdc5e50ea14e660a193978362075a727ce4f09f63bca9cac5511ce133f66808cff0c5233f29c9c10d23a214e20b3c16d019601e40c5802d02ce07429c8c45f11b14e3e00e809aa71b12ec220538b8bfa3a0a9c4c12f02194e1e021803f1cd94e1637186ef0a4d4e0e9c1872f0e623b629c1cee30e663c72910c6730842488246cc5f50bf210aa436c86d0f2d235e46b88d900e94e0617582510d794dfe1998e5ca6fb1b8c37885f70bf60d4c1aa83cf04453a5674a85fd1da54dee0b88f22a6f305fc72d4b1d8b7a2c7269ec5c31a7935263ad91c51a914dde9bb8e7d080239ea9bbc403080a3aea9bacf131e361434739446d85ca1af220ec673083a11b42485373884210c478253718db61d429b7c467028e15329b6c6ad220149c63849270a6d716cc2d08cc0a6d332fc2d38cca85a7194c32d82d2a6cf051c28f8124904b209442d5365848608929b1c0db22654d86308824b0c114d7e35c86b50cdd4d76023804503814d3651c934ca6a74d0c1be535188ee162c2ad534da6860dfa51cc6f314714d0e336826904d61912515ca3d0ef61dfc515519f87324a5a8a1d19f0ae2450a453c5ef114d46060a1812294831c8c3b34a3b828a049a416c82d117128e68c0855e946713a42914a31887a1c9c2914a2f848e0bba515ca37115628fa4fdc2f70e560d4a455c8ab147a1b5c4fd4a1581c60bba4fdc77511762902455c67f1156189c2668a2f10c228b43a8858d146a28c43a98561147a0e6c50a8a2b147218a44fd4a2b88de13949a18609083228ac42688650a02155429985b714664d645204a2b8cf628a641c848893f728ec3ba9350915728f44558a3326b21dd452048ab90c228b433f87510b1a28d423785611462139451e935d147222ac2aa886310a24d4c9a18533228e144420c86090c6e28ec218934c9157139439e935326861dd4520916f1176491c9ac8725147628cc51485ef0b6a14cc4fd83cd14560d8417888ab0e6d4d76237934326b719cc9a5c42126954d663509168a6a71c3c9a98a3aa6af1cbc28053558f261f929a9c70d26a3491c520534f911622529a6c4cd145d4d2e211934989124d1e41d887aa68b19fc3a8534394621bf451e53418e861c9499fc2f70de94cf60f58220a6771b9c19052718d1249c299cc0e1266f179c0ec533581de4caa999c125266303d407986f4a65f01fc068913301364bd405c84730d624c42355c6ab059d04060738100a65b0c14134837ca657052408253298c26084235bc7b10fba042c1078189054e02e2359c6b70d6619ba993c0e902d603fa992c4670c82184433e8640a6471c24308532190621eea98fc3b107460ea4622531d80de152a98dc073263301c41b45317829e078298ac45d08894c4e35783d50ed12e4e98985370a6a2e4a989cb9b0a622e9a988c68f25154c3e0a8854aa61b03648ff530b8e4a1d9a310c7290d56087c31053098cb219b414e53078d1a1d5a1abc497094a19ba1a7c3570dce0d3a982c9710b6e2622981c4bb01794c0624f80dd0042026a97fc88311294bf607f92b911254bee24e8426a5f31f6c3dc47c18946026a3dac0eb02ca04343da87c0a5ef0bec01452f580fe034405d52f38de21b8c1aa52f181024bbe06e809aa5db11ec2af52eb8492081a3d2c193025e4b8c07587a50f6a0432974c3d9016e0f6a973cb7f07223362455c87111554b96178880ea5c701ec05552e182960c9a96fcf0f1d66184c78e52dd89f203fa96dc345024d18d63cb886d0c694b666f286291bb54b5e1a2814506d14b5696a8bcf070e2e1296ac3910706))) (q (q (ReplayFast.packedGroup 6 0xb6ca5454f781020272a7ad3f30c1153ce33286f4a9b70bc438094daa9e30f149a6516385f6458a326c64d0da20dbaa6dc4e329b553be0af8155156153b617c837ea9d70fa485654e98dba1572a73c1731ed1539621094229c9f393c77b54e388a25052a70c5b122cd537e235888aa9bb06747f851658cee1a748b254db8e3e203aa6cc16b0a05535e024804b0c491f8610787e10f6d4b9638992e4a9ab01cc11143e987d242ca0f5c1eb0445534e1f383ff210153460ae93511ba5533e034938e8f131f8c3c454538602514aa66c47b0ab5532e13382630051532639f82f123d61c7c89252a1879e4a82a63c3cf0ff50fa61f4906ca977229c6fc5347a68e52eaa62c501109e225aa61c4830cdd53062f78695111552fe27486f4a97b1a543c954bb8ad64a8aa5cc11f03750c0e1818028a95f023ca57527989c649e2a5bc6b108f619ba1a3c347063152be85894831f3d4ef610294af00424ef2a5ac15d168d52ce0b985048f3b21bc3ce49918fb61e2224cc2fb09311a262998502893309744c8440f84b6103c347825b0bea490c1028498881f17d43449243081e52ba230d32308c2182aa58c38507062892208d24324e24a342088460a4f71c4493d54afa48649c4230c461084d52b6a568b0907462b8aa56c3a5075e2fcaa55c7130e1e32443108df8a2731a0489c54898bde5222a54c08f0cf609eaa53c06f00d20bbaa52c4cd1ac9528e2998db6a94341bc0d0902ea93f19ec445549d849a0bbaa4dd03903523f4283bd077034240c2794cf6b1e5206a47a5549984be0be41cb837ca92f0e5c927549580d601a41b45493a26e01ac92d5491a68628e41be502189fe4082a47c37f0cc619b43b5948d8dca157a808d01102e63e1a952c3cb2549522e4008338a9130834a1d5487a0ea05b47c954858102026a207c40f0cdd520e06d809ea903103c216547f849a0da2a0ed41d06f9506e1008028a4a70f0ca0d4379a4a60de2a2cc3c928b151f6036807103ad51ee80b81731f2551e6330855ea8ef051c091547581be075a355c21f0d554a8639492a0a8e716142b78d1aa51f0a849f4928e837f011c02281bea8e3374c6b185b11b6951be167918b05ad51b61b48324a8d701bc1218105064951a64418618a8cf0bfc1e2837ea8cb0be4a31c26507920dfa413c8271195518612c82f1041a0cdc158945f8fee201299dc6d72675492e12e924aa8bb1dec3b88d90a8b70514091545984ca0deaa2bc0ed0245515696d812702820c8aa29c263043a07c25cdca951a02023c5cd545188ee156a8b1c6f305fa458c2af544fa5c20c824c8c1ff03e1135e2fb899122bd134626b84d0a50f4a1c932544d8df61bfc6c7544b841a464ca20c62923ed4fbe274889c88bb096c341866e887f0774310845d087d4f3e3f788c4a37b136c8de409188a202429b5c237279d05a609a816880af112c02b536982624fba884c7472211486e025921a835b16fc0d648b188de22c2343c6872881495e38092568f9f03ac3e75325a6d64da291cc2512649451e2729146a18f1c0c91c50c3a18e430aa1ec2f1289550de0999436904b011c41247598b1e1d62252c4a3094910d62298434a51b17d494653d182664f42a0cc47f2831059e0978166a7031a0c9c0533982924ce2994c233265150d60a3943c8c0f092c30353e788ba50d29edc14127cd4f562f393daa59708b496548a78d2a229a917c587245d4b2612392c8a5b7051496d43bf8b860efa449c12d1125185638a86149123090444853c981a24f229d3c07f27a94cf611f933ca6db03449d3525987a64db2921c70924b1115e22b9242896f116425b432988ae0ca2a25c25707720dba97bc2fd25ed12669888499053d4a461729290a89350fc6c154478dae22eaa22c7251175510e9f9861ea88318dc24e8608a87f1dec6c051a7849a469aa1ec521024950ee44f8801066d0c660a5831927bd503e213940f085550e606e809e8c0f118430354378a1a03ac08753c980fe4bd435880b883f308cc2fe81e503f1487606a80bd27924872a1ac61b08814b76074813902ee4b72a19c6630cda130aa18c0e103c150b62f3942ca85f158c5538a8d0af22abaa16c0e123fd50ae06b80bca24f093c89354298d4611cc340866ea36719dc2378571091120960a191b28123209404852558e8e4952a13c6af07aa1daaa12c0d5115d495e2c19256a84711ac24454218bf217dc37786e30a46507e22c84409647507c59e8b230b622d1aa0fd41f1a8e16e46ce541f8b7e16d46a742d58292075a166c2d50cc60b323acc4770d16157436e8758a83b196c3ac44a58e8a12948c48080a8370bfc1bb541989de15722b1d4190ac615a42b38a969ae32a9c6b885871b7d33ee67d8a8f0b0629d267dc5890b0e33eaa0cd419157215b454754198aea15bc6c15417828a0d140905415a2fe216c29d54138aa22a6a9f7c36327de042a7c0c0c51f015046037806b03c1503e343860aa81b0a14337540b80de01ac0eb540983ca083aa03c3570135501600c8011029a118c03a540388b601d2983c459097610fa3e8d17f0fa2074295dd2bb02151f0697a9217260d0a9606e87c085370a6c32d82a4a803043c99084368c0f181c32053ff8cfa1822412c8250a714ff60a98368812705cc04953fb82a6119c2a453f981b2026a9fbc0d922654fd62328640a51b) (ReplayFast.packedGroup 6 0x2e84389836107420bc42718533146e227c5688801066e4c4c9238b65041a2ee2281c0fb12423bac1cc8d550a861dd428886fd0a06336c6918abb18fa36942718533011e0d84a648e192a463b5a281c6fd0a223554775870712420e6407d93450e9e140c2a194390b924c4c923886b193630f46608bed19aa023c1b08533041a3e4492e8f7690d71bf46aa892101f6150c1c0851110d6138c29989cd011e3864a648bd905b653e47c287e9294e1f3442594d91ecd2736a8d85ef1a3921ae6848c65182620543c2c7eb29f1172607d89211dd60e646aa85430b9230f466094af1601172607d8d5514ea023c0ed85430dfa410c27185331c323d9ca6481c515d9140e5318a4d0bda17bc5598ab50e42510a07dc77501f651145df40fb92423bac2888ec50eea1c1c1cc93450e9e15841958d550a860e042a786fd2232511466d89d11a4627346d28257011e138c2998711251a06249698c2518de53e43f487e51096214488f85010a060dbc20c8421083603ec0ad82f31bb61e143c3860910d61edc9db85150a26172431b91c6a5a70f3ca1c8fa107d60fbc1f88f911f0a3d9c1b387cca51b336c0aa8b4ea233511455d4eeb9aaa150c3bd89210a220e746dc859b1a422ef455c8da32556023c2c2853318f63ec41b092d29aab1dd44908ec50a22506c38383990cfe1d442b08eeb251a52b46aa9359177d35569ac8cdb1a4647ac33d808f102a20e488891191aa952b69ac8c7ca51b4d6455d4eeb89d21d143958eeb251a17e432e842d22d22efc6918abb1bb6023c21094391c29506e9ac8db8a5a7548c860526fa5a61712526ca4d295a2a72821ca9d02aa2cca625c5332085215640388549627541ca0d4a0b84aa0b6c937492192424ac45054a758a8614446258d0914ea2c4ca57c3610a6628da490d519124236e2882ccfb1a42248e2c28ab8924314447628a0b1242166c17c83770ef634846118ab905b61614a5749218b3624844919104aa47525404f551b98963424a56c4e329913bae3a284e90e563baa943c039006e0c9a775c707267d282e505872d1b71282e396877b0a221bf45058d2119b22ef4350873f0cf6095c8b485431b46138c2998eeb299231eca8e889b0e4a52b45a68c23116e0b6c6a9846b0d3a4a1aa2bc14128ad3b163ba8ec4aa33546c1c8838f15713b167629519256236e2a8ccec525621deca8c8ec51b7e52643bd92ab18f62ef4a91917b1845548e33d846f0e7a0ea416d8255111e491c6ef55218dce1daa94fc2db253d547e4198490a8871a7ca21488f8bde1a5c106888eaa372ef41c98a1eaa333b1428895190ef60e6469055198a22348c3bd8d212a2f1a8433f87532a2b1b5c3b14ec58eea3b1288dc3cf2235532e2d99226a88718dca2186088f030bd417987810fa607da839c5c11b293b1676290728e5b19fc94b44238bda2054409887911421cb42114ec59d8a19fca6594470ea1532e28885929d8b36e4a65877b1b7e33640ae8ec4a9971deca8e94caa5cf0e4c1c28cd89417282c9734ec5949a2ae45318ec5154d4a3e12d868305ca4a3aa65cdbf19b2057c5a652e58b6e459a762c6fd25c9227e39f8811113d14463ba851090ef4624a65855c8a23144476288771b713b162888abb19b63b14343815d1b814b6696c8de0a9b305c4a6c4d3d8e52477258ecd3d0b822c7269ecd3d1665443e2c7910ea2ef0f3c846513b8e8a1a9489d511da23a4562839ccdb1b82057455d4ec58a2236e26ddc6a522ed36e63ba877b1bcd1176352845c9997149c29284eb088132a69b681b898df0e9c1d18c24975b09041774a0b870e0e0c5de48778d16467a288c8770d4214448b485430ef61a1c66c8da3255614cc63d83611572282c51bc189021207140ed9039147641ca43bc51110ee511c90f48778e7e1a848b4877b0dfa2ae46d184e30e2205545a6951d0ed2491c9898c7b073e377c611836105e25222343c707243d1446a8b877b0d021a8437e86872a3628dc383919f0ea61d446658b01187a0e6c2b084e526b21c4c1b08b7f198214cc9898bed0752095416d8bad0b621a74a70886510c61fdc42888770562144439b8209041a10bc313862319a92eb62648ca8946f3364505c54716991a1ea8b877b0d021bf4a8c87070ea61d441cd93590a861a1c2728a0b2a3a2eb4299931318de0d840ae8a1f1d8a28da637c15d14992eb60ae8a9c9417057450546879b2a2cfc5d684e32a3a31bca6485ed0bde36e43438dba9d8b0b6ca648ec52a2a3b5aa8bc77b0d0206249ac951f2a42545c8cf815714c5545e0ed854323f6368c2999516aa4336fc8cf8ccaaa3f057c0aa8aa6aa371a8494e87252a362c02a8ec7252a370f4c3b35519957205746df55178b2a36fc2b1908ea91f0f34a474c6598ca3fec609489f8c9a227a972c4e50ada4b92a65c4ef09e2532c3375515a92a5272a89c3d322014aee073812d257554461cc9174aa1f1064921550da92a4c5a434c7ef10d1542e0a881de86ef0f2c1bb528b8d1a4f049455123a246508aa84c723284d184638286850c21541e01d80390c21506ea0d8460a18f13948635505a7863d8aa81c48101391a262718688a4f7138c93d4ae587462b92a80c5830b0e29f2a7fc20923b953f631b8620a52b17bc94a51b78e5646da695c6291a554b961c383a125c953ee35283dea2131cac88454f984aa)) (q (ReplayFast.packedGroup 6 0x18e436a867f28de1a34a1c85330dfa0cac20f8b4106c2023ca648e0d1c324f2c9fe4639a8de1bf438982f1162218c61b083a1021222522f9c155166117c6204935902c2082c1c286fd0e260bc492393130742227c400887f0be21a34178946f02c20e8410583850dfa1c4c44f880110fe17cc3188ffb187a20543c28bb08c6330645b185ef299117ce5fc8c3d1a2917c66cb8c3d1821107e3468ace84170584204820b0e7e0bc4389946f08120584557841f07021bf41b083a1113e200443f935906722a6c0848a09248e4c4c51a8aaa883f19fc53991290eae2aa42b086d504174d642718a9a82c3057431c84e5081226440af816114221bf438982f10742227c400887f248e4c4c5618c3d147d058638986fd09ca15ac0af873f05e21b54601935902c2281c506853306c20e84382889f115a1cdc31384cd245a280c20c85b1228d05869ac867f0d421cfc178871309ca15ac36a846f0dfa491c989916f11560e7c12c8ffb0c86227c409816302c21b3440088ad1096228447788f1153e17c42f983610a661e0c19b87370a022224105841f0c61264631c84e5081251bc37e871305e20d841d0889f100221fc9ac833914e204245009247262629dc61e8a2c8c730574204838109ca51bc38982f10e7e26442b586d52a2e2af433e9359070251bc1b083a10efe52c407d8709277a49c412d8637099a18e24c8d51714f510263ba91f51baa1dd4a378d1b15624a245da825724d219fc2c289c30e260bc41b083a123d6205440987eb15da200c0ac815b04fa372419b81f303ca2644382840908c14a263ba826f251949a61c4928ca3eb1dd438982f10e7e13948fa926927f615ac0ae86d515962afc513870528de1bf43ba871305e21cfc1b083a123d6227c4098801252a0cdc56282090c4549a63ba826f02ba4a4c56551f589ca51bc3ba871305e21cfc1c091f5251215ac36a926907121cb45e951f587021394a3787750e260bc439f91f50ad61b540ae9268a7f751bc3ba815d14f94a265c6838914f949a65659129157d47d63468d30a33f160ca6d4f198dfa1c4c6cd84e306c20e848cf8f191689467e178873f2626491c60e94891b993c661db86fd0e263b7c2f792471b99376617891f528c1108e3ba946f1a6219cc21083a106c21bf438982f10e7e2054409842310f2200c27190fb16ca0cdc6db86271bb237e276fc2f10e7e138c08492889abf511c9a246d58dfa467a31cc4e50c7215ac37e92691b5e357c36a91471dbe3c6420c93fb0c1149a627286fd0e260bc439f85ef28761b549344d5f9b5e16c46af46398dfa1c4c178873f0e5e14cc60b86391b5d520623184dea33f17b488784210ce6467a51acc3d146951be26a8c038efe03ea44ac89f29151b5627186fd0e260bc439f86d5114222544038863110653846af8c03076a30f2944d289067151a66cd856f154551060f78228a8371c1c430541989ca138c6ce46858d0a541a9dfc065007200dc0318369063d4e4e03484dea22713a488985e114614d5e05b9120a24711ac89152ff8aee34c2934c20d182d47d68fa9268a5a709641b752b5870a0e1c56552938d1a289a946c68d176910f6393843ca50b0b9451b525d8a6a35b2236c6830d4a11b2922c6a50d7948d60999392932300c44c893cca3f319dca6f518f8bda19cc39f869b04b2222a869c74121a544768c785b72239471e02381152379188e34f8622a36317046cd51ad84b61a9417282cea33f22543979244887b10f4296518f8d3216dc3af517d8d3216f43af51198d3644628a0c25b05a10a3632c86610d7909fe13f828d0cdd446634c8c028c7317bc97f91f6887718e4393869f0876187a887c5ed08425312882c1410249140e281916884bf097c1774b138cfa1c2458951038dca1d8a869c6b1251535562fb8d54a18353a43a8487184b20bc438986fd09c62284409836f02fa05d443846cd8d2e08342f7888f269e0b648fc86cc90eb510443a8b6495a31bf456850878e2614cc2da917ca08711eca4688b69dd71a0c35e4ed786de463c3a64a378d3e28da762c9d30eda272a344c6fd0d11376e23293268c4719f431b86229bb31c9ca7f4d5589d24a1268ec6d70ecd344e106881310060cda311d4f50c45326e33f8705288531be998812898cb51a44294c1389d2157c60980f0987b1c4c10691f70e620cda612c8110f1a4a4c1b74c1388ee166a5f6c587071a536a5ecc2cd048a48d251bc67d146d2efe23284de9773096450f4b6f8e7e095c5b74b7f88ee443a5b7c46b293d2d9637e910296030e641bd865b233d2bb604784210cea20e424948718dfa138c299887123592b46210935721f52ad633f875694eb028416b4a4da4ca450495a4a378c6e1af250fc69d08d61e4a4e8d1b124852736264859a92431a0c14f4425884a105a2e4c21d28dd14462f794bc882316cc5994303aa0e01d2180c301060503ee07d868d01f6526428891050b92166c208941b0a861dec55c8c7b1b460d8429990c121a60c4ca4a9317205605ac847486ba902344c2af441181f61a342088db88b934b9c2e48a62882303ec208868d8e0e1a349df441181f63b143a285110e4a10442cd951d283210b43bd81db0b362ae46908dd923f6161421090868b930e1c55c45038cc2443207dc92107021bf43ba8d550a863bac1cc80fb0a062dfc5b78a1f177e) (ReplayFast.packedGroup 6 0x3744324825310020a7415081f30116181424b8d2c8c0b10849a386cc891b1c1c12c949919d50c76383831d19d6123430288c7a9322f3a302c255254e30ba246c707063a33ac327864904a6363c40086df0dba1b6c646848d072e2b1c5e78255185e1a94a31878516b634b42108585011e124441988c7077e4bb46b0448d8e0e0c7467582530dbe0df218ec64f0c92094c3838d8f10021b6c36c825904ae30bc5e78683227611741728d2d0902108418e9309054207cc045860510f620ec246431d8e0e09646178257179e0b943418253063a4bbc14f4b0598ca145a559c73b05e244948a54a7b8a6236ca53bc56f158d29ce2c4916494cf160c31891d70e9922c63b888bb1be1200638488b11002511c468c7711be122c63bd880090db11dc2af4217a35a1a0c172821727ea1af242cc56d15512076a53919a90031c243838def288e1dd46f942c5990a140467142b7858a0adc3e8c707268918362359240856f0adc3068cd4856f163453382b7199918ce4368632856f0adc0ab8b048f97116c22147c188ca4fc23cdc5730f350aee23d9356856f183466a82c50576330c3e08ccd09ce1f2c65b82b719d25474989916f117630fc5f7839f19ca1b5c29986fd06c221843a98c9d0702299c3e8868d17051f4644482db0fd21fac425881d29b2101a3e5c67f05891f063068cd504160b123cdc67b011e22c2306c77f19c90b161628ce68a7b15d450442c58ef6339215dd35919d20ade3ba8ce484c7098c40041d1848207bc15b8220837f23340b4c8450969059e11691aa805710141f883fd080642d485e90cb02ce05a407181c3037e062453d824d0d721aec87581d121ca1cbc015814514e500ae0e181bf0056117c86f879b14ed00ae8758455027a01d4844803b007200ac01a902521be183484f8fa509f617f44688239019614f20e8c6bb21d61ae41268463234e422401d8039005600d481290df0c1a427c7d281350bfa114c468823901961f420b4c1c302ce06fc1f88405216a100c85e83fd219629ec12687770bbe43940a9846301c601d48b788fa82cf0fc420290b5080642f412681690eee072c2ef816721ca118c071916f123905a61f88405216a0ff48658403217a093415d8a7b06264094162814502a6059c82990e50eea039c42c90df01ce04d40c581d102d21f2c26487b127e64f4487042bb81960aec1478fa48c170354a1286a3017d0b161f88403217a0ff48658405216a093453d8f011dfe0c4418a82c50522038c17286bb0d6a43aca12860b15663faa162c3f107fa432c20190bd080a42d40718311062a093453d82ef058a3fac55986bb21d61ae4305d09f0c4e182c3e04ab3808e234c0c990528f832ff48de80751566117c3e04bfd807623ac3e0c5fd21bd0b167808eff0d72485c16242bb9e023bfc06180cb018e0bbc7d28feb05761ae43e04bb5912e378c3b88de494f705ac53bc313204905a607381d102d21f2c27d87b121be04349e8850708ae4382539c1c30375059e1f88403217a054c87285df028a414c0348405216a09341fe90cb14e60bbc137828f02ce3e92539c3f1080642f40a290532446062c1f8814b204a05ac5094a3596be1dec5ae4a2d8c6210849a348958d02518c378919d1129282627385b122b1281e03881e0940715cc95149d18efe2aea4e1c3850706289a4c8c7750a0226443bf8d8493231dd428089c31322364a4e1c50128b926463ba850115321c1c33f87510b1a23c60ae8d7a91df16c48a148ad907246ca44bc77f1b7122563a38dba8c0b1c0c3024889871e53e2438c387296120063a294b68f0b1d1489c47578e2e45f236ac7451aa91b3638192a88c871d0494546398cce519a318c70321f5187e381944c8be7189c314861f1bf117c634086bc8a031dec0b043378ce653920b0cc03066e05848b7839f26b2107c923946f0dfa1c4c1b085f1070a17cc28093130c6217bc2c2836102c21d1437e871305e21cfc31c84e31dbe532436a8ad7081e2d5231cc155167518c60aa8b588a031c4c37e833702c2107c9ac916f073e0d842f8946f070a17cc9238585070a0d8437e871305e21cfc28085ef0846305c27185332992225c36a8b6b109e274461445018b0a0e1437e873f185a36bc7fd84e30a6621c440a88131bd61fac42594f90a02543c5e545f3a48e34a468785ef08463b7c5fe9313162d17c692382f10e7e2b0c55185ef09c63b7ca1d8a11041a4c4c51f442385e2344c7fd441f8b1a107c3a890c10dae461a20fc6530cb210263b186e50ab90cde601877528de0584204820b084637cc1d08361070a1c4c1788709083e30cc7fd88151026220c4018337187a08243118df8883f0dac3ba946f02c2102420f820b084637cc384867d06c20e143a2832b081e2f4c1ce9439011e3e2c9e5836924b6052ca82440f8d4a0b9420744238eea0584204841f041616141c286fd084219cc2118ffb23d646346198bd30c9e1a9434182e50d7a189c9a490fa883f0584a3787751a62082e33f820a881305843ba8acb0cfe1dfc07d820b8b1a1c1c3a841618ef6082c204816126b23c62105c161041619fc204871326b2107c2718361074217cc9ac86a1248e4c4c6cb8c110d2e376220fc40926b2058410585f10be6107c10583850dfa1c4c178863086730d8419c441f8e7e0bc43898707268a15840b0820b070a)))) (q (q (q (ReplayFast.packedGroup 6 0x21ae34d83b10ebd20fe3a294be900320041d08c789003226c1d18c208f2f19246f285311b691e0695a8a6d072633ba383c09d007200dc19246d9a38a470a366c09d00ca00e401b806328d91b2657e850115d11b1e04e832106320c9a258caff0a022baa0b3c04102cd0efe6528a0919610dbea3c876a863b18a445341138b0250ba04ed447013a0efc383945d1b25027618e877b0e0e0efc0898d65013a375436e92ec813b1c1c1df809d16be055c56541138e0e0efc400831d0226375404e8b5f0b72181469884d5112d044e383831d112e1b748c88112862b1a0c94841ed8e7e2ee2089c11310020efc3838d310c6221ec41d86730961079e0f6826c813b0c74383889702260efc18e88010e0e1bdc36f86dd013a231c4fc89f519220c546ea919129e234c45658cef0c62079c2c2887310f236dc88f88b30db20e1491086c70da61cdc1ad83eb0ff60dbc1e7825918650c5604e8707077e231c648811310021bdc36e84e509aa34c40f3856b24421b646db409d877e0c743838501013a1dec677409d863a1dec1df831d10021c2438386df0dba27e44fa86c923224d4c2af8d31159621aca4c8315090210845e9809d06c2222a364c113077e200438386f71baa135469886730c6228b443d884f0d9205cc56541e782262004318887b109e10841df831d0e0e1bdc29984e324ae079c91046cb8d7a038c26f4113918e044a317c711247d17ce2d28a8882c333bc0b08c9082270c741df87071b26044c07d877f06390cee06a82bf1759044e40083bf0e0e0c7426a8d310ce613346b286270c5237e46c985ed0226079ca728837106621bc42585f3067630cc12a8a1e867720041df87071b2613546988673099a3594a7288371006212c43786d723ba08244fa89f9063a52ac10c8621237a32441b08ad1077e1c1c6c986dd0dae1b4c271833b1b6e041c3c045f38d962b42089c3bf0e0e0c7440084d51a6213346b28d930ce61b5c31386291bf2477434f89f513f22f4c341846d0d7a0b6412091bd022612c6a7281e78b0a2b2a089c12b0e0e0efc619869d08d61b5c18e88010c4e18a46fc91dd041217cc2178d9313e627dc317862d0dbe20dc419886f0fe220fc36684b1014a029c3cb8b5f0fb607dc0f181e704420ac40898367073e0d4a2f9c6291bf21a7c2f948c78ef60c72445c08f1f1d10f694c8a3122264dbc21e4827811e28b23c0c5410a4d1b66297889c8c9314dc07d46058c06431c432872f10f218c21dfc775063b0efc18e441da1623f9415590a4863b0c743b8841c8a0b16ec2db8b1e883b1074a23831d1bca33b456483930a0a200418e8671288e36442c386f70e9a2304a4c8648883b511c20e86051ba6057456446058ee20c7220ed4470e0e18145da831d0ee2511c20e850589aa34ba20ed4471b220c741c388010ce21bdc2c184210e9a230441c841d0c9e122220ec6f71002511c6c8831d0ce20e1c53385830e9a230443c86cd047222fc42584210db227bc4f58ed70da6141456488790d9a20e4576815b02e610743c046d9a88e3644352831d070e200433887090dee1b741cf83a1191e46445648d2f2a02299c3a686271182188410b864995da2f42302d4470e0e2ed418e8387288e1dc4a2e8c3104b2511c400831d0ce21ce42f686f70dba464469785830e9a22e450f92ed1ac512462109122877f1df418ec6d70e0e0c7445d8dfa863b1c1c1df8c2f07621c1c3028dd11002363c18e83bf185e1a6c2488ceb0c921b6c6b086a30db213243838d8f077e30bc34d831d0e7620042f68d2d084215ac23787931066122236cc6730cea34b489f8bce8c931cec2f684710c92222c33a88c68c9311c42db84e510ca29dc2aa46058e0e124467583bf185e0c7439d8d8f100217b436e86051a5a1084339949925da2f3c6b08ac7011e11ac50f85852a3d181636e886c89231c1c3248707077e30bc18e8d8f10021bdc3028d2d0db22b1c248846b145112462c2867308421a6c39d85ed231e1e4c40a884d10660dbc24886d329651b6640087071a5a19cc6c78421063a17b436e8de3104e37442d086d88c0b1c1c5c187070dba46443028dd08d931394210856b0a0919261c28ac6891b1b7436b852c877f1c1c24687071a5a20043398d8f08420c7439d85ed077e358434c8ac70b0a448a1dfc3bf10021c1c69686731b1e108418e85ed0dba19246e885a1099a378a324c4cd104d0efe3838d2d0c9220043398d8f08420efc675831d0bda1b7436c8dd1104e2b1c1c28a290e761a64235888b102a2334364836e904f34b439d8d8f1bc615dc4138d610d32448a413c59b0aad192638383bf074e33aa1dfc6df04ca0efc1cf837e877f1c1c18e873b100217b436f86491a5a19cca318b5b170613346b0869908d6222c46683bf104d2e0e3bb8de2945313346b046d988de15ac33984210c0628a4432464984ca1a9418e873b0e0e363c40085ed0db61b64a1487851ac237442db869908e21394563856f0c92459ca4b8865179e19d4445448d8eee13546f1431d8e0e12345e7825719d60954617831d075a209e9538c8c863b1c1c2468bcf04aa30bc12b8ceb04a6192c327831d1ba2363c2728ac70ade1b7c1bf864987860f246468b5b0e3216ec413875e891b1c1c18e8dd1091a0e5c675860582ba2b1a246c707091a30bc17286d90db611743418d8f063a) (ReplayFast.packedGroup 6 0xfd46dc824104460b946aa8dc9a54e0e726aac3051aa936e61fa8ce702861b8c3788351036251d21fac6e30de203846dc83f527320d526dcc6e30de20d441fac65d0bea19542fb86bd08ca09143204305807210a437186f10bea17ec36d8305064637246738247040e0b94176888d06a236e408f82d507ea308474843f587ea100c76743f587ea30847714dc99a56092c61043058cba17d432a85fb193a372418286bc9b93327432e86550d7a080c6104dbd9bc2073c562451f8bee17e428f84429b7317ec67393b90de217d436d8c9d25920c8c07693db20e118ce30986329a3f3a4c2fe8eae8af315e42be8d04885317d468f84291aa2339c2fb8d2927721bc436d88971b7232741238323028246f26dcc4291b7235426ddc14303ad36e66738da18de21b6c6c0d3b10649355637886db064135463138d2b8cba195435e4d2993c618a44f64d159a5634ba214c6270cba195421486bc99d32f443148bcc8853093467486e30dde17d42fb85f91a523454601889715d637dc26691bd09b613542208d6302a605142148d2f0a5251749b98db49a5317d468fc5f7180637c268ac9e50c5227c2689cd8d0c523642674c5f50bee37cc6fc86291bf5339e37186f10bee17ec1a9889125e533969c58e7699af199c32a829f05ca0bac4464cd5945a1662666ce4b09f63b02661c6e30dde1bc437486db0362486265bcd6f1a7216c46bd43f987f239fc73e83f31cf532762fa85fb051231e6123820698cb4de47134c3f83ae0d440d88354987b3a842fe8f08817f12ac05f4c2d9c863c0c1578eb894ef29dc0d64c298eea06b2610c465143d306617492449807300c3bd8df8980718a43bd8df297fb2b2455f862915892fbe32d86630d792eee3529212976b1dfc53bc0fb1b090bfe1e2872b14ee0bfc902809d2212519a44bcbb50eee225c3be8dfa9773037ca4e4bad88c646f42a64b8388c646a25a5c45900e9044e0898563285e15ec6bc4aff81f606b255bc7e70fe529de55b874914ee54245268aeb8ef627b255bca7724a654241cc8a4d13e929de1e291790026483412182230eca0bfc04e92870732293453ac9ed0ef627d2526c7750ee2279a514c05b00be15221c4c47b07111a9e353872129ad285643d93568967468c05084b29393011c025852c86df523c37386f306dd271e04d809f0d06020240bc0ed24e9200602594028ff31a7417883a10e3e08344f5887f110e20443c888071ff6455c8aa45778e0615dc88742b5867e517c15a47e983964242349c20914e918568e789ea85631a5c15844938cf20e543a6448b88e228248e484b4884706347f543898d5a130a0d6c4231bc6124c6de81ad243e124c6de81ad08ee108c40b8de2835b108c6f1868d156e347c2498dbd0846378c33f8d81177619ec0d68cd70712095c4008de50e7e27244e381551696122c20c84211bae4c8c100922903e6189c31b827d1bba1fa43f285ef0d2622043c9861508d211ac2178d510c8a1a8c362448b956e1fe46c085851776023c41d848a90f711642214801956e06b466b8801142a3082400c8010846378c33f8a4d156e06b466b8ffb145231e2400c4231bc619fc52681ad19ae205443d8c2104b22002526c4231bc628c61c0929690f72adc0d68a1519ad200640081ad19ae491c45d8ddd0e4a1a5c1588c789003220c2118de30d4219fc16c86bd0c4e491c45d8ddd0e4a47dc63c4423956e06b466b838d146221ec400951d2626491c63c8c211bba096434b871d056210042114a31969606b466b8155156d1d7e38b85c10ebd27ae38d89ea945b1d14a79855e901f155c37288b68d9f1c7421146c588fa02cc2614493835a124c66b46478d9e1afc36286d1101d124e0ae8ab68917124c323848a943f17dc2fa8640902f163ca7447f9902e378c34687f8902f2adc0d68cd7102e0e1c50f918d18f21d245da8a29aa3a05545a54a1f835a335c12c8c21156e06b466b8749176a28560aa9313169522d633986ff0ae21d323cfc5ed0ce611ac3cf47f9902e2eec0d68cd723d631e41c187ed04ae1fe4610889b1bca2ed41d3809d156e05540ae8b4b1b7a0f3c90f8d1f287252a4047840508023e347b280e1262d1fe640b81ad19ae47ac63c87f90fda095c1d182db013a22d45da8ab702ba22246de921f1a3d22d6392951d1696499445b8d5085630ed47fd820d23ce0ac2182c24b040d09a6182826906fd06b645a81ad0732378a0d6c87b035a0f3417c837f0cc6151c0d648b5835a22d44f7c3cd24cd22d69588bb49117091c50a41ad93de22d463c8b4b05f24a9455b8c2129322eec16d82551116055c6de90431aa21a8493291690ff206b46d049ef93de22d41bc8bb50dbf1b7c8c248b596962adc45a81571b7922d645a86ef0cca157a45acb4b156e0714a4c8bbb071e076c9538c2105b6095417f888b143e0dfc1e38de50d3628b43c28d1f29521f9451887f1116a28a2518c67f176928a63c28ab729321d1c3379503145128b634f86a31bba354438a85c3149928a6a4c8bbb0e8e19bc3c2847b1a3e354404792c2943f27244e39342918f027419383230492496a447c25505b6223a445c88b118e27be1cc8bb49117222c61086af073e1da24f5c69522a5231e4458c2124a631e41d691751bc9222e1d88de5075231e439292808f930f348b741ad8f9206b243dc7491769)) (q (ReplayFast.packedGroup 6 0xb642fa88d913be37b45e386970e3a0e6412a91db1be61fd43f9867911021f9c8fb861904f6113c046863491b317dc2fd82750452036c75488d9080639e246cc2750bee17ec11480df05de01cc1278eb911b2347a4cec99d04ea0a9c06d86670de20dfc1ef8bfd1d760ccc73181b126ed2ff62fb820d05b652645e64a6783664dda4cec5f70bf609d415382291d4e17dc2fd8275054e08a406d84011d5119c62fb85f51bda096417886650dde1bfc3388ed70ac2157413a85f71b9e15b4674494f856e08345fa416182c2364a1dac71d0d2e0ed4a30493d9bee323c1068c3081b7036c46c8275263520067428e790c263a422ffc45308aa3c1a216ce9b279a3aba06dc94f0626036a162c5f70bf64d9206dc94f01b610b413a865d0bea19542fb85fb0db61af498d824d01c6327411285ff0ea2496c16281530bc2278468f8ce51b7a184c63c8801139e073c47d42c584ea10b432a865d0d7a09342ff925b2562253c64e85f70bf608948f286e32636036c37886e90bea1b6c49e947f17fa04ac0a29385243626741628df0933b4e1c9d2899d19ca3c1c7828e6b0bbe073422a872f0a1a50522ffc5f704ea17ec21686550cba1af41268225129e327498d80db0bea17e453385ff1806225c6f88df7099a267468f86131a2711047824c799e0a17f474e4a67927a036a4a7c6550db6253c4f2c753112d26762fe8e9f09f6391a4b7ce151c3613ec6ff494f8bfe036c21682750cba17d432a85f70db61af43a984d5049a31e4a3f925b029624f46018df108423a0c1fe8d8c927b17d42fb8d131b1117fe0a9842d04ea197432a947f0d79036e2168f0d04ea197432a86db0d7a038c98d824d0bfe4f043a992b10626496c72d8e9101b63c7427d892d997a180663089911b21036e126842d02a6036c713817f11fa23ec8d345ff885a195432e86bd049a09d498d80e31e1a17d42fd893d08da081c75289e502a6253c4f089f9125a18042ff91cd072213544b78a671339279621686550cba1af4126827526363c342fb85f91e3a225c1b484cd029605142208e5b1cea4e1478a84fb0a1a35ba49ec42d0bee09d42fd86550cba1af412682251d724c6c0718f0d127a422472d894f1e3a13ec6748c0e929f10b432a865d0d7a09340a98e0c927b253c4f2820d127938666728e909bb30fec1fe8e7a9b1b3bb477384fb1c99335e3818cd6999b33347634ce99b1a08346304405880a3a0a65bc1b32261289e06f931693a309d433386f117c20e841bf8bf4885b17dc2fa825104ea4c6432042a398a2341469785011945036e06d93e1226509d61518ce904ea274456443058efe2b2213ac65504ea1b6c3a88561278217d4430858d1532289c5588a7d157e1c0c237867b26950a8e67482750bea19542fb85f90db60a8c4308751085a163418286bb099a136c2f08f0d088250847928f1d1e2a142465b8dab08423442692c16d1bb10c1632a86db27363792151c2a3060a34946f2c65d0caa1af46adc27726ed3496151830519d209d49e086bb1d22100c1f881cf038a3b8c7818b4f079e527268ac24f143d33a61518275278217d42fb8d5108522ff46928ce9060a34540e7939119c933a613a93c119d217dc2fa8bfd0bf21b6c4308d13290610b463c8421011e3852692c65504ea1b6c6a88751278233a42fb85f517fa1b8c37785f91bda37c46928861099a136c2f0948318f211046ad8523011e385c2188daa9a4b1dfc68a4ce98bea17dc6748bc69a2b17d42fb92d898f317d42fb8d151a4910a62fa85fb18f10c1698b81e10286076c037937c8547038c03685f70bea01ac3208d2a84eb0a8c13a89f9060a197432a86bd049a0d9c7064275860a10a413a86670de217d41898dc906fa225c3bd8ced1b223794a688ac89b93199c378837d0f0109d61518e1904ea0c1469580db051e3724a4e4e1984ea197437885f50caa17ec36d832725921af213bc251184109d61828365184217ec2fa830504ea0d9413b820706220c5418b84291c4e396c778818507ca0cac72d8f03068a0f7473a818925750a8e1828365184109de182827506ca10a41518e190626308413b4edf8ef634ba13bce271d4a3bc413b8bd3070e2e2270cc2a30de21b6c19382750739383653a91bd112d0a8e3338655053e1aec1514de58e021dec6f88d2f19af19c45334c2d8ef633b2151c6670caa0a7c172827505460c141898cd704de10a41958e271d4a3ae48f28e5b259607943e987b10fba083c6f28345185a3c0c1d783a3161629b49d7817f1d21379619586e30de20d6473a83dd03124eda6f0cc330c731dec61842758c7209d25ddd1e9125518e631c8a35038a379213ac30504ea2eec6f08639226d378618284290bea17dc6ed8e9097770ba406b8bba84eb0c1421485f50bee378413a806d264e0384748427584de199ca4e8275062237aca3391369bd7380c73d82731ced09d6333914d226e380c73f82751cf537866f08de59596378e3bd8ac89bc30c1433386551bc20e041c98bd305460a8418b8de51c8a06147014de1860a199c2fa86550bf6378c6f28de10492081c18882a09bcb053c333946728e937863338655053e37826f1ce7f072e37865e983f58ef62f42182c3f5060a4dda6eec245044537660b98e449b73119c50f4da1848222326aacee108063a32182cce7060a36821fac5f70bf6) (ReplayFast.packedGroup 6 0x110c22084cd237e06b4107c77701b504de1ad86f10db605241924001846201042fa85fb026e00dc31585ff180618b42018e8301be05243c583631cd6202440587b10fba083c00081e522fe3a6c12392c91c2a031471c8045170601d47838459286e3c123c5c1370282011c2ff862d180600dc11880df06c6449c4048f0d0fba083c10a81e50c263a6c7828247169518b6095813b02623a0c73580df0dc61974785876301b61d7440e45ff8c5604dc01b82310082199433385f50bf60cac199832f1cd63bcc02380ed102e457c6748189036a02247418e39259204ec2ff93c5275a1e62315c13706b608242fa85f7180618b473592f306661aec7868c810c56321a316c037008e050421691271e1917fe06380cb1c7238540da82c100fe030c05c4137826e100c741442d889217fc227851f1e0904de1ad82dd026e0cbc77983331cd6037c9cc42dd8de21b6c64e8322826f394409b93a5046208240208e9b03ca083c3ef87dd0faa2024216836305ba31843c5862d1e19318668a84670e663c1a16ec2310186318474d81e508023b0420182dd1d061f745e6820f1cd60cbc0a1881da72e3bca16ec7d305ba20246308e9b009e08c42018e83103a38e40628e1519164d8c00e836319d30cac199832f1cd63bcc0a181b1024120763e98c611d362074645c26f259520762018e830fa60b74404804f04622074779832f06c520760d982c11192133440e42dd85ba318660c8ec1019203341f98e391c2a3b9c628c293274d306664e83f71dcd0b7674d92cb05ba3b04601c6bb0e623c325fec13501f92f5690d8f04979b08c4199820e93a33bcc4e1c6e30cba2676785894f8ed624f63ae80da904f0eb45ea43f98bee17ec15382af04523aba1f8c0c7019e38ca1afc7750eee375a1aec245184109d64e1818b031a38aa0f9ce6301da392a06dc35f03e60ea406d81f3073e274206dc1f3073e09d432e86670bee036c89782cf05ca10a206dc1f3073e09d432e866701b60b944a782ce81b709d406d835d0c6a34aa06dc0db0de21b6c19083f103e60e7c32e8667059e0fe416b47f587560e8458543f186be07cc3fa83a107e11fd60f9839f16010fc60f983eb06be07cc1cf80db04ea197433383ab07520fc41f78b0b17ea39f475d863505ae3aa40d78675866a39921fcc89907390d7e13a835f04f632421afc1f3073e1974333827507f218d41af8be105ae036c37886db27822ddc21487f507e239f41928a57274e052433a8e0e8feb0fac0f94675811e1f344308c5087f307cc1cf82750cba199c32a835f17c20b3c1ae86bc86bf09d40f9839f0cce1bc41bf931e83e70d7c13a81f307f231f43bf8c8e86bf09d40f9835f19210fe632a86db0ea20fe431382750bea07cc64293c116ee19d42c6886118ee3144630882714ad0fe613a81f30bee322c2fa8c8501b6323c31493831dc61dfc2018c7d0bc63a421afc27503e609ee3bd8c8e83e71fd40f9827b17ea2644618427b8fea0d7c1fc827b05ca0e723fac35f112e0d7c1fc82750c6a09ec64e81f301b61bc42fb85f90db624f426684db0882267461889f11bee0b9c4ef8e0d0fea0c940a48800933b036c2fa85f718060d84771493d8d760fe23facb5d038a2b2231ac5f70bf60904112427984f239f21fcc0db04ea197433383f91aa21fd449e83db133a18d249ec3f913be24f433286ef0abe1dec5648b5d02ae374a4efc6f128c524f61af83f904f624f41cb8bd31596036c13a865d0cce1bc42fa85f70bf61b6ca318b5f038a277c192912f040e0b44035806f274e075c8f949df8636205c4ef93a71bd6299e06982d493bf197433385f70bf60b44112806b00de075c4e1ce5d033a38b249ec35f19de24f4565499d84ea253e1ae8d2a927b0d7c37186ef0de21b6c51688d982ba3752440d4ef296a284a3fac65d0cce0b3c1ae8f028e0f095c76b43f983e637841afc35f04f607cc1cc93c101b609d432e866706c230c46768bd123d620543f5870706ba1aec1fc82ce8e0f4f045e8839919da095c56489f10bea37c406d86f10e0e0e0432e86550db61af460c82d9193a0b9c9c894a9064a34bc20184d31c32052403a435f84f60e6406d865d0bea1954768835f1dc61af464e93911d2a338c4c88df086bf0e6413a835d07b2036c32e866706be1aec16846719322358a1afc2c106bd18d653382d087f30b441afc6550db64ddc0d9939b03b505fe0bf8e0686bb17dc2fd8245044909ee13d8ee506ba1bc4333837c86bb0d7473380db1d9e09d41ed81b1080639fa1aec0db1d9e09d437885f70db60ccc755912f06410cb67308e750c2639b213dc27b0e92372213dc6f10cce07cc1be82750bee1b6c06d8321225e197413d8bf519de4f0421483f905a20b3c0d983da84f7270c9e092b484f34dfc73c41f384ea17dc2fd82a7045209ec1ec8ead041a253c0f98ee5070e0e0c6fc93c1179907ce2fb85fb04ea0a9c114827b07b23ab410680db1da2253c12c85f51bda0ccc734832d0de21b6c1c092d3102a1fac1ae8df927822f3416d867504f207cc6c0435d8bee09d42fd82a7045209ec1ec8ead041a19c44a7427b8de2199c1be827b073217dc1068df904ea0a9c3bd893c84f717dc2fd8275054e08a406d8ea906c22b24a4c899d0de2199c1be8c9d0bee17ec13a82a704523a4c01880db1d520d741af83610702))) (q (q (ReplayFast.packedGroup 6 0x5fc72348599522216455e43f9808e0fe240ec0cf0196382a40bc04300823ac2405c1371e21202609d8ed88fbb35fc3148d7c8fab1b8c37885f70bf6088c11282c906a51f3e78e8ebd1e2919d675486751da11f2e02d81e08f6b154474647b184a242223d4c77511ed1e961dc80da8f3312ac2d58d488f2b385c2568e2280034e44000474b81c2075a1a4c5510a1e1ed2162c349058904de78b850d1ce104d63a58e7e8243036416a40d58ad2064a05fcf1f1e22143c738408d8776036a016d1c11a91002e9ba800b0a12142c736400b9e1e143c737400181aa1bbc332855d000238e40058f09011a172c371865d0caa17dc2fc86db1e1615440168e8308c61d8c3a880db017e12ac2568d12817f031c0d2865d0cca4b8c3d4881b0b8a141c3b8809309864692016c00b0bce0232000c0d50dde19942ae800b1e120234371865d0caa1b6c2f38e830ec61d4478580db0aa206443ae8ef3000239ac0da8b450eda2d0a000c08d0016179c74180450002394478580d51e1205c406b84630b9600dc09b87cf019e3b048d3802c8017035478480011ca2048400e80bf02f605f470a8ee70626026400540bf9e0e035437780011ca24ec473580bf0cca157478486e31e16149ca0940bf8a0e143405f412181aa1bbc0008e51276204d47358f071e1202342e5866526563a0c0c5938501263c14286855d01d605c454d92350ad615b4538941b28d1035604680d50bca3a0a06ac0011ca24ec478587950322035473581210f7621747858e6b026e3c1c04685cb0bea17dc09a853b0e661cbc7698ddb1e191e562f0808c81ab000406a8e508f171b8c3778047009614a2316c0eb021918ae022927e8bff128c2cd4439829a10b6231854a880b0adc662843119550fe6076915e86b71dcc3b68ab883eb0524a1841df82921f320d5c4a3287104e632a9370811b19943778f0b011a3c242ae8551027238540bd85cf154d04e6785808d1e12154433286ef0aba000472880370dc617dc2fd85f90272011403f93a700524f040768e6b026e064c29684592719064e6ca8a9b0b02366a09cc0011ca21b8c32e86650dde38e40c984ab098603740498507276239ac09c85270f4a05340ec8e828327000472893b11e1638e40d2808d1e12154433286ef0aba1b8c2fb85f91cd604dc09c8b310a4e14b4231844082730004728810f037104be9e08596811b023478580011ca204bc09c85d71d0504e60a69430825f023478585d31e0d023637186ef0de21b6c516808c817f3c14049c5f70bf221ea046c0bf1e0e3c2c0008e510dc61bbc2fa85fb2762165409c8e6b026a149c9e08e15007e04dc099809313422a746cf8ba110b602348bf822b03ea081c74d40bf8002394437186ef0de21b6c0a68a2d017e50c474140bf8002394409c8e15029a118c2a28507025e032c3e780be8273128c2c9412f82da164c2518e14824303ac09b810c821f052406c81e081ab04bc05fd3b11cd5024e29c86490a7500be12082bf1119002e0498ec0800300040178e828003002c76985f70bf60004760800b01271004769400180023abc44889d0805f002c016c4031da5002e06a8e83001646e405f8e1502e600bc760814f01d21eb432e866501fa013c09c812d012600b47838e6b090a09bc23185e727aa147c2618bb9016e466a017c0cd005e00b206ac0bf1c2a05cc074800b0f5a2ff205fc0bf01ba002c3d693170bce179478392dd1e1102fe074800b0f5a3a0c9d08bfc8147034c89b402f8bea17ec137827325d63a6a005c7b300160b141a48343065639ac0908ef28017002c757810f1cd604b41fc802f00821ecc0d587950186039c06a82a701861ecc415846308b211947838f051e1a4f4428686130312028c21c80bf1c71002e757810f1cd604b41fc802f00821ecc0d5879501861ecc08781ab1cd63abc3ef882b01aa118c22c84651e0e3c14786850d2652184c005843681ab3abc0878e6b025a0fe401780410f6606ac3ca80e70dc61bc437485f70db6077c783938524363c149e8818901aa3b04067819283bf3abc0878e6b025a0fe401780410f6606ac3ca835b02a6224c0c480d51d82033c99b8e82835739ac2fb85f9089209dc786844f1e0a110422184bb0a0e3c2c71c81a9112504d622486e30de21ba42fb86db1e0e11349c28bd482434edc0d58f0a821f04847608145021e51fa090c65d0cce0b6420282d101ae043c0a285ff1de6199c32e82d9080a0b440da8127024200743158eaf045e010401785f50bee077c74181350859077e0a2810f0bfe3bcc333865d05b2101416881b50242007405d81270dc6077a315c6e30186033c05d8e8303bf12ec0ef85e7222d10162ff8ef3080a030c06680cf019238547418e3900fe06c405c44059d5e08bc20285ff1de63abc020802f0bea17dc315842d8f2a112421693271e1918ae0a28135272e3a0a202c06100d601b441284048bff0e7c4e1410f8dc619740878345133a3bca1fcc22f04663b0435d8f0c821f0cac3d98e6b025a039c087835b9e1604de28385f70bf2142c2878f070f963c1206ac189026e38e406a818b032744dc74141378312064c741814f28e9000600080df026e0cac1998e6b02860d6c0eb4137980604da1adc1b1035e3bcc1fc8e38826f037c1ad82090dc61bc460c86bb026e30fc78685f70bf2321c3098f0508b2) (ReplayFast.packedGroup 6 0x184c205804d00a600cc00e807701ca384c0c7800d0f0e20c43e18435086e05942d88e2281cb1bc436d81b5282e0c92059cdff02d600bc70486bb1c4e199c37886db1c220df4072801d0166384c0da941705ba0c82059c5f706da063c15b89ff0c2602cc0b18e1681cb00bc70486bb1c4e01142fb81f31c260db40c788dd056e27fc8af86130236024c70b40038bf601f42fa92c9018e00042fb86bb0006390c71785fd01ca38ec08880fd1c7a07dc31a88911c6e06541628e35039a063c39a8d5916a610c408f8da8832b38dc71e8e3b03861b8c37785f51c5614a42868195036e2cd20fbc0c7000603f471e80e51c76000403e86bb1c8617ec2fa92c91c5e17f42fb8e310c2637a435d872f1c85073671e8e430bea17dc71a814b8e6a37a207ec0c70006039471d800100fa1aec72185fb0bea4b2471785fd006a030c2fb8463029638ac07e8e310c26275c8d38ce71c6a0ccc63f414b88c6044400080c70006039471d840b00fa1aec72185fb0bea4b2471785fd006a014c06186e30bee011c0a38075048238c43098d57029622ec4178e4101b616f421b414b8fb64f32088c00301ca197433284c281fb012431a91a719cd020e027805301050396000807d0d76031c0018e430bf617d49648e2f0bfa030c025809308b20394063807d0006000435d8e430bf617d49648e2f0bfa11640b18e410a3e38f42ea8e3d000203f427d93b11c5103f62fa84cd1af90396720803503861b8c37785f51c56149c0cb91a719ce38d431a8e31066606e457740bf8976058a001c045006a01fc8af807d005e1aec2fd85f52592013406186e30de2000c05f918b017a0a9c16088990222058c07280fd284e3a8c49e8e9881cb039400086650dde17dc72f8e611cda0cb415281e508164ca415b855d02961f7a0b1c5f70bf2507a07ec001022217f403f80c3017e02f403e918b008a00d48af802f0dc61bbc37885f50bee1b6c1fc811b145a509c04980db02c603f472c8e49039a394a07ec07f23161b8c06180bd284e036c00085fd0312011401a915f01ca00bc07e41cda35e184c6e1416381324eaa07ec04f00a217d407e87ab0f5e1ef43ec93cd03f63adc00291af02c9044603e807f018602fc05e82c123161aec3718f03284e24f479240bf8006011401a807f22be039403e86bb0bf617d496480c30dc6197425584bb017e044473a81f30ed624f478141118bf601f42fa92c90d7601fc022803522be039400184ab097602fc0c885fb00fa17d496486bb00fe011401a915f01ca000c25584bb017e1bc436d86e30dde28b401780510186000420c865d0cce17dc0e681f30ed60dfc0b180db01720a9c0888d1f0bfa31e421a8e990c2620bc15b87e307720852088c4bb008a00d403f915f0dc61bbc2fa8b410b66168459a8b490a4604442638b8305c24ada0f9c1b5058202e20e6c0010bea17dc72f832d054a17f49ca8dc282c702dc2fd807d0bea4b2435d807f008a00d48af80e5000612ac25d80bf0de21b6c37186ef145a070c32e86670ed606ec1bf80db0232058c3ae8ef482c7011401a807f22be039403e802f0bf617d4964804d02c61d7475641638002102c2fb8613086a0adc415814b1d320eec1dc8bda8297000401985f50bee07942fe878302c6370a05fc6f10db61b8c3778a2d00fa00bc02680c3000200cc33385f50bee3adc7518e731e263c940f280bf081617f4309843516a2370c41581b50f060dfc0b18cdc817f06240c780b905823bfa001c18b00fa01fc022803522be02642fd85f52592039415280bf005e013c02980c30002052c05e84ab0976000c75b8eb10816143c041c0830219000e37786f1020e03dc072807d009e030c00193890216002c1999405049a3b842878ed4800701f402980510f721ecc3db87db0f7e20840b881cd1e263a74774855103ca000c1c181f6839b00042058433086a143c35d8f24829701f403f8045006a457c37786f1020e03dc16081cd01ca01f40178045009e030c9c4810b0a0e024c0f9833506663bd476893d1049a052c5c18ef683e703947568eb106624f447548eb3049a50120e6c07d05820a9c03f8099008a00bc2fd85f5259201443dc87e3039a07cc75683e31d5507ce2fd85f5259200d402880c3066a0ccc74c8ed103ca093435d814b042201d478184590c263bd20e6c7e3039a0f8c74c94091d59073675594091d2d02fe03e802f009e01440618ea11d6a07940c580bf017a0a9c1608efb066a1f8408540bf820e013c0298001095612ec05f8f11021a102c041c7b7104210ca03ec0cf07e2207403f807d054a3b2203ec0cf07e2207404181f3008a00d403f915f01ca013c03e84ab09763b3476185d10aa2143c937810c80fb033c00081cd09ee3b1c231881d07e213f427a81710186020c0f9807f009e17dc2fc92f5017a11044ef8ecd1d86158437786650aba041c0e186e30bd617dc2a883490a1e06eca13852d197e01f46cb83cf01b6318c38a8dd9156507ce0cb8ecc839b033c0e685610cca1bbc2ae8ecd0aa22a32097c0f901ed020e022803500fe457c37186ef0de21b6c0f98e63145a3b340b58191025e020c3d587bd09fe3b242a88b27000604640da8c5b07423afa27fc4a327d104be37886db0dc61bbc5168045006a01fc8af81f301f2000420c84ff199a3b2425185e1025e4ada0bfc181193a)) (q (ReplayFast.packedGroup 6 0x3c6a006c00301d601f400480c30dde1bc40068019003a03dc899807b00ee11943d88003001201f4075800d0dde1bc407b80c3003a44cc3a4804d1cf60324716807b1cee006403b80831cf20794137804f00a209e435b87d3259501de00180010832386403b408388ca091484487d480f700741528e89052604d203bc00300121bbc332801d054a157474485f500ee161c2ba8d7280ef3a242fa87b5155101363778665003a0a942ae8e89000210642fa85fb25921aec04c8e191cfe05f442c400d8006002401a80c3000210642fa85fb00ee38b413a80c900f639ec96486bb1cee3864026800d0096024c22c93850372469c673827915dd01362fd85f52592000420c86bb1c3201dc13a80350cba17dc2fc80490c6a36844488029254e06dc5818a0d071a057473f8b41051e1294a1c400d8002000c742840b1d22013402880331cf220040f2800d0f0620c43ef8435014a084203ec0090006000420c85f50caa17ec36d807d00ee38b40648e7b25921aec70c8083278250e42518750810709d42fa81b916a901f600180090186000420c86650dde1bc400e80f722660a949e08e890aba020c03e8e19011b1aec6ad4083800600741528e89018644cc9e080010526080c73f940502fa3a1c27b8a9680fb17d43da8dc680ef00d42fd85f90c55002603b80cd00fa02c49c2809300123b0c73180cd1d8e1434000840b018a38cc0018e7b01861b8c32e86ef0de21b6c059814903b203ac0c481b30106023476640b3819a000420c8e4b199a05cc545400981624e14049807d00ee000c0618001083217d42fb86bb016600241958635262e39747438e9110023a142868da719ca0c5c6928a9e801302cc03e8077018a000c0618009005e4c5c716400981661aec0589385012601f4001804f00a601440618001018e4c5c7438e7910023a14205850d086e500441780090425031e05986bb01624e14049807d00ee031400180c30dc61bc42fb8e5d1c560cb465b83590016319a059c0b100fa01dc06280030166339c35d938501264e0c0058c688167339c31a86bb270a024c13c80e501fa02cc64e80c706660fdc75540c787ee399a059c5f50bee031c7378e75065a02cc0a540c781d2031a07ecce70c6a38d433a81b3233503a600084190bea0ccc7588eb91a3e143439a8da881cb052416e80be818f3b641998eb2817f1bc436d83248163030c03e91ff016102ce00084190bfa347c74a83331cbd02c62318077019a031400180c3000210642fa85f71c5a39ec02280bf0d7600bc73c88010162469c01c8e1913a902c67488e5d0bee39f467383330e62321a03ec077019a031400180010832199432a85f700fa02c42f380930bc239747168e7b1d0a3a2474686bb005e143c24388010952342a058c6e30dde179c71680bf0a5901f637186ef0a4e01dc06680c50006000404984d5016602c472e85e5001601f473840b3800217dc7438e3d1d8e179435d802f00163c5c96f84871a1502c62e580cd018a000c0278053000217d42fb80b11c5a39ec74286bb005e102c2868801086e342c6d388290842215c29c40b18b960004371865d0bca002c3b180db00fa3c7c3ae8efb1c7e06cc058407d890e13dc67b40778006380c03b8e1700fa02b62f380ac8163142c00085f501d6068491a8b3508422c3a056d385012501f603e818900ee385c0258e010006380c06180010dc61bbc2fb85fb0bf2024c28385270162116c6ff8441112612ac3dc87b70fb61e9c0638dfd0192382c35d8e270166330c448806500723824703807b03f202b413782a705dd02ce71186e30cba02ca063ce230006380c371865d036602ce4a78e128163000c70181490186078203ec0771c2e000c70180c30dc61bbc03e950b0a4d01f637186f10dd217dc36d9173243501de70086e30dde10bc03b8dff01ce388c296807d0162143c000840b0dc61bbc37886db145a06840418b330b3e2cc2058c50f0002102c21780031c061b8c32e86ef0de21b6c0c480830f2a37f40d9808d8ed628b43cc80da80fb143c6ff80010006380c20c85e70bca25bc97e8e1e80ef380404680771bfa03247058e230d76389c6fe842f0dc6197433286ef0bea17dc256852d098634fc6a086291a8501de0018e0302920004205842f1c02030c371865d0dde1bc436d80eb00ee020c2558e230a5a28b403e85e50f32076406d81b30ed501f600084190cca19542548e1f27aa154470d84f71acd01de0d08e228007014c00080cb018e01f40018dfd0d7600bc7138e09017e385c205861300ee3804075818b016210dc9909388816302fc70b808d8a1e388a03bc003019601f40638dfd005e382435d8e27017e385c309804500021b8c37786670de217d42fb8077006e05040468e1106fa0adc1b68e13036a4f6c2918e23170606441238b510bfa381a046c077006e0fe400180cb00fa031c6fe802f1c121aec71380bf1c2e184c00085f50bee327470385fd011a06d40e48b50811b1b8c32e86670de217d42fb8e1306fe063c15b8b5101621dac0468c2680ef032c001807d018e37f40178e090d76389c05f8e170c26011406180010dc6197433386f10bea17dc0598c9d1c0e17f403b89d503e6457c709837f031e0adc5a881190ed61e9463f40778006032c03e80c71bfa00bc7048e0703ca000435d8e271bfe03a40b580bf1c2e) (ReplayFast.packedGroup 6 0xe404e89ed133629d45da8113283627744b6867f0c0a1d442c689c082833cec0b69000826f16fc8614125818e04dc4a89313121204940af8988824b48944c2889b12824c4c484810900c60044092899300ca410c4b883690b7e0d848234137913604dc0a08957128e06b49129313135e244c1db819513ce057c4de935112d20e1c8cf4195883e057c4de4141826e226c031806701f648942a493130282140447f877b1292107c0af89428283018c0088125006e00d449f8953120214cc0848ff51ea605cc46e41378efe226c3578957128e05048df89af026e1df44f341418d5e05048b489ae828325f444d8947028247ac0b2d1e9124d05062d285311136251c38f84e31026214428981092626244a09bc11313b21c0c2f682f10e7e138c38f85310aee53244b4892708e6190a063d17b018e494c1cc8a74826b25344cd89ed0a022562074c6790e0d031e4f6894d0d9a264417c89588073226c06380750072266c09b803901d2031c03a8141026a26242d98984826b02dc1e780150576110c310821f0269050607481b7026f00e4063807502824c140638075002a03a40b29149088217dc09b4165828200e4063807512e216f44c241418072031c03a889b133500e607480c700ea05040ca81c902ca15341e7803905ee14aa01cc165002a0f3c08f81cd0a5e1cac01c803b1136087c220852d091a452427092390c1e07644b689dd1a5227042b587032441076601c803b023e005410f8441091a05941e781cd2472183c8a48037006a06ec2f181d90b6e25844dd920311cd076601b80350076256c471920312f107363958353069e1bcc10f84410a5907260748141036f02dc88d4195899203a40a0816509aa15320b2c72b023e149c66586f3254105060638075113605040b28195099206dc4c085a509aa273a0dbc4c90b4e16f426a8976832b25b42d385bd12c613344ad4165913625744d984c912e616ac26a89a28283031c03a93e127c6050424280151625050607480c700ea226c0a08165036e06540e485a70b6613344db41c9933e168426689a2832b06dc44d80c700ea03a40a08165032a267c2db8972836f226c063807501d205040b2873b002a110c15d819512e6269c4d5846b0ce647a448f81b70a2221cc5b289ae836f094c12b946712a5065644d80c700ea03a40a08165079e16f44bc842112f60054221803b032a14242a4897d0c8218a48774195884200ec3ae90d882cb00542218035007626cc4f189dd084205944e082bb130210c47d48bbb011e23ea0b2c5b10b3a260426689ce82830f3c00a8621043e10fc05b81358d760b32074c0c700ea226c0748135123a0504888890b0b4e13344874141920a1dc448b85bd121613a42d5890f0b1a05042ae413581d2031c03a889b026a052c0b285c30b7e26ca0b2c9810b8225ca0a5c4e90abe050633281378e56027417b883e826b03a40638075026a133409b85af15fd04de44d8137139e16a488889b2826b031c03a889b1336031c03a81350b5e262a09bc1370b8616bc4bb4137930216b44e74135818e01d444d81351336170c4b841359136031c03a80e9133617044c284e923c61dc44cb40e9818e01d495380e882271c143424111813a0bdc94340e99136044408980e91235044e0638075022216ec3ba89128223226c4e08775137903a60af8958818f226c022804b018e03a44c1912108f603f44e283cf123a168c26689d281d3226c06380e9123a0f3c9ae40fd80920114336866105ad031e44d80fd0222031c2de8775136104460258049008e1cac29686f309d20d641e781110b76170c4ba4111920e16dc48640fd8096012402286b1224211eca1982d7079e03f448685a1099a244207ec5bb0b5e13344dc40e98096011c2dc85bf138a26d4395914481cb027433e863d0605031e4bf87751305030e05e8021003e0214043861d29aa110205fc3b3074a2fd2059c09d27bd02c639288b6815b02941ad876f158d029657f8a8e813329a43ba944714d9020e3bd8a6a80fb1dfc534404f8efe298a006c59b10da1652004c04f0006003472e800900fa128c96093c10b3501f60068e71009e01de32a86db0ea2020a027c003001a397402786550db64e6a028c55d0981013e001800d1cba199437785e509aa15742608e70801b002433286ef0caa1b6c006804f00ee02b49cd85e50bce1574005807d0d7613549f484c100a101f600086ef0dc614a42fa93831ad636a421084d51a1901de00480772872128c9d3807d00a2030c899865d094a195436d875100f501f60048077018644cc00e804f001a17d42fd92c9265602fa03bc00d018647fc0068077009e01f2041c6650dde157403d407d8de21b6c0fa832280ef4e14049807700024f040068009051e462403d8ec91e2e3c4406481371c7e4fa4242807d09f607d472a407d800235a46b388230b3e3c7a03dc1130ac635c203bd3c10bfe0022027c04f001a053c00480350186199c32a807700f60c5c0828313053a006400e824d09a2026a03dc00d0012013c03b85e7015a002c0a7807b051e09dc695407b806a1bc42fa85fb0db601ec964832680f7000420c86ef0dc614a43338655053a09248de8987199a0fec6c6407781864c5a027c00d0186013c98b40519d92032471f404f80121354a1c404d8dc619743b180db00021064727875d273a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x652256c1b32579001e25680068dbf140453f45a18b422a6a186c30d0dbd1c1e92382b682d308342df843102d1193e27392331411102604e85f70e524cfa055c14f01c202aa15ac66d0cc610220b4c0a70d3a0cfc15a88050c9e05a225fc1330a1a14ea003c0c5000d04661408291097d02e600e8119017106de0c681b68df7008c00e826c83e307c401446d989c61c7c93b46cfa10205ac81146cd820e062c90046b791022c2a358c17102d640b2345ca9d0b662a9a31ec17302da400a208c63d08222d3c6d285b51b811a163428fb702ee3d1a342c17302f640b2208c41120e62cfa208c5bb082119d605388468ccf4f5c2dd85c3150519162d985b71501190e28585468c7b18f42d785a90b46367231ec63d168e167459e463d8b4e1684598462b8bae174c83f461d8b5a16a46a345ab963a16bc2d585a71631183e2f09480805b4714016432780e64c72016c02d064e37022f5c2c7242e19ba2eac09d05f20e64a0e435b85f6081a1a8c351178e1dd45e1435197860d445c0944516e214045cc435186a24aac5b8435197860d443bf8bb686a345ec5b38bc30eb60d6c5c791bf06a22ebc20f877b17890d6e8bd8b6706b61f24569435b87522f0c1b09247178208343879359174627ac084835b110d0d465d18b99178e2f0c38f86ad248e1da45e0839f079a08345698109210e0d841a845d18496094409a45778ef606b22b1c7791b69157631b93fe800b03243ff87fd0fae1e8c43e80050151037e06f8289145d155624f8426850b03741428081280d151e099853b23a200ea21ec4e90879126e32c8661093602049fc453985ee0ab2297c3851ff514ae0dd92e9037114a61dd92b28a4711bc2b985548a3f091c156422d8efe358a10dc21b0c7634f2020c0410f1208b220bc475082d0eb61d6911c8a2719ec50144ff83a6075403a44fd8d5a151a27ac71b08621a542d8847109ce210c257400f801e2eb2279c00f1129138600791c689af003ca484301801e0c02268c00f10ed130e007934c896f003c8b144a5801e135a246c00f2379122e0078824890f003c97b4483801e469a23ec00f2685119e0078a3888c3003c9684437801e42aa21ac00f243110ce00791b487f3003c8b043f1801e19121f4c00f227900a6007802880eb003c03a43e380b6075a1dbc6a129f50dbe37f90fe86b7201c19e43598dde1b9437586dd18dd0d4642a833c8693003c231919686731dec458432d8b62122a0b3c03102cd0c9e2e586d8864b1c4c19c423f813a08fa191c6eb01650c863ba8bb486070eb43fa42dd8dfa49e2089c0d7022500e623e8038845b08b4a0442d5879a0dba162c09d20b90aee04e9254856302749a042ad813a0c82152c09d064d09e604e8322847f08fca3542758e3a512a127c09d28a9091639c91f8843f19f4a2142158e121182109d4d307d1015e01980568353003c233824f2369001e0d4812d01ce143c00393a283b30d641a880f528b507360c68fca826b02741924125824a19240d68531167104965948b250a6a2caa055c00f0f8100d601a8ac71ba215cc6964035806a16242b88aac800f1e9c41080ab000e10ca089c4bb0175044625b935e816b16f42e18b3081670534059406781c20b52032c2ad0556429a031cfdd1fb20aa47f4406181ae4c0a01dc133021900e613380b5011100de007804723a900d653c85751a2d003e0079445006a003e0ec8aeb001e07644fa9445001e07644fa80358d4204d2007c72d001e491c01a811300ca019c320403580720e6c8f08211001d00561d086ce80270964158400f83b2003c4e7877f13d9004610689ea801f044c3a481d900c60184008801500ca019c00789e113b223ac20f84d526b2259427985490026023c34681cc8027044c4c681d900ca018c030806713c200dc01a803b12de027495893410221003e01c806300c20194033800f1272235c01c81d91276107c49a86fb09aa4d6449789311266161445d84e50a661c849108629126d003e01c800f0d1a4782007c01305b61f4409280010b1a16442f681130e820764007801500ca019c33f84cd0906084c3138641248e1a7c4b6899b1302270433786730c621a74235873d04a61e72109c1d90d7a477c350892a824b1644089806500ce0492108c67f0d421af2009c11300ca019c3e885910026049633f81250d421af49238640824b07644b684211335004e3e8858d0b221d040ec8039006e00d40078013002a00ec0008f83201e1a34092874f073209b40b988fb0d421334a6141d9949a1dd43bb88f5035a19fc04e92b10ea2255c2c681d883f315bc97241f7892a1b2a0e6c929022624920b2c67b220d04464c689450a02255201cc039149a04440e68969024a0e6447a895702ca07660ae89bc82cb1a2c01a803b08ee163c254411183ee044c01c81110eea2762088c1cd02ca0734088894703f207644ab91eb11ea20540fdc58515d9044608881f9839a264a088c03903f204441cc877511ea26f40ae895683f307ec0fc8585039a23d20fdc0390b1a1ddc57f41f9822600dc01a803b039a276447a8421204e3eac0c2808f219a0e6c49341f7949a00e20f9c03f2455076617c86cc839b1dd401c41c9a00a05cc7b341b7834a067481e41959faa06847e241358d9a1b9c3b1412582224efa063d4e7200d00e6031806100ca019c0638125026a) (ReplayFast.packedGroup 6 0x3ffc0b98f6092fb1004905497b805a1a2a4bccf8902e6404a253d01b02e63e620e6cf8b02e6405204fc4a7039a027a253c4a7106125ce3a286590cc211dca424969834240ca376c6ed12d2420a15cc50b0a1240da0dbc1b70d720ae4177453792e614dc53d4973a4ba363a1a5c34b19ee14dc686429b862e0a6a4b7c97312de067c7e640e58c7e03924bbc45f249125d6996837504d603dc0144973834625ba4b8d345112d1bb64b486ec92df3fac0ce905288470bdc13c411382260084983418f831e108a4b6c1a1034e40d21a5c5350a623402079c0f3069604a24b4c18f0316414a494c929035924ee284844d0a7524a64948775127525960bd8f62924733ec69089231b05258e81090da92c314c4550495d952a14d4545495b81ba50e492683568ddb067c81e43538dc21bb41a949598ede1dcc6d949578eea2a824aac09d267d254e7c88f5306663dda364cb250d922ce22bcc57925fe364a268c6a509a120fe121883e92a31dd4696492b92562b1a4a7c5df1e2d25363ba8d9892932c2c1c18ad892830e94622493f95f62c0c2108af690e32ad444b47978f2e35bc29a85311b21208649f894087230e444388820928f13642698074928b01c49c949419282174c2eb908e84bb0974014493f8b9e24fa4a1c1ff0d8d250687c85df212524fe2ec85dd212124f63bb8dd4927724ec2ba8aba92771dc46e0493996ba2c2c57a8501165d249e4938ac8926f15a42c08916926b31dc4c88cd292673a2c0b68e209263336c4c88c7c925f408c0b98fa292571dd456549298eea379a3dac7b5201205cc7b547b582d605b47a3421384261ed483a4927953229b42808a56924b24943b987791b2524966c8876f1b1d247e3bd8b4c923b537482f491b8efa1dfc5ad47b584261ed4a7540cf8d4a2f6435e40cb819641b40668f688197033c0658f86922f37443ba8dd482c305846fd49138e5645da488cbcf19d650f4646402b8056420a487c18d1fe10ba617382e900e90bae17582ed00e9242e90490af080641ba484c3a707622b6a1d6c7190759241e1d192d285730ae4161866e920b06947e74901951223fe3ba8a8490b7304c2ca4669a74e070230ec5a3157616ec55345a38b4616bc55841d98de607620b2c58502c912fe2d7861c825b113425f40b58b6e02d2080c12d0201155606c885a8937117c2aa44758cd2126a212c47508490c8e3728322842f1a9410b488f8752223a268c74509a123f679081911d1523ee72b816b1d150ebe03a84870ba102fe1d780be9063020441848f5a74e0a1c25c48eba76206e2473d02902e63eb2471c1ad0eea29da42cd4cd242a156a418c83122651e8e3d188590b0e15d469947a98f5223f246bcb8913222dda464c8c90c8a2a0c2de8a9a91932a9455885b1151122c697a93b527d24e9c23990d28f3351c43cc85b70b66350a3cccd4b0b7a36623a8c8d70d162324997468b916205c40bd8f6a85c706f43a881b885c30b8c17080748b43168455d87991549168634587990b41237646e88e302fa05bc80348e382ea237646e900102e2407246ec17702d641ea358c8dd0d6205dc80448dda05a05ac84948d7a73e3a32464ce8f02e23c82458cfb702da424a186c31f061a09e244ac16f02e23bba417d37b1d21031e063882f02f605dc799488d9f8205cc7964825911a0644412488da0760684849487b9e9606847b5487782aa055c6684873a8ae54743ff486da62632a242dd38f26550a4e1ce8293026921663d18d370ade35323d1ca7f150e15b454143fd8f460ff242bc5eb115d21563b387690dce4a6a1fec3fd20d50ef60b6816b1e710ace8f382b285230a44a504223844a226c1114169877a05a2423ca0f140a27f428089fe872321c450b839114d520fe0f7822090631a3c143866e903b20747fe482f82e2031a415c17302ee05d47cf42a18d1e0a821fec3fd07ee41a23eac2c111911b3641187d520f50abe04f8140839b026c14c808083070a3ca4140c78306031a032c6cd039a4802031c06500c60abc8594829a9da0e72412c18b20bd11e623c8088904705bc0b8816d1f3d20861c9838f170d20760b5816d1e6d2016508877b141d12a632a866509510d6e13c835b063d0abe15790a08fff03b4882454580be016c2a2429784f20c7c37882968fc301cc3f047fd85f604d23fac06d00d215223f0c06f0a911ed61f690ba8523062c3da41b7852247c20c1c16b02da3d120a0c183036e05023efc38507262c223ecc16b02da3d223ebcd251c0605b40b58dfe8fab05e47b4406580ca018a3e9c31b053d1f0e563838714d11f0680581731ed91efe22d8444852b0a0c14a444f86062b9c1d38af485a31abc1684297852e5032003c44f000d1ef6198833521451e7644d87250f3a49649da479d81a201fc3ce92f48f6b064482047af8322411a120c049048201d20f2c1e517991e260758788895b226c98580b109590d8e19983628f57091c126831e840f081c09a47a5848e093409a47a387f641aa3ced42701791e662d3859d15611e563ba8d4a8f130cc49b447878dd61b840a181510a4d1d461a6943482cf04fc0b3471d84e6419238ac1791ecd1c4e38990ad046a4262389c2370476425a387c2bf04820882384ca0f011e2b520c1c14103064f0a0dbc17502f23cca0a0d1ef028106560ca81b7031606447e64195836e)) (q (ReplayFast.packedGroup 6 0x2dbc5b145158416191ca0d86190a2a05741c286512519191ea0d820b070a18dc0ae869b0eea191a34dcd070d1a2e7c328c8890cf607b43f246478d360eec3ab815d119a232c408864d1a2e1a345b78bb28c6f1dd431b463f82ba34ca31bc15d1a9518c62f6914e8c431a345ca461982ba353a300cb91111233d228ac15d1a35115e9d888dc871b0bdc09a431d92a234c2122c75d0f6904be25a84cd025d085e1d8882682b31c3438b8cc4825f12d40ac88bb262654748b792470dce1b94385839f042e04bc6638cad17e633ac62182b70d2a10c410683610c3226ac442888711061b0c8cc8791100e22cc505833d170e0c7467086290e6e142c1228cd108e212ba122d191048a328218ed24324e2115c313863f0e6e089c28590a8848b21d465d412f825e305c6358db31b5e0d841c28014825f04bc4da89bd070a0e344c489ba825f0e1412289b3071a26241c6919118ae313c218831d102a213442989070da615642af8621090211fc2998515020e1584627894b0d12213c0978b12863b1a5c2f7888316de229c18e8b750c4e49c4641438d9ac21fe46464245991237d42808d8a842f491ca8e9313042e091413dc77b198909163bd838d182a31a44cb8dac842f491ca8e9313042e09ec0ae82b7048a11c429e85b10d2a10c44328529908a12ba13dc27b0ef6333a13dc27b0ef6306c63987f91b9509ee3bd8d4a842f22ec37292472a3a4c4c10b82450ef60e4c15b919117e2310464f820d0cee16244f5887f0f1a1d343808cb8848b1dec65542178ef64c4ca8e9247117645bc1cf86e52322085c13d85ef0d2a14a41228bdd17da302a122c38d04b2261412286c3138514a65fd87f9189909ee1c687391856349c64382590d3a3fec33b858908d646543238650842f0e343bd8c551802265c6ae4159896a056410b827b11b233ba196c4d51a6109ee300852884a710c42f784e722b20cb44d188650142094c441898d05ad085e0ac82170ee209ea300c15d081f1dd46e8427b99a633246578ced0f021be44778600842f05743b8815903f71dec6e9415984f618dc13d840f02c2056426a827b081e34c46b28db701b61a943a283cf0f02364c6fd82170a662f4c1ce808f03f637cc33e94fd29ee37e47ce84310f7e3e6a0fdc585084207ec42682dc881f09ec4db827b02b213543a286ab0d26254434c91bb0eae2334465887910220e143268b6f0c62103c3c146318f3e138c38b87750c6237ba427cc8d1906108416e479f8eea363a3c1c77512211aae3a283cf0d2616f410b839d07220e9c865421784b60b9435582168c631c0c318889f0c4e0bc42368b7482b309ec31b815904f605844db89c10d2646ec3ab88cb102214bc3ba8c8c82b309ec0ac863799de14a63ba8cea82b30cac13d81890e7e14a461987811b6e35944f989f704b20e8c34e8dfb0e2213546988d9309c61614299809d0f3e37cc31b8815109a214c969868905ba056c0ac82f30832106c3c1855d0f6637e49db84310a2918de3f5888311122f4c93886270c6e52ea3cfc4210f3e213c16e4529936e274c349911913820e142de87170a52232c408846b119a463c44183bb0c9a2dbc3ba8def179e49c43138637114e37d24e9c4d512a127063ba8c2e936f1dd46d946938eea3582310cc0d1ff6317a13dc27b0671180626a8ca286731dc4616427b8e8a0e344e084d504f61dc46888d6f0cee1624380874d1172447c19c8c6d23d62eac236840f0c4e335c6d5433984f6270426a87711a2219dc2c4838d1ade1c043a688c11a8e1d141e783391b62085c2f7869516de2eaa13dc7710c421804349827a8c431d144e084d50ee20e3439c83cf28ba1c042c38edf0cee1d344608339042e272c235877b17a226dc6fb4217881e085a19cc6210e5253f43138cd7067127163bd8db4938327043b886389383273c3b884d51dbe271437c89c0938b27146c849d185b23baa4e7c77113971dec6b149c58e0227024e1c815120d27061d189848ce319c462c4985871a16244c249bd82ba30724ddc15d18e926d60ae8dcc93672f7c6178501181918561068614934f1fe4603499fa1a2433c285904893171dd46b541eda23e0e8c32681ec8d270e845f644b5814a238c3e484b48aef0ea44ce44f387521a5c4ce44b5896a238c279867f116e1b5c3a98381035a03ec98992472a3a26d44cf44f3933e238c923951d262606b407d8d6918ba34d46bf87f9181112d647189b30aee377c4d383cd27ca26ec63d88e3079a0b546df8da30e361a844c58d5308e210c434a89bd184609942798865108a220c25a86930c3113ce6a988e305aa36fc4e58da309e628224dec695075208344f588870f22525c5058bbc9377238c1e6930a934f4b9c2bb89b311c61a84a898c7b035a0d8498989a69373142c2849056936f095ca6049b598ba30244c48d7e89e713cc2b249b3a48e238a4d7c4e70e2216c421891590c9e2194441872f114d26ae38f820d0752464c4f5498b9316368a4d3ccd91846377c00a8c7a934711c48a88a0881fb120423f80fd005126869ae84c2933f2bfc65a499d91122adc505499b91064a0a4cbc0150802004a4c9c2092281263610489ea92ff00342ac43bd877a25fa4c5cdbf0b62354a4c4c361002926163238a7284bf099412f4983874e447231ec63d1eca05ac79e4981873a0bec0ff813492ff) (ReplayFast.packedGroup 6 0xab22ffc5ff278206aa09ec13f027a39f23eed2b102b11de60d680fb0fb91dce352845d29ed128e00c805b0209037606e84a3138d1dbe44a8e8b02fa3a02309c61313591b3636687730ef21dbc4f8477393f21dcc4f4434f80ea10ec112405d80be017450f417f993a036c2fa889706be4f0409c800108321aec70c81ab02fe17f463241eb85ee42340f5834e8ffb2f440478d2e85a7235c5e84221a67a1ff411040cf85a6033a16fc0230209001600282de8d97038c365807305dd204664783a119d9040695c8100900f1d0c35087fa83d71ca40f581348ff71a0424a866e8fe3027437382f726651fb60b68f788fcb079c3fe826c8927124c7d84185a06a05b47a841818302380c73f81851c891f6668e93448f9b246c48f81ac8f971a0c35080dd29091f060ae8b068d571aac847471582ee05ec79d469b8d362c1a1d3c3a702de1c52384c70916291efe39583548d3705745a141cd8d3607323c9c4d50b311e0e39787828f2314fc292478f9f2a05cc80c453b8e6614ea35fd01b02ee432230cc6bf0f69072630c81c88f1b06ac41047838fb21f0239bcb73170a2da40098bc88d9b3b140d646c18bd22084471416b82d63fca35fc5d70ba60722355c16d1f611a6e0bc81751e71186e30d8ddc8ce327046194651926e24a2326d0b902f23e4a323c4e90a4a149c39388a4859b0b348d693a68c7f19944b946158c2a3d7214cc287053219ba183c4ed060e03da230c5250096118231bc6d70dba149a29ec53d1f3d18bea3d817b02ee3ce2311c62318b615d462f46238b0e15bc63a46218d9a208c0be89648a3b05dc80145198a3a146230cc16b02da3d0a30ac16b02da3cd21d3c3a720f118063388cae8bdf1cac08f92cd0ff50e9e0b68f9c842f0e9c10b4589981a2f7c2808bf280db01b45034585a1720f9c8584563a1aa1434827453d82e64072291c94528611456352928e89a31a0423b899909a112ce02c87ca892705cc8154471a94e1f321a5c34b011e2e4a21fc5690af635ea20dc711114e48ec39b441581ca1af21fac9590ac636da06ac5cb01a90f262bd857f1a090efe05b91a287631424287904a875305ac7e0432d8eea340216ec2dd02e205b47c342dda0da05ec7af4255a90e05c40bd8f60848b091431e425389fa05620adc4b5099a056a0b2c71b0e2237da0adc1590f92056ca32815882b7094c0b28159096a09546db8d65186616c4273949917a6056c196425584aa15bc3cf425585ba351460b83b104a90b7627387170d2644741d889c084ab09542728d6c84ab44743868db284a70564a3281650ee20b744e289cb0aea16c429e878f11860fd4129825485bb52640ac427d87521a5c505425598621be4249425388e215d439e86790926094c360886522b1094e24986bf117905960ac84b504a6245c9a889a1073e0f241e2809d293209546b28d931a6230cc6488bd308d6222434e899d0fca1fb46fc87f11076476c0b282090c4637ca12ad49913420f241cf93510d26095460b8d0f1ada2ea423585851112023c33d87ed1076123a12ac757119a1fac3ba8951185e22245e7425382b212d43b881fb05f21ce49a894632932094c1c9877b04fa0b7433c922f1a0a303c2c4846b0d3a0954444874d0fca1afc3c942dd973a2e34380858724f909f646087eb17a230c44448d2e84a734e46028b910c024f3c917415b8a4621a44444159896a1334020412f88f619fc8604041825e12d402081592626491ca8e82b704a622ec8b786d7073e21849a2856104fa0b7434a815b17d230e464b899d05e71a345bd42dd97ca30d46498697133a1a345bc427d996232945f38c370c2a0efa129d247056e5474989841f194e2fac61d8695117645bc36b839f10c232644ce81f98d1a2df20adc71b086216c4504864f10ca14cc4418bf1002231020acc041025e12d40ac8caf199232f41058cd30b6215bc8b388631096214467682dd0c5e106421882b7013a506c2ae8ca3244e338a0acc04102b21dd46624159896a04bc020827d02b60564179941b03f21e3c467886310a2212c4328845107215bc23885b309ca106c382841508e21a6488e839f0b661cec64f83ad10d631045f886a5096653f45c282b70cf6094a20dc68d0eea327c66f81651709105616e862f083210c417ac55d056d0bce3ba8caa84fb082c0eec775199d056e3ba8cb8808304bc25a8041083e4c4ca8e815b03ba0574923841f11761b5c430827d0a02306c6e587f91b3109f639f8bd718e2312412c869d0bde1a342358b6d0cf64d5444441dda48e05740ee415baa3a107c13e815d02b509f620f863e83bb301c6b38c5b0ff235d20adcd4b0a02314a020c12f096a1454105841528361864478815d28e650641c282a70e7e1d044df8d9d251a346c6e9871104ae11ac33d89350a021bf40ee8dcf0bde1a54a60851122164d3c42687e510fe0bcc17a82dd04fa27ac20d815b008110561058415131610fc323894d0ade13944c1443f8eea350a20ac20b0e2e18dc20a84e3087e15bc4c1443f8d1a1a641c283a70eae233446588110c9a10fc5b78775176510fea0d87751a2d105634c941b070a0e9c3ab88cd119620440ae864d0c422dbc67c41dd83ba10fc20a84088c8f1c340ae8d988a2b082c28a864702ba307a323c15d18222ffc1c283a70d321d5c46688cb10221934a0d868d17f2))) (q (q (ReplayFast.packedGroup 6 0x1b1a2fec0010c150d1e00083468bf700043c2445d800211722fcc00124390c6600083188bef0004a1442bb80020aea040c001010112e600084b88beb00049ef434180020d022f8c00126bd177600093308bb7000499745d780024cd2289c00126210ac600082b089a70004359435780020d5a258c001115d03be00080ee8953000433744a580021bd2242c77b1021120e10d848c88b719e433b8b8c88a74574247444b883222b221ac4b11685047608e846088530f3ca5c440b82ba33b21cac6f90e0236421c5c77b15410d8e3ba8a7886bf1c3438c8a52855f0e74157435d9bea10c46d94325926a374a0d1c08f0a25009e010802708fe0fc20b1c16303450c563bd8a8484ef1b4c00c424f925608ee1c58de2845f2f441ca8dfa841f14cc34480f9039107de51a81f38eea1dc45ad41bf8eea1dc46178d2d1b6635846fa83b308d61d7c0538431037d077e0e4873307790766341825b05ca1f4c18a41a39b6e16d46ea419b967616cc5a241999a76170458d419782ba32aa0c7c3ab064906160ab86b68307172c0ad418183022a942da8ab0830316ec2e08a9a82ff1b9437983db07ba0b241aa41638b7646c209eca690772294a09dc13b293606640cb8fc882773fbc84841398f06072207dc04d0f6903ce2e1920e81b706444b4403d807a1bb2056c6ed12da062c0cd818481273d5c0b6903c81230554676408d8e1a1c5c55040778b86350a02ec05d034e01740c781a31fa9017602e8191120901760c7908280af37eca518d92809b4fa4026819480a3170c2e08a80809b049ca6781288093172c3cb404381e6093a01ec19112d900de08f8912801304c400440338dca0762017c65903ed006638d8b04801716c4327400984620d8a001c5bf0db10006000800b0966000a000c0090002002c03b40018032000400580030cba195435e8463282210ca000c00b000600bc01981f500123c5c0008e5509f63c8c20c84a90cba17d42fd85f125921cbc61e8d86806705fc001402f8016000c00c81f5001200cc70f8f170002395427d8f23005e1cbc5cd403380123c5c0008e5509f6000c960802fa78217dc2fa80091e461de4371865d0ec6249200cc0090d7609dc76484011db5002e26a80090db64d1437188bb109e036a001c0030032002a001c009003201dc0048e89000600bc00c854327ba498c283803308c601d2019c001001236e47918453006617dc2fd812b029a054c0a38e551db639c4073823d03e60cac19982251d6900be00480190bee17d401785dd0ef100be0178009003220bc74885db014900be0048019000217dc2fc8037090a134c26486bb04ee0d7422085dd027a00bc0d680fb1afe34d401e840b00ae10c400180911d0d00f678787331da900de004801904ee04e42ee81ad1246002478b87331db5006637186ef006e00644e48a28803301740258047001200042fa86db0f16010c26a803d104e1f3c00c858308424d144ed40198032005c2fa84a5132a18a44c740438f1601740258049008e00242fb8f231d6a3c444058612807b012c023805d0f16209c3e780490bee25ac4b3803d0a664b7a01bc009027200dc26a86650dde002402840378cba00dc371876301b6002400080330caa17dc2fd8e891e3e000c3ae84cd1df6058c78880430896023479186bd009a224476d8eb5101204ec3988632807b17d42fb8cfc806f17a4004c6e30dde002402f8037007a178c4e4930e807b00f401b84b3001100f601e80090f16012c0238591102d00f601e80090dc619743b186cc807b179401bc009006e002e02e804b0092011c37186ef0bea17dc4e48545001626c44d289a9135a18a49dd8800806f002402c801710d64f042c884a322661f5c01e4009806e0024371865d0caa1b6c3b189e4806f00dc049800903be00dc0498313193a06040568009270606b432e86e30ec6036c00084190bea083c117835e83031aec01bc037012502b604980090dc61bbc2a193b308b64ec429640938302024c9e084290de200240568a270269060632e86550d7a02b4004817fa8223082056c6550db605fc3a9818302fe00240c0865d0dc61d8c05680da845f175c70c420f8cba1b8c3b180db000217d47928ea30bfa0d7a0bfcde500121b8c32e876302fe0024052865d0dc6083a0c1c0090bfd024e004865d0dc61d8c44b404d81c6118c2414037801207d46f2402f845e3a9c11d8ea88013002432a84d50db61d4c4344009806e1ba435d85e10bca172c64e8313027a4e0c9d886bb000200cc2fb8009270a339c0498635005e002c8f28dad29c64b7a01bc6550db600dc3a984d50dc61bbc3788cd4806f1ba435d84cd0bc2508432e86e30ec61794435858d006e4e0c3cc8d54806f17942f086e9099a058c26a818310d64f04a1084db01c6093401b800b0fae10d40268a8a90d71354434c6650dde157c2cc46e98bca379221ac24d0dc61bbc37886e90db64b5c9638434909f00042fa87710eea34b46f784211b1d0e2e3ba8771158d03a61c580e8902f002c413420f8ec6083a404c809047a08cc75448099dc608c475c403d800217d4404402f807a00bc40b422f846208bc75d483b94ca0e1c55e45db9e46176c78e45dd8bba3a1c2ec8e888bbb17744a74827800217d44af8987084226a2404c8ed11ca1084470413d827a2024743403d808600f471d48238496) (ReplayFast.packedGroup 6 0x12a2107c1bb276209120fcc15d197905fe000858d02fe07cc10f81f914c22a345568501288a292a0fcc21f000207cc2c6859103f232640aa8b1083f3087c00087410b2205fc0f9822726b216342b081f9164e2cc45a18435041e226c4268adf0fd61a344448ace83f30554000817f03e616343a08591044e087c1119359197e071466785331ece023c0fc42238b1a0554659421f83e600042c8821f0446087c0bf81f3045e5114423422f82be087c0bf81f326b2297452f85b50c06218c4288a690a66421c93d8a4303160674058889b23a63f4210fc0010e8216440bf81f3044e05749ac8561045e055c57e8b07041e212442f8a09043d08ee3468b84845f055c57d42278d1250e2111ca0102be29620eed247153d05fe000858d03e605fc0ee81f183e22ac20eec00103e605fc0ee81df94261dd450741dd82be29b40d1c77514d105fe2c681a303ba2d1c2c6817e83bb16340d181df02aa07720efc88119a5068e2c8858d0ac2055c0c2868d0346057457b41a382ba088c0d1886525ca087a0d1c67f013a1d4c566874110721fac0d18889083224fc56d86110d4a0c6c1888b070c26077a111c15d15f5087e2668af883e74ac400041f18eea2ab20b5c70502d506fe3ba8a9482ff1dd45a1416b8e52087a09bc15d197103ee0ab87c081771a345d94011981e2fd42808be08003172c000924700224c4ca8e87c926b213340ac80fb026e2b0c52a80bb154504de3bd81179582294c5348a850ff22a8207dca3f0ef628f205dca870ff229aa00cc38729b5004600080110032201445d872522de0f5c1cf86e5099a491c26d9359088a135426e87430ac2013407d8a3b024e04a40378023003a088c05d85990abe19b416886bb05ca0e4408b813700ed045e5638a5314d2536c54a40fb832a485c22e839d072203ea056ca61135e296a03bca450dbe296a00cc0110002491c8bd92ab10aa28ac9ac84cd23a602b408392db100a006403b877b154501de08b86bb00ee242a08bd0c300ef16fc03b40199582294c54a8aa1150a1a54106843109c616fc00c40ad832a201203bc315150d015e5508a491516140452f404d87162a8a008c001248e1d0c2b084cd0f26162c2818027088e004426e86a1117645bc30586e50e4a0f5c2af866d242e013436c87df0d9203ec0488076809b4ec40938129055e01bc01182e504460b42008c027248e140c3a1917b255611f426b84670702137426d86a11176109c30586d70dca157c32c8481009a05ac0088057022e02b20b5cb390ef62cea08bc06f044e111c03b8103063607c2056c48d26c202b45878b3915d22cdc56e8b2510ea2cd2056d499015a1dec0084077839201dc3da401195c22d5c58f8b2b162a2d6c57892ad105a0042026c503248e1b6408393b1024e015c026806f044e185408b85bf18d236b41068c14822f31546ae820d180103ee4cf83b10ac503ce5848b5b165a140457940ad962e2b8c5ac8b2115e62b5c34e8576812307641ce40778a1614240b582b880af21cc51d81de8003000449584d500ae172c0ad859909ba136c013910d096e191c24093b1022a13841d787a50519015e127805703e601dc2a7800100ae133420784e909ba157c36c863f27621ed42e1869280ef015c000856109aa16643a284cd03e6254426e877501e6363c6d98d6100ee07141d9869908d61a943ab860b119a3dac41c8845011e0cdc2578bcf1bde4a141ae407781e634b46d98d61185e1c5c235807680af00042a78dd500ae052c5af81c51bf6162c698856102c232441d58361013a0be436a8df9099a52646b281ab17a611ac33d838f22b6023c419883d1c0a3d847b18511103e0c4420382711eb5015e0008b5f1b6e015c0e290910b7e5292000c24f0ee2000404884d5099a15842cc93ef072602b449682a30c0219dc95688c11072456ca11833705a610649218df119c6264464240ada2d611a4a4c877b015a5172048c24f0ee2000426a81170b32024401380fa812324e43bd8090822f13542668393072a1584a4c845b0e9a230441c877b1a5e358c8ad8bd081f713a426684db0e5628cc2938441022e120a056cd2f0cee08bc3fe8453255900062e5800102b608ea000c001047501de1e0867480031b8c26a84cd09ba03ec0fb86e900021db403b40018e8a00043da86ed015900063a2863f2872000434186c70d221a7c0df40ad8f6a4ec436c8195015a474c1e1817e8dd31dec37446eda7620d1c05646e99ac61ba404881c5254e474c8b88c3081f71dc407d40778b8201da07dc4d5099a1bb40fb86ef038a0e4c83e831301f51bb60fb86ed0ddf1dec37446ed92161aec8618db516ba323c084804c8dd336d42df8d628dc7153c3b881fa833302d40cc46dba3a60b2c2f546d98abe024e90b8194809b013407d94570125153e2a787928da716ec366c5b7164103760ab815d1611000600080dc8d8f00043b946b780021fea359c001100d1a2600087ca8cf300043f845198002146214cc0010531027e000809e836f00040db42638002098a337c00112851996000895a8cbb00044aa4655800223d2327c001106118d600093ea8c670004a4246298002215a309c00129ed0a5600082948bd700042f5411980020462142c001050911d6000847482230004088427f800209fa191c001064502ce00080b28c1700044e345ff8002)) (q (ReplayFast.packedGroup 6 0x266c7754015a37e00543bf8252802b496419282f309fa4c4c35687690ec61b9c03b91bf09921d0c1b08a2b073e0054515838101060bc413f9231107609d41c38ac284ff1a0c9c0931b015a496c9fe8205099a4c9c25a86bd104209fc23d8596802b1dec561801514d50bce3468076814b1f0c1c9838519d501de26482f3262601dc1c0951680ef01dc8df83250d5a13349238769079a0adc052804f809e29a2052c1590efe2e1464f84f317e101de03b832524b20dac45b8721014a43f439b918d102a1fac1a894a917f6004c69340a5a37e13343bf825301490bce8df82f309fa01dc1929313248e0cdc96a835d0efa30bc0098df486bb491c192825306a328ac0098ac0866f1dec192807705e64c4c9238361066e1dfc1298ac3002628aa19bc38707062dac1da8bca85e70bcc3bd82f3237e13f43be825314d10bce27e8ca1170e0c9427e924726260adc5f986970aee29aa03bd3e509fa0c941ea83fb05e601dc19b877b16d2265c9238bc8866f1dec5c243298ef62e9a03bc2f307aa0b6c03b877b237e305203bc2db05e60fec1ea839f09fa0c9403b877b17e101de3bd8bfb233e01da179c3d505e613f492c832905b61624617432987f60f5417984fd064a2e1c5b58bcf06c200549238bca85e70c943569517099a491c3b491bf26260e041e684b520860ca419b82f3182205745f442f385b62e9c179898917490cde19b82db06a205743bf8b8486a32df45d8898917650cde19b877f18350cde273859d066e05745f1433782ba1e6c5b0432994560b6c50b8a2313122882192c4c9099a22ec19286d7268a410c2c9432591761c8c192925909fa32343bf815914a90c963be877b24b222ec391825314a50c5604e848709490bd619393fc85a719244b042d18ab61564330910285971a842fd42c78eee30a215cc08100710ace827818b20f904ce0ca93b102650abe39185dc841f083c290926084e3189c4e841b78d6a06da130c66727ae2ac42dc8a8884bb0c3c252424580fe125c22e806082b70564580815a845f06ec0dc936d058e0b2c1ab4223a86a146c252421f8a96208210dc7711a05085e2e585e30a4a08560ac92b102b5083e2ee87a083f300042f441018202224a0f9c5dd025107c657f818e837f0e8c1598906831f30a46c2818f196a51241cc9516831f50fc6c1809d035a30a46c2868d230a2e5c1c0825711764d643928d69096a317459482f1231a04244098803031d068e0de81b9023e0f620bfc17f02b506660cc8d0f0346172c53887dd0332343c5388b0f2562055464b40c18332343c06092b1192d03060d181991a1e107c68380c102be2c3a0d1cd0d0efe34220ccc77b1a1903062e587c902b229c204cd251013203020cbc149084506365188390830b02342534025804a0852046d31f011905fe2ea8158811b085c046413d84c20972099cfbf032206347e140ff8652131c9f940e78266039c44984f901fd04e60dc81bb07aa02f209bc88114da061466940e58f4a0bba00cc3a1003102ee2f08000816b2c8c0cc8b23016a16cc2dd8b18815b0274a27408f9aea359c62d8d33134e32ca046cbe107422fd203bc77b1815002e3bd8d00800300042c6817f00160044989951d248e01dc4558a4b15564d648b784cd15360f3454187f914c101de2e5808e8023002c000858d03e205fc00084cd0cfe002c2c8858d0e82172c958815909ba136c00882f7023e1cac21485251996086c0dc848d01860d9c8db40118d1a50e433f8a310e820c943ca801101ca1dd434c873b199e345c63980bb1b8a11aca1e867b04ae18c2008c32507b2083a005c17f0002004400593132a3a491c455935922de13341e68057011a02b403b8116815b29fc52387f91525023652e8a69056e296c29984f480ef1404299807709ea2942005c01102fe00042c8858d0e8215840f9867f099a023426d81390015026604384a880171584000858d0b2205fc00881f3001606fc04681a309b6137427284cd0cfe1d041af8363120216dc88e813d07720eec30288ab01ca293a046c00b037e133409b8099011a1394266898311fd026604c8a5914be29a4a6585330dfa29948a380ad08320bd2005c4cd0e7a29b453e8a991512249c564800b113a047c21486dd09d614944558977283e096434e855d157e17b4339849080171bf45448aa511921c449138533157e451c0058705083210c42ae8ac4826f1334322401182fe00042e58011011f023c9ac8158811f0e644f7401182fe07cc2e58159002200042c887410ac219fc26d84cd011e04dc09cc11f0e5610a410f4137826e13943ba8c4d075a33ca09bcc951a022644623408f82ba328a008c17f000216443a085cb03e6056409b867f0d1a137426d84cd0022047c39584290a4a332c34f821b03720bbc03080870d7a021426940118d1a50e433f846f0e821584008820f07b20394047883310be4b943ba819681cb1a940fc811505d21052008c4e528720b4c300867b22b620dc41e886f10961fbc0ae840b111200440728ad119c503960fc81152762039409c41f98d4a06ec29281b9222a0b1c35e8a370826134a047c08f0ce619ec1a8408f8912123c210808f06a104de0bf81f30b96056400085910e8219fc346943909b613340fc8429125a1dd409b41f983f2083c1ec811f0e56087e29281b91996018434f8087010a) (ReplayFast.packedGroup 6 0x6847e3416983e2073c0ef409785b2096c34782a1053a025c101804281830b1c18240a78b8616fc552405782d204242df843104ed01360758642802701344ab8aa514be029c51580131502255c55280b100ad029e4ab8aa51136015a009c6a10cfe1a3450d8a3105b6029c1a295131492004c0ee40a7814e057c0608687153500462f28010814b4e9c9fb81b880074c4c11d800304f60cf4052889b18860d8458481090a0e071495f82f511761b94a4990470b7e32b42ab85e3189632ea0e2cb091886141c1b0877f19b207e4930833f038a29aa19fcc430212141c81887e127f90cf611d833d0629020e33f8082867b0cf405d85e5067b1abca8a9344847708ec655931320860cf211dc395067e06b40018ceb14d220d48c1823a872b0cfc0d6827b1082228c383433f800633ac989841f067b0eac667400384f6141c3578749014a1dec19e8cab08d64c4c3b18b070e4216fc15b84050d2a000c2948852800709ec3bd8749014a0cf435787630e420adc6559313160e226c620800319710cf619b880f0413179405d40a5814a0e8c98983950ef60296052827b0a0e226c3578c4119d6333c655871f0ae2139c2d88a0910c6200c4289313160e042428b842f080a1c843b28625073e082419f833d0d860fdc8a140a58742333c05283ab81f629a21d0c3a107471dec66843a1814a1dec1cac0dd14d509ee912827a85eb1dfc66c427b998a09ec3bf8cc084f709ec9128cc7244a107c65f931315fa055c52f427ba44a09ea158c2b105e90e1631393ec86af0a1c1ab41338ea21ac407c813286c70dac05f8ae485a707c4169895c82e31b3c0b8851c86bb053c89b947501a64ea48a0432d80b6086a12cc365040614e210dc72b0cb9020e06b862880170964350821b17ee0cb467f800b192a0e8c1ae8b8b288a311c04183611a010d760058c9504b2086c5fb832d19fe0b6c1c18013288a311a005d2b10015086e1ae821b1a0a5444005c00b1a05086e1ae92b104350d7664a825914de4c4c0aa8b0c865b491c12cc32d1a0906fe24c805a811f023c1b18d78811f023c6bb40a788d6029c34e82590e7e0b6c33d929f037e1fcc368910a811f2a341ae83511966023c0aa8b2686c71dec6bb435f81562fba1aec7751af50d466bb8351013a46146bb877b073235e21a8c77b1af1023e17993130d42544c9ac916f248e0f3404742198d3e18ec10c926c869f198c32d80d70961077e1a281de8693012c2894345900a1a843b187252562211a18ac77f03e1001e003831483f3001c0fc413d800e04f2008c0070021000600380008177001c05d4027800e009a055c00701550c96003834e8603001c26b42eb800e13fa174c00705d10b8600382ea85b3001c1704217800e0d220d4c0070351003e003800e8403001c26141c9800e0c02081c007096d026e003848c80eb001c9e9405f800e11f202dc007086d016600384328097001c1fc4047800e0fc2022c007211100a600380288087001c03a401b8d021a843a1801b09aa010c8b7935906e212a424a85430081010e26a87c903b5006e00d935922de001c35084d509921a0435e846509b20be41bb929d013a1d0c1e6804323a6011489a9315008e012c128925b0f624c9c21281f1104225d4359404b800e119417c8279055a092c30389470c82490c20b8103040200a4332826b08f1011e17a843904f1011637288ba8037001c17c83770d424a74a4c801a808320840f8401ba94e51fc1568247128d005e7ab819d1e5d001e00382d9002d001e02580070036172c9ac8045099a45bc02080170e92011c0ca835c8097001c00d85cb26b213348b7832500830f34020401b866e005e0228047002e012c259801a8097016400b8045008e012c0ca89188097012c2e5801700be001a02cc04b0b96005c003805b00b2075c02fc15926b20d42025c01700b6016402581d70f920d42025c017008a011c00dc3450372246200bc017000e4ac410b805900b6075c0228047032a240c0ae890c802f001c10b805900b6075c33f801706be0d8c251863f018d005e2c6804b000e128c00b80590b1e026c2c6821700b6075c2a281c9003607c2025c05b0096011c02f854d0a49085e04e9345008a011c0dc800700b601640258047042e07821b1c58d21810d7e02c805f0d0e533426f435d92321dec48a42d98e921dc416c435193d21dd44fc43378ef61df40d642d993e21dec4fc420b8b06063a00dc01b132a14d44c3401b8c9214c44d8400785b223e402d8059066e078410588e906a248f4476804b002e006c022804700be2394251842b0e060d7404d88e108de10842b5935b21e241548138fab1fda001c876435d866e016402d84d503c10d4619b805900b647b219bc33705b21cb447c4337866e0d441ae83d30f510d7616c88f906ba0e6c46a435d91b60d441ae88df066e47ac40a87f70f521a9c1ea88f304fa28aa1aec2d9073223e21a8c8d3068b01140238194866f45bc3d4432580b20f8a16cc77b11ed0abe1a28a3b246e0abc1ed427f8b3e456213ac7711dbd09c62e185b91ba9094e83b818b0f5d029603b83d5077d020e17883b504e249aa00ad31305e613f41928015014a020c5158ac1132e29a2041c6ad064a01dc17984fd2626005405291bf04a6020c3be8c2e8107020c3be8df48107020c3be8cea8107004c29782d9102a)))) (q (q (q (ReplayFast.packedGroup 6 0x4ec4003817f0b9601cc022879d12e101ce9d3829d1a320a4c33c8147104101162e5829d028a4c6c10f400780424e9c020802d053a00c4a4b8d1900fe047c08a811b000e01cc02286f3015a016a039c7230d8101160108041005a00c49d3829d051e027425283090425001e9f4807f0a364d9c2908007093e105a01bc021005a4e9c020829d00620a3c0b88313042500b601093a7008200c49f494510376011405b80371dfa439c039817f0b9600b4357835680e7314484e8efd274e01fc9f4950900e6021c98682450a49021e283828f216608d482880eb21ce3bf477c81c3292e3464908809d03120e04137808b03a6021c04b84a50e161c9c05680bd01f20c4c0c390bb0f8a1f1c09888c5021a1ee43ed887d03fa07a430f836f1142154c48b40bd8526408c9b28893214e1ee43ed92ca815b008c24c8105047e0da414940978a0e3bf4198805b2046078c44992f910f901cea29832c806f011405b8031037600849f49451274e0104a4b8d19051e0a1c03f80d100e6172c0e9817f010e00dc04b80ad07d214fc230821d03a60a82056c09d09320b3c02d865f0949025e395836904860b3201bc02101a201fc01881bb00824e9c1478d19292e4fa4a288045016e01cc2e5817f2a1200dc04b84850eba0bd204bd1bb02c1021e37386f30bce149a039d30d03c24c5c0a4829313021b9ca138461005a0bd2022c031037600849d38041292e34649f480d126da011426381e1262e50440a4829303d61b9c8e5808c808b00c401093a700820a1c9f48efd0bed010601093a70062493c02085db11621d0c3a28efd1dde04dc1d987de8083010401093a70062493c0438045012e01cc3a1808d1df9025e0108087008a1a8c9b64073a7d24db423993a701a2131c0f0931702920a5a022c6a500424fa4a2893a71a320104018924f01a20a7402287431dfa3bbc79080bd06da1e040e987872649011614e93a727d21a3c022825b1a320274068834905fa030c0a480ef03c2025c2e5807302fe1c9c11280ad05160b3a061c2fd04f203dc98b84ed030502f60f080970b9611643c8817e810f00c446e93b10375011692582bf09310106020829d08ad01060188021274e01042ed93b527921dbc1ae8352808300849d3803100fe03440dd804103c24c5c0cb404184b20bdc2e582eb02fe1cac29f852708c21bac337403180424e9c9f4868f00fe034402081b3036a52640188087017a4db41ec80c304b2237426284bd050a011429c40c3a7d24e9c3478654817b008402081b327d206d404380b7045d021e010804103664e9c3b788fb1d160a3c1898ecb07fe3b72020c5db116200fe3a387430e8a04dc3b8887701b900c62648138804303fc0d48621062606a40188021008100c601080ff029a118c2a640218352095404383450cb2196c26681a901fe188418d8335046e04b40da8319026203ac01f830f013a06242e5893302fe035c283810d0f721edc3f181e5017a042c010801f067a17c406580310a32186c22c86ab255e4f1ca0790f2810f172c0d482551266188409680ff099a0e540c481b506360c6419a803f01d604c406b817f0a0e04343dc87e303ca02f40108087010a042c19e80c30be2032c018c23700621edc8bf84d509a609dc2019084821704c4199810b0f724dac2f882dc83cb0a9c16481e506790e560d48255068b13340d4812d0faa25f219fc0610a490cae25e85eb069e12e20d4c12d01fe034c0a481b303ad05b637086eb0a4d04b609680ff1f4605b484093b120a205e48648313217606a41958333214e03fc0a4834505be1c3a0d4c12d01fe3e8c0b69081276241440bc90c9062642ec18d909d046e03ac19f818926d21ccc39890e321d206a41a2c40121650cfe07f8fa302da299c840433d8fda419a096c12d01fe18841f5831304a90cd6831816d1ee10c667aa816d207504b607f80d3029204b40d7809d03c2172c0bf8a41067a1d7419a82ff13f61cac18983190eaa1e0477743358292027418281af066a008c995433d9f6e05e486b831307d6431219ac3eb07ca0fbc19a8313208a42b438787bd18ee323c0ae877b188a17546484335a17251fc85843318dca17d2182c7450ab21b942eb411982323d5217ad0b707ce4312096ca6701fd04660bc904c81bb03745a240ff818e034c14e8119065604b407f81b3125e0cc419a862f029e0a8416ccf7902e6403207fc685018e034c0eb81510926076c2e591370c5e04ac14e812d01d60684285810d0f76217429d844d08a2239c8fe811327e603fc31b8861248e07da096cff702e63d5208cc0c701a60bd449781b32732075c89b81db02a218bc2e584930e660b640b98f5502323eb4a1b91d10259046606380d305ea24bc16c81731c4220ac0d991370c5e502c08c42d9818e034c17a892f0366075c09593991fee03ac16c810b034240b216ccf4502f214f406380d305ea24bc9cc8ff71cae06cc89b862f03ae0544249873303b6172ca0587bb10ba04b4473811985b24b1c08c87d485eb031c0698305067a07841f583ef202e0bd4808433d867a031a182c0c7060a0cf60a783eb0c5d0c160b980c701a607841f583ef0c5e3e1c17ac24d01350b66200901085434c6c1f4429d81a606bc6dd427ba81651f4245427788be109a123c14900850166123805884774c0424d41dda04a067c7fc41c5834a) (ReplayFast.packedGroup 6 0x2840f8818701821a3423d87410cfe1a8c26784a9003e02840f8818708f61d0488692ed004e040c2a186e509e2285402381e704da02fc2ff81ef01964ec418983550a55011e04286c508b222a200fc47b0cfe1d0435184a90d1a04bc267858f014210f402385430df64bb408186e51936018400f8085032e50449959317040d065e050854303e206e49d880ca80c31bec05081f104da02fc0f7862501960184475418785e646fc3568741004e45bc04192470712132c22140bf81424cac98b87e480e701cc05f418381420b1a037c26900de0dfa08dc11b2655025e174809682ff23446f74163814203040f840a18412357c00887d080870284021416183aa0bac050c23f01410096082831b004902d60c480b482ab05a40e581f082a751746c787751b25053e0a782711a9a1b4c6b2414f968a1b345af413f8dca464209bd17b0006327a096c68d17a104ae10480f0823b323c3b88c8c822706e488a85f8822306840d28fca82030be446340ed9fc606748234081a7ee4b0400f925f0101039e0ca80e681d7146c10d40e78372077a067c0ed019d038e04e825c81c30c8c00640cf84461ffa065c78d0c31002e2bf857b0015011e354847b04c60ae4023403984c600e402340978432033a038c5a70be5019e0338fa302f24322033c17b02fa3e62007c00f00ce0be48b6927300e22fbc232800f01c20d7c46380cb0559003e9588097001e038c000889681c717a4438406781c244dc03382c48197092c1234097812e006c04e9185001e07e40f8859b1041025e45d872505f227bc03388c680e30be4071807104bd022e088852480df09ac014400f85f201bc13c8153054a0924007406f829a003c17c814d011601bc5f78251104501be0a6846300de4d642a4406f80de025c17c837b267201ac0a6808b08c60f7c02983fc8143014c3df409785f201bc929837706f1022e038821680df499c1e2806f08c60be49d9805480df0be41e28055099a179ca2c8747016601bc9394071849a147a037c26b28560b8c07681b880ab09e4152824927f9014e1b283670085013613384a8805f138c45184310a62210a004c0090bca00bc0a7814904f20c34379800c805f00242f28053001204b40a1814900de00bc7a68f371f12142c08084fb1f06127497d80270b2500be0378143005e1aec7ac872f009a06b2017c06f029e1aec0178f970e6606b42e98fba805f00bc075805500de04b404b873506664da2017c62700de028439a802f035a022c2e98f7a805f00240388281019617c401784730d1a166a065c7410e86225a050c06f012f053c39780cb0359022e0ed814300d2022a02ac0530286053c03480551efe076c35d8f97047208cc7b78f750512022e433833b038101560298143047a01547a686bb1eb1015611b8231047a01540378053025a01a404586bb1efa3dcc144886707d63e9a045c0eb0e66022c2a385d31f11022e2858f8880df002402981511f0a38740a78f9100d201bc03886bb011600bc0db83eb1f41022e0a8814f1f22014c7c286bb1f6a0024398823d025a050c4e68f5301d63e441cd809726d211c47d082bd12a5014e0a7815100a600242f2808b08020282065c5d31f2902860a4814f1e72002409680710142040427d8f8f093a25142c9924925d902860a7850b1f29022e0a7814308023d3a029c4011f2101362e98f56801300240e9804d00a607c42e98fb680a700240e981f10bb2013600481d302a23ec40f885cf1f650026096814900121a140ef4009825a05240a880e702260134004803b8ba607c2004c0a11e5a053c7c9812d01d6142c01d87bb10ba1edc3d387b9101a04ac2e58733011624ec029845108aa3eb49ec8fab1f720024255840d27ce3de2026c12d022603ac285803b0f76206c3d987ad029e05240a885510b9a4b742e385c51e721d6c255804d026e51440654113825a050c0a48112814304b40a181490142044e08e81de814304b40a481510142039e7d88f4302ee077a050c151029204b407392170ab602840a1814f0226149425d92bd244a077c065808702ee04da089c12d02a20524073850b242e156c0508b310aa2021c0ef40e79f6e1a147d98f4701ce141c28681131f5d04de3998f38825b050c09b81890286053c037813f1e9e3c9c7ab81a71ea204e4096413f8342067c09f4139a3b204e4963413f8312053c0378f951e5e3e940aa92c7027d05567128139027f10047c4413985821a0c2fe4137833a06947ab412d88023d32026cf430e660134228844d1e7e4fcc7a0411d9eaa05dc79840ad815a07ec6ea410d834e0712085c97908021e3a05fc0bf06c62c2a07fc79f02c103ee0b1819b16bd03de13a831c81df0b8477540dd803a008c395811c816b02d4266841081af00c49fb88dc81a301dc0ef4015916e1c8400a40cd8b160ad2065cb5d0a0a2d0a061c77f022d02f605e80c91f0102f67ed80cd1e5501360d0804c816f1d0c11340ad8ee2103a04bc19f0f11022e09f853a810f001c446407f8dba0cc2039c3b3121101169ac84b4808319ac1a740118bc2004201fc64f0c6500de14c8296805f198401740318e2a14f2016c69b01f6055466740218e8200fa003c021274e00c4020828f000e176c77e83ef1d95001e01093a700820a3c016829d006e001c74583ed1d95001e010802d274e01040189497013a)) (q (ReplayFast.packedGroup 6 0x290427084db012e046c9d88207125e00cc11d8064823706c4520811f011a046c17c94ed0ba21e945f7401f803e172c055d3590055007e0bf903b015606b49ac81d30a4a18dc04d84d5006603dc9f990550842007c33e9360815705fc81d905b0e661cbc82280ab20c105fe82d81c30bbe17a40d693590641036e06d82b2803f007c0bf40e1803e038208ec01f023903fe00f80fe829f007c0a740fb803e03ea07bc01f01ed084600f82708123007c0484207803e093a0fec01f122d07de00f865083df007c26841ed803e188a0f5c01f0ce107a600f885a83cf007c1fa41e5803e26020f1c01f12fd073e00f85368397007c49141c9803e15e20e2c01f0f4506de00f8292836b007c41441b3803e0e4203dc01f00f506a600f8c128337007c2b24197803e481a0c9c01f0981063600f91fa8317007c1ce4187803e31aa0c1c01f182d05ae00f8b2082d3007c5714165803e2bca0b1c01f158d054e00f8bce8277007c6964137803e3582097c01f1b6504b600f8cea824f007c5574125803e2892089c01f14a9040e00f8aa281fb007c53540f9803e2a5a079c01f158503a600f8a8681ab007c2ca40d1803e379a066c01f1595032e00f8c908187007c5ac40c1803e37d205fc01f191902de00f8c2e815b007c6d740a7803e33ba050c01f1ba9021600f859a8107007c58b407d803e2ea203bc01f15ad01ce00f859680e321ec0c8818b1ead0196032807121ba13e480f407189f613dc811406592c6438a028c051014e2a2200cc01f0b31000e001806500e204da001c0030b0e15b4556400380e600648bd800309aa327a039d3591b3201cc8bd8cc480e74d64989815f167101c698982f126b21a843a1870100ca22ec385872122de0e7c03880e900e619dc03b8ba71b5a0e1c23682e508ba309476b8627242e21fc32589930c2d01de038801880e700640cc40718ac20b42035c01f288a07da032c0cd0595018600f87cc80bf007c0fb404da6b2135402f804d0ef62c1c59c8b2b162a0e1c38085830cee1d3400c88b915e202c444d8b1f03da2b8202fc04d009f007ca2280f2809b007c95584d526b201345ad8b2d16762c5c5798361099a2c8400f85330dfa4aac57986a1248e45ec5ac8ae310ea106c1c28b54809b1dec02684cd163d013626a8b150cee4aac578873908d6491c8bd8b5715c2223ca4c8ad480933f4c03293b10751011e00f80ac806b007c26a80348073007c5ba877b16e500ce00f8152805f007c06a81930ace2a8a016c01f005a379c2d48db6805b007c2d785c11b4500ae00f8896801b007c0064025803e1df449e401f809a060c015801f25620094676815d1ba50096050867f25621a343a086a126b222ec8b786e70e4a0094016807707aa529c238947f111604d44398112804b00ac050867f013a1d4c45d872526b24ac43e881ad005e1a3400f81ab005a01dc01280332a1a07d40854025804a352c2ce8d42805b00ac00f802c8067073c4858f6b20de0c4438e402fa56200ac346801f176605745c2402b809a00ac55080a1006607c2015c01f007202840f8877f008e139c05081f1005603043468a2307060dac05081f10d421f648808561005e057c06840478142013c0158b00808b0cac36d402b803e00ac01cc04d155900ae0b192b10d1a19fc0c6802b00ee0f4c3e8856109ce02840f8868d0efe00be5348a5314462a1412b918d103209fa015d2b1014207c40ef815f00f900962d2859f1b31007e0c1802b0142007c022801f008e028466d80a1003e00ac1b584b5029624c40d6401f804a00e49588927004a00e400f868714fa2a64544814b154a01c43068abf02d62b140b2802e807300ac16a801f2626491ca8e8a2b26b2030a012c03900c21a34343802b003e028433f86a1262600943658210804b028400f924726b22514216867f013a46142328bbf00d6190401280ca8073073c00f80a1007209bc1c7804916fe052c1e48047054618048c1883d0f8e4b1407c80f10a46032c9ee860e8093007c11680a10092150c0e7806100be4242030c0a10d0e007c291405f8efe16946da40398efe04b2019d359018100ae01c801f01421d04343868d2562076c0f8815500561a849ac80b7117645bc04185430e4a25140938f2902760d2c169402b807202841638033003e017c0a5860107b616b4015405f8a8612fc0249090807300e4050874103b60554026867f0d421a349ac81250a861a1c30987091ecd01360508314807302840f881830efe2d72019c033001e02840ed803303e2545c3ac839f003e00e403985150296150c02684bf076601243f4404d8142150c0ed8169024a424483c85ab129100ce019839f073245bc01c4033873e007c3a080610dba1b9410080330cc2017c880807280670e7c030820109d200cc27784f10dca1d042ad874f0ece01cc10e86a5009a00a2030c39f00c24c2c1cc807280c3028444d92a700c2052c0ed8169014207c400f8543024a42443bf85ab16b9018600f80a10e8210240a581db004e07c422384bf0766072c84583a5195e0adc2188cc880bf19b4330848108fe17240e480fd09e2129201cc303089e0ecc4a0401f814204bc888854303e21cb43a7801f03b6061c2c7847b0e8200e435184a88073017c978803907ba01cc030403988f600e2030c62b2106177c872401f803e011e1cc8300803f) (ReplayFast.packedGroup 6 0x64a05947d00420134027801701b2048403a9137008a03b40bb804908ea015c827809f00a21004065405788ea03640ce8fe7013e10047ef805185860a3ca53404f80820064a058021009a05cc022814928ea032c04e840101da0c5c189830b068e4b82022cfc3033a3fe2020c019281600842ed8a67014604e408580358052081a019c2090032034c0518a670042176c0068859006600ec01480070c5e07b41b0803480670064069885903ae054414e804d26b2149425d8032807700640698859009a00ec003804d01f602d42ba80a080770604a668050805302b400140278b0e15d4047402180421d1c0014019809a003401384d50e8a064c00c88fc804f00340fc804d004e01740ca8147013a017c107834d0c69009e0068027276200f401d804500520c8c10d812b00820edc02786b70031013e0268027276200ec0148045001a02cc3738323043600f402b804106fa0f7c44c82910626094c18d812b2932176c03888250326131c1ff804f00fa098438e404f809a009c9d88825008a0034014812b0166064c26381c50076015c09980c1042101160138029029a118c2a4403b804e4ec402680030076062c01e85db001a011404883dc808b1a8426681d90d060262013c00d004e0824027803d008a194c8b485db018e081a027c02700be00a60fc800c804f003400985e90026176c063802700060274006804d0fea00a4412802d89aa064a014c20f005a51da013d2170ab5004e104800d83b60034026801301aa00a2009c01301d2076c01393b1009e000a016d2a7017100a603d802c804f076c01381551d1d009e3a1800d009a008430e4013801a01340ed80d500f62092006c04d00260034034855f09e213a4091814506b21d149d881db0de6009c0018423071a013c0c581e5036e0a0c0448028801b0134009806903b601340ca855b001a000a034c1db00d2024c026406981c24ec423b80e701d2052c0918003230201a431f808481d3004c02640e7835204a2070c0f503c5021604280c68083099402040db821a25ba030c061008d017e04e80eb041d00f601e81bb0099013e02685db001a031a026c04f0efa0132027c04f00bd033606687c90c721dc4066c7c903d5002e00581ca819741040ce8fde805f172c01740b58eb602d203fc6eb00fd005600a886c8187172c0ac40bb823a1dec06540b1a2de00aa053c6bf02ea408a006c00d0dd606242ed81e9014e00f4a2b87b5034e18f2053c00d0dd6062405380848077176c06d803b0281029e25080448077299c1c085db0c42299c1c085db017603841d3817902de00ec7b5404d809a07c2037c7c9005501ae19c80a70eea04b2030c57301ed013602f804f0d4245a48b7806f0ef601841cf804d168601ac45d80cd15e2015c58a8b07233e2caa026c04d00be013c3bd86a122d2018403784d5099a1aec35c8b15018615c405888ef14122d4c37b886508961822026c04d00bd02c637f85ed0e7223bc27388b5018622fc45b80b10e16015c57888a105e22c1a066c13f0ec5013e056804e818705ac3bd8b1e8183161c2ba8350817f172c0958214816f0bfc10a40ad80ae22ea041c09d06820d0c0df406f80de0e04007406f8726000a024c111123900b60168fd3034a424a016c191121d004e04e81890e8e076c00980d500f607c401688250092015c955935903e5012603d80d50312076c2d18155212500b60c481db000e01240d28132802707c400981a90312076c0e3877d0a86073c10081e3212213c40d0802d20720f1c0944013858e07c40c481db05f252643a3809d066e03340c6812501f2015c28192a5094a040c51584f109de14c416d806f078e044c0f98109207240bc9ee832705dd000e0418003040e4d6400980ad002a02dc07440ad815a13340ef820726b2004c8b787430006058c04180e9017e16fc0939445013a491c013811301e6111c1b08109086242fc1579058817f02dc0af81de816f45bc1e983d50226491c51587f901e5000e3bd8207016e1df40f8889b14a6000c54a40b7840e4d643bd8207248e45bca228a2b07ae005408b40ad815a07c2041ca690ef603f203eca1d024a15b450c407790aa081c42a815b0b9600aa030caa100c208540f380770f92018203bc06100ee0562030c06100fa45bc45d80570e4a0f5a03ec077035a45bc09783d118d2000c6b540778efa04ba030cdb50ee204ba02bd16f079a015c1e584cd23a601dc3a1916f0ec2015c26a84dd0c160f341e584cd23a61c9403081f90bc21c8c930807d01ce0654168868b0ef62d0c2d88b1e80ef45bc1e687250e46015c03081f924c20f2c390801b001e0e5c0738195018605a40b2808309e601da030d16f079a1c9439192bf00ae01f4390947d0bce135426685e5088a0b440c9811a80af07c4a4c807d0e4a1c848b783cb079a01843be877f017e03040a980b700ae09f409b87f309921f9c09d8889015b1df43bf816280fb02b43919499065201f2056c7250e421c8c8bd801b033205fc0a780ad0716040a056c4f3015a1dec6d6417f98d21dec0c3414f83061dec60a4057841a1a5c02b411b8236416c4dc905e8237046c87c850f21e9046e4dc90f6814307ec05041158cae19ac14f818a81a313542aa40978392348c10580d080cb172c10a4033808e06240a785b9139d007e00f811f022a02ac2f481b1035e))) (q (q (ReplayFast.packedGroup 6 0xf84018400f8cda198c33582952a4204d2005c0070016062c00a800f03aa002200ac06f0011003e001800b03160dcc13280e5000e00240e9809b0ba22fba005c0070016000400180410062001c00080030046231c37386630ed60036104802a8017036492640078002000c003800b02824e9c0de80088017001c00080050cc619ac001802303160dcc132800b026a4cf4332800300460ef430a832f00121f2400c400b800e062c1328001000a19b4331866b0cb6000c0119495293a20fc01f8615103a0aa40668008800f0004002866d0cd6008ca4c845d22de0232000c001000e00243e4803c800f00ac000c0030046005c003800b001a0dd408088dd00aa0002006c017000e19b4335800300460f6401d82670412035a005c66d0cd6008ca4c802e800f008c1b883d904b6062a002c0b10012000c104804302e2005c33686630cd6196c01081d5007e24bc26a80608007000c104802901aa000e0028003021e000c0688005801200140fc80050b96005c10a80f10006008c2a08105276200740dc80a5000e526401340058046002c3ff800503720022002c00900064fa40038005001612d42c0857b001a53340f7936c801b12d42b480248017002c3a3803c8017002400280f1001606e4083809d0046003400f80cf05f200f2006c0f103ed002e0fb8006800b4d6400480230ffe0054001c0030016001400d800c800b002c0028003099202aca28897a801713540014005800613540fa40038012002c475800b0312008c0a4804503ea005c03281d50a0e00cc01c8003009202f47cf8fe52162003c18b931b06d20fa484d822b083a09cc002400f9f3e01e47f280bd0312008c326858500ce06c408c81310c5a1edc3d380a9054e003c1ec40498292008c0bc8f871e5a0124185931b05360fa40d98f7928c60aac066404987e6193201cceef02f23882001c023029207d4a3f803300ca005c02280390136003c173801f020e000a01cc09d0a7e016499d85d6806750b4022800b03ea052403281d500720124019809d002e0c6c1878313009a1d1c03f82bb009e06c41b887270115013e032830f013a008c0e08107019e007a026c02303160f64046800304de0b8477e8fe921763e8c853909d019e1124062816721c5012601181d1048210ec896912b234606d201cc313061e0c6c0a481f500ca01fc00b80450016008c389804901c61c9c026818b28c6033402781b5036200e416f82288073005c0118039207e42848568333003100e601c805104e63cb41558f7880a33f5c15590948073008c01c80511fb23f2c1998fe080a30aac20090a2809f0dc4a208062809b0624011826f2932076449083d9011a510484e8fe92166018c064800480931d1c08a4045813a0c140cd801700c1002e00381930042002a021c6bf02fa029a001c3d9011a000a020d2670365008e00480490b96085408f82f7008a086c27680230a4a07e422c81608047010402485cb016e062c10a8045043613b4275813d0046047c17b853f0a82058402181bb009a0e34041809505da2482026c0492a3a172c10a8045043613b408f80b705ee14fc0b081bb079e15040218041031607fc02d80af0345011602080490b96085405b818b0046047c39582f70cae197c375852d008a04d4a6391b705121af40f2861a808b01242e58215023e05b429f84dd00a5008e08f872b05ee02741898045298e46dc026865f02da053429f81050046186c077404d8166175c0fc404180820126a8e802a80830bdc02082a504f209241b3809a808301042e582150092037499581f8809301042e582150e5602cca1685e10edd011629283230a590106007803d80560036009803d11764d6400686e70dca056402080450092013413c40458082004c45d86e50dce4d64923818b008a013c024d359002610e4024404f826a0136158804981aa2082022c6a10e86080c102829505124fd41464041801a45bc1ea88bb0dce491c350950d00da50440fa8135118e062c06f82050c823baa01ed445005500ee01781b280675194048402f88ba0f62014c013005500860098009017e081a00cc0bb0eea0472009c013002f4d6400480650051004e350910303c5000e01e80030bca02aa001c00300420064001c01721ce00f4009804d0382034c001817b02ee3e9481286690292526406181e08007004c001804c802f004c02680170b9600bc10a800380ee000a017c0170043004c02681c1004200bc0038002805f00840018013009a00f40e080f1004250b4292916f01a600bc013845900a500be01e80f1285a45bc2f78027804e07f42b780fe804300f4a76826b04ca179c009804d067e070200bc017003329040154017a2de004c0268019002e5144a668097032e00840cc857d041500862d385bd031e160c6784017802e12d200cc013009a070400385a1009a268400140178b4200bc2d3843e80270624004c0170032013400481a1034a004c3a58143029201247de81770069005e00c8009001a005c2568032802f013400680210256005a010c009001a082401d4017840e055c0234009803209ec00b800922de081a00bc04d0012008406d85db002e00640b98a6703b9005e7ab819f1f49002601080190082005c2ed80d303ae00240bc8034802f010400c804d006a05d40bc80168083010401a4017802e048402240418082) (ReplayFast.packedGroup 3 0x518c0d881d5060e03340728011005a000c80880870556003c11f82d8801f000c011925b04420b62006c005002a062a005c0050006062c056800b001a031a005c005031602b4a1c800789aa00aa002c003000e0014a08800124e606cc001802300565434463874300261a8418f835b05fa0bec040867d006212a40258072800b000c002800791ba06ac0a04005800a135496040058012008c00188c705f6074c0ea800124e606cc0328017000a00c435285e3259e06c414e91a105ae1eac19240058006008c1ec81b30309000633686630cd6000c0118001000a001c005949908ba023400b80132a1a00dc00781cd01aa)) (q (ReplayFast.packedGroup 1 0x5c0009499004201ac0ae804680070004a4c803c80030014005818b015a000400392c080030034002818b015a0be400081b50016000c004802100ca) (ReplayFast.packedGroup 0 0x350006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27649 : (runProg 6 (evenMask 217) (s27649,get4 s27649 0) p27649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5971 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h13 h32 h64 h78 h90 h96 h104 h106 h111 h120 h124
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27649 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,Z7072,(R u1 Z6 1)⟩,⟨(R u90 Z899 90),(R Z4739 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5265 u124 124),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2580,Z5962,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z207 65),Z3787,Z7457,(R u65 Z207 65)⟩,⟨Z1104,(R Z4850 u78 78),Z1104,Z1104⟩,⟨(R u117 Z1917 117),(R Z5496 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6312,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R Z464 u26 26),Z4066,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u121 Z1276 121),Z4972,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2157,(R (R Z5669 u106 106) u124 124),Z2157,Z2157⟩,⟨(R u57 Z2952 57),(R Z6592 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z664,Z4550,Z664,Z664⟩,⟨Z1500,Z5109,Z1500,Z1500⟩,⟨Z2364,(R (R Z5771 u106 106) u124 124),Z2364,Z2364⟩,⟨Z3317,Z6819,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,Z7140,(R u65 Z30 65)⟩,⟨Z964,(R Z4763 u78 78),Z964,Z964⟩,⟨Z1729,(R Z5295 u124 124),Z1729,Z1729⟩,⟨Z2661,Z6016,Z2661,Z2661⟩⟩,⟨⟨Z281,Z3837,Z7574,Z281⟩,⟨Z1126,(R (R Z4873 u78 78) u124 124),Z1126,Z1126⟩,⟨(R u104 Z1964 104),Z5530,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6386,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z540,Z4162,Z540,Z540⟩,⟨(R u90 Z1336 90),Z5010,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2225,Z5691,Z2225,Z2225⟩,⟨(R u121 Z3036 121),(R Z6692 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u13 Z718 13),Z4593,(R u13 Z718 13),(R u13 Z718 13)⟩,⟨(R u32 Z1554 32),Z5158,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2404,(R Z5799 u124 124),Z2404,Z2404⟩,⟨Z3373,Z6851,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3682,(R Z7235 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4783 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1814,(R Z5428 u124 124),Z1814,Z1814⟩,⟨(R Z2716 u124 124),(R Z6090 u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z333,Z3877,Z7723,Z333⟩,⟨Z1163,(R (R Z4895 u78 78) u124 124),Z1163,Z1163⟩,⟨Z2022,Z5552,Z2022,Z2022⟩,⟨(R u57 Z2917 57),Z6462,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4330 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1368,Z5030,Z1368,Z1368⟩,⟨Z2275,Z5720,Z2275,Z2275⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6741,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),Z4646,(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1573,Z5178,Z1573,Z1573⟩,⟨Z2420,Z5822,Z2420,Z2420⟩,⟨Z3445,Z6897,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3735,Z7288,(R u68 Z164 68)⟩,⟨(R u117 Z1059 117),(R Z4818 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1860 68),(R Z5472 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),Z6182,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z4004 u78 78),(R Z7779 u111 111),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1209,(R Z4934 u124 124),Z1209,Z1209⟩,⟨Z2083,Z5575,Z2083,Z2083⟩,⟨(R u121 Z2935 121),(R Z6522 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u13 Z618 13),Z4482,(R u13 Z618 13),(R u13 Z618 13)⟩,⟨(R u32 Z1401 32),Z5059,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2348,(R Z5750 u124 124),Z2348,Z2348⟩,⟨Z3255,Z6782,Z3255,Z3255⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4692,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1607 32),Z5221,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u104 Z2491 104),Z5846,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3503,Z6988,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3581,(R Z7079 u111 111),(R u1 Z15 1)⟩,⟨Z917,(R Z4743 u78 78),Z917,Z917⟩,⟨Z1659,(R Z5270 u106 106),Z1659,Z1659⟩,⟨Z2607,Z5978,Z2607,Z2607⟩⟩,⟨⟨(R Z225 u77 77),Z3794,Z7466,(R Z225 u77 77)⟩,⟨Z1113,(R Z4858 u78 78),Z1113,Z1113⟩,⟨(R Z1945 u40 40),Z5501,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2786 117),Z6334,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z512,(R Z4082 u106 106),Z512,Z512⟩,⟨(R u90 Z1315 90),Z4977,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2194,Z5673,Z2194,Z2194⟩,⟨(R u121 (R u90 Z2981 90) 121),Z6614,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨Z705,(R Z4558 u106 106),Z705,Z705⟩,⟨Z1508,Z5114,Z1508,Z1508⟩,⟨Z2368,(R Z5778 u106 106),Z2368,Z2368⟩,⟨Z3325,(R Z6826 u111 111),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,Z7154,(R u65 Z34 65)⟩,⟨Z969,(R Z4769 u78 78),Z969,Z969⟩,⟨Z1761,Z5301,Z1761,Z1761⟩,⟨Z2668,Z6030,Z2668,Z2668⟩⟩,⟨⟨Z302,Z3854,(R Z7615 u111 111),Z302⟩,⟨Z1134,(R Z4877 u78 78),Z1134,Z1134⟩,⟨Z1975,Z5535,Z1975,Z1975⟩,⟨(R u117 Z2844 117),Z6406,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z545,Z4182,Z545,Z545⟩,⟨(R u90 Z1340 90),(R Z5014 u106 106),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2239,Z5700,Z2239,Z2239⟩,⟨(R u121 Z3040 121),Z6716,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z723,Z4600,Z723,Z723⟩,⟨(R u32 Z1558 32),Z5163,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2408,(R Z5804 u124 124),Z2408,Z2408⟩,⟨Z3390,Z6856,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3707,Z7250,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4804 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1818,Z5446,Z1818,Z1818⟩,⟨(R u53 Z2725 53),Z6118,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3881,Z7737,(R u4 Z340 4)⟩,⟨Z1172,(R (R Z4902 u78 78) u124 124),Z1172,Z1172⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5558,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u57 Z2922 57),Z6478,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4362,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1375,Z5036,Z1375,Z1375⟩,⟨(R (R Z2292 u106 106) u124 124),Z5725,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3158,Z6746,Z3158,Z3158⟩⟩,⟨⟨(R u32 Z766 32),(R Z4664 u124 124),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1593,(R Z5184 u124 124),Z1593,Z1593⟩,⟨Z2425,Z5827,Z2425,Z2425⟩,⟨Z3465,Z6912,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3741,Z7423,(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R (R Z4823 u78 78) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,(R Z5478 u124 124),Z1871,Z1871⟩,⟨(R u117 Z2749 117),Z6198,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u13 (R u1 Z392 1) 13),(R Z4020 u78 78),Z7792,(R u13 (R u1 Z392 1) 13)⟩,⟨(R u120 Z1218 120),Z4957,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 Z2121 121),Z5580,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),Z6542,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u13 Z623 13),(R Z4502 u124 124),(R u13 Z623 13),(R u13 Z623 13)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5070 u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2352,(R Z5754 u106 106),Z2352,Z2352⟩,⟨(R (R Z3261 u111 111) u128 128),Z6789,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4724 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 Z1612 32),Z5226,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z5854 u124 124),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3530,Z7005,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7114,(R u65 Z21 65)⟩,⟨Z940,(R Z4749 u78 78),Z940,Z940⟩,⟨(R u65 Z1694 65),Z5277,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z5990,Z2611,Z2611⟩⟩,⟨⟨Z249,Z3805,(R Z7480 u111 111),Z249⟩,⟨Z1117,(R (R Z4862 u78 78) u106 106),Z1117,Z1117⟩,⟨Z1949,Z5508,Z1949,Z1949⟩,⟨Z2806,Z6342,Z2806,Z2806⟩⟩,⟨⟨Z523,Z4096,Z523,Z523⟩,⟨(R u90 Z1325 90),Z4994,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2210,Z5679,Z2210,Z2210⟩,⟨(R u57 Z3002 57),Z6638,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u13 Z709 13),(R Z4572 u106 106),(R u13 Z709 13),(R u13 Z709 13)⟩,⟨(R u32 Z1515 32),Z5147,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2388,(R (R Z5787 u106 106) u124 124),Z2388,Z2388⟩,⟨Z3339,Z6834,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3651,Z7191,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4774 u78 78) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1782,(R Z5311 u124 124),Z1782,Z1782⟩,⟨(R Z2689 u56 56),Z6050,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z321,Z3861,Z7648,Z321⟩,⟨Z1151,(R Z4882 u78 78),Z1151,Z1151⟩,⟨(R Z2000 u40 40),(R Z5542 u106 106),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u117 Z2848 117),Z6422,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4214 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1347,Z5021,Z1347,Z1347⟩,⟨Z2243,Z5707,Z2243,Z2243⟩,⟨(R u64 Z3070 64),Z6731,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z737,(R Z4612 u124 124),Z737,Z737⟩,⟨(R u32 Z1562 32),Z5167,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2412,Z5810,Z2412,Z2412⟩,⟨Z3422,Z6874,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3719,Z7261,(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),(R Z4808 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),Z5453,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),Z6138,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3951,(R Z7751 u111 111),(R u68 Z361 68)⟩,⟨Z1178,Z4914,Z1178,Z1178⟩,⟨(R u104 Z2067 104),Z5564,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z2927 57),Z6498,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4382 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1389,Z5042,Z1389,Z1389⟩,⟨(R u13 Z2299 13),(R Z5735 u124 124),(R u13 Z2299 13),(R u13 Z2299 13)⟩,⟨(R Z3205 u128 128),Z6755,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z780,Z4671,Z780,Z780⟩,⟨Z1597,(R Z5191 u124 124),Z1597,Z1597⟩,⟨Z2458,(R Z5835 u124 124),Z2458,Z2458⟩,⟨Z3472,Z6941,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3763,Z7434,(R u68 Z172 68)⟩,⟨Z1077,(R Z4840 u78 78),Z1077,Z1077⟩,⟨(R u53 Z1885 53),Z5483,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2758 53),Z6218,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4031 u78 78),(R Z7812 u111 111),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z4963 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z5656,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2943 121),Z6562,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u13 Z656 13),(R Z4514 u106 106),(R u13 Z656 13),(R u13 Z656 13)⟩,⟨Z1475,Z5096,Z1475,Z1475⟩,⟨Z2356,(R Z5761 u106 106),Z2356,Z2356⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6802,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨Z859,(R Z4728 u124 124),Z859,Z859⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5232 u124 124),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5861 u124 124),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3536,(R Z7031 u111 111),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R Z7125 u111 111),(R u65 Z25 65)⟩,⟨Z950,(R (R Z4758 u78 78) u106 106),Z950,Z950⟩,⟨Z1712,Z5287,Z1712,Z1712⟩,⟨Z2639,Z6009,Z2639,Z2639⟩⟩,⟨⟨(R Z275 u78 78),Z3823,Z7518,(R Z275 u78 78)⟩,⟨Z1122,(R (R Z4867 u78 78) u106 106),Z1122,Z1122⟩,⟨Z1957,Z5524,Z1957,Z1957⟩,⟨(R u53 Z2820 53),Z6366,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z531,Z4116,Z531,Z531⟩,⟨(R u90 Z1330 90),Z5003,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2217,Z5685,Z2217,Z2217⟩,⟨(R u57 Z3012 57),(R Z6677 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z714,(R Z4584 u106 106),Z714,Z714⟩,⟨(R u90 Z1533 90),(R Z5151 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5793 u124 124),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3353,Z6839,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3675,Z7197,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R Z4778 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1790,Z5422,Z1790,Z1790⟩,⟨(R u120 Z2698 120),Z6070,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z328,Z3873,Z7693,Z328⟩,⟨Z1157,(R Z4887 u78 78),Z1157,Z1157⟩,⟨(R u104 Z2007 104),(R (R Z5548 u106 106) u124 124),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6442,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4242 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1364,(R Z5026 u124 124),Z1364,Z1364⟩,⟨Z2264,(R Z5716 u106 106),Z2264,Z2264⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6737,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),Z4624,(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨Z1566,Z5173,Z1566,Z1566⟩,⟨Z2416,Z5817,Z2416,Z2416⟩,⟨Z3428,Z6879,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3726,(R Z7275 u111 111),(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),(R Z4814 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5463,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2740 117),(R Z6158 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3984 u78 78),Z7769,(R u68 Z371 68)⟩,⟨Z1182,Z4920,Z1182,Z1182⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5570,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z2931 121),Z6514,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u13 Z605 13),Z4418,(R u13 Z605 13),(R u13 Z605 13)⟩,⟨Z1393,Z5049,Z1393,Z1393⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z5740 u124 124),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3209,Z6762,Z3209,Z3209⟩⟩,⟨⟨(R Z806 u78 78),(R Z4682 u124 124),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1601 u96 96),Z5215,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u64 Z2466 64),Z5841,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3493,Z6967,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z180 1) 13),Z3780,Z7448,(R u13 (R u1 Z180 1) 13)⟩,⟨Z1098,(R (R Z4846 u78 78) u124 124),Z1098,Z1098⟩,⟨(R u117 Z1907 117),(R Z5491 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2762 53),Z6298,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z440,(R Z4044 u78 78),(R Z7843 u111 111),Z440⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4968,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2149,(R Z5664 u106 106),Z2149,Z2149⟩,⟨(R u57 Z2947 57),Z6585,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u13 Z660 13),Z4530,(R u13 Z660 13),(R u13 Z660 13)⟩,⟨(R Z1496 u77 77),Z5104,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2360,(R Z5766 u106 106),Z2360,Z2360⟩,⟨(R u64 Z3276 64),Z6814,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z887,Z4732,Z887,Z887⟩,⟨(R u32 Z1620 32),Z5250,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5868,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3542,(R Z7050 u111 111),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3575,Z7073,(R u1 Z12 1)⟩,⟨(R u90 Z901 90),(R Z4740 u78 78),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5266,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2581,Z5970,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z208 65),Z3789,(R Z7458 u111 111),(R u65 Z208 65)⟩,⟨Z1107,(R Z4851 u78 78),Z1107,Z1107⟩,⟨Z1919,Z5497,Z1919,Z1919⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6318,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u90 Z469 90),Z4068,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u121 Z1277 121),Z4973,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2159,(R Z5670 u106 106),Z2159,Z2159⟩,⟨(R u57 Z2954 57),Z6594,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z666,Z4552,Z666,Z666⟩,⟨(R u32 Z1502 32),Z5110,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2365,(R Z5772 u106 106),Z2365,Z2365⟩,⟨Z3319,Z6821,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,Z7141,(R u65 Z31 65)⟩,⟨Z966,(R (R Z4765 u78 78) u124 124),Z966,Z966⟩,⟨Z1734,Z5296,Z1734,Z1734⟩,⟨Z2662,(R Z6018 u111 111),Z2662,Z2662⟩⟩,⟨⟨Z289,Z3839,Z7584,Z289⟩,⟨Z1127,(R Z4874 u78 78),Z1127,Z1127⟩,⟨(R u104 Z1965 104),Z5531,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6390 u111 111),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z541,Z4164,Z541,Z541⟩,⟨(R u90 Z1337 90),Z5011,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2236 u111 111),Z5692,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3037 121),Z6694,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u13 Z719 13),Z4594,(R u13 Z719 13),(R u13 Z719 13)⟩,⟨(R u32 Z1555 32),Z5159,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2405,Z5800,Z2405,Z2405⟩,⟨Z3382,Z6852,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3683,Z7243,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4799 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1815,Z5429,Z1815,Z1815⟩,⟨(R u53 Z2722 53),Z6094,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z334,Z3878,(R Z7724 u111 111),Z334⟩,⟨Z1164,(R Z4896 u78 78),Z1164,Z1164⟩,⟨(R Z2029 u111 111),Z5554,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2918 57),Z6466,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4338,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1372,(R Z5033 u124 124),Z1372,Z1372⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5722 u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6743,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z758,Z4647,Z758,Z758⟩,⟨Z1590,(R Z5180 u124 124),Z1590,Z1590⟩,⟨Z2421,Z5823,Z2421,Z2421⟩,⟨Z3446,(R Z6898 u111 111),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3737,Z7407,(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),(R Z4819 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5473,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2745 117),Z6186,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4006 u78 78),Z7787,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1211,Z4935,Z1211,Z1211⟩,⟨(R u57 Z2086 57),Z5576,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2936 121),Z6526,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u13 Z619 13),Z4486,(R u13 Z619 13),(R u13 Z619 13)⟩,⟨(R Z1418 u26 26),Z5065,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2349,(R Z5751 u124 124),Z2349,Z2349⟩,⟨(R (R Z3258 u111 111) u128 128),Z6783,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z811,Z4706,Z811,Z811⟩,⟨(R u32 Z1609 32),Z5223,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2493,(R Z5850 u124 124),Z2493,Z2493⟩,⟨Z3505,(R Z6989 u111 111),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3585,Z7080,(R u1 Z17 1)⟩,⟨Z922,(R Z4744 u78 78),Z922,Z922⟩,⟨(R u1 Z1663 1),(R (R Z5274 u106 106) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,Z5982,Z2608,Z2608⟩⟩,⟨⟨Z228,Z3799,(R Z7471 u111 111),Z228⟩,⟨Z1114,(R (R Z4859 u78 78) u106 106),Z1114,Z1114⟩,⟨(R Z1946 u40 40),Z5502,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u117 Z2787 117),Z6336,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z514,Z4086,Z514,Z514⟩,⟨(R u90 Z1317 90),Z4978,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2196,Z5675,Z2196,Z2196⟩,⟨Z2999,(R Z6618 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u13 Z706 13),(R Z4562 u106 106),(R u13 Z706 13),(R u13 Z706 13)⟩,⟨Z1509,(R Z5128 u106 106),Z1509,Z1509⟩,⟨Z2376,(R Z5781 u106 106),Z2376,Z2376⟩,⟨Z3327,Z6829,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z7163,Z35⟩,⟨Z970,(R Z4770 u78 78),Z970,Z970⟩,⟨(R Z1762 u106 106),(R Z5304 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2669,Z6034,Z2669,Z2669⟩⟩,⟨⟨Z303,Z3858,Z7633,Z303⟩,⟨Z1135,(R Z4878 u78 78),Z1135,Z1135⟩,⟨Z1977,(R Z5539 u124 124),Z1977,Z1977⟩,⟨(R u117 Z2845 117),Z6410,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z546,Z4186,Z546,Z546⟩,⟨Z1341,(R (R Z5018 u106 106) u124 124),Z1341,Z1341⟩,⟨(R Z2240 u111 111),Z5701,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3041 121),Z6721,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z724,Z4602,Z724,Z724⟩,⟨(R u32 Z1559 32),Z5164,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2409,Z5806,Z2409,Z2409⟩,⟨Z3412,Z6859,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3710,Z7252,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4805 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),Z5447,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),Z6122,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3882,(R Z7738 u111 111),(R u4 Z345 4)⟩,⟨Z1175,(R Z4903 u78 78),Z1175,Z1175⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5559,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z2924 57),Z6480,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4364,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1379,(R Z5039 u124 124),Z1379,Z1379⟩,⟨(R Z2293 u124 124),(R Z5729 u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u64 Z3174 64),Z6749,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u32 Z768 32),Z4668,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1594,Z5185,Z1594,Z1594⟩,⟨Z2454,(R Z5829 u124 124),Z2454,Z2454⟩,⟨Z3469,Z6913,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3753,Z7424,(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R Z4824 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),Z5479,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2750 117),Z6202,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u13 (R u1 Z398 1) 13),(R Z4026 u78 78),(R Z7794 u111 111),(R u13 (R u1 Z398 1) 13)⟩,⟨(R u120 Z1221 120),Z4958,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u121 Z2123 121),(R Z5584 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),Z6549,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u13 Z653 13),(R Z4504 u124 124),(R u13 Z653 13),(R u13 Z653 13)⟩,⟨Z1447,Z5071,Z1447,Z1447⟩,⟨Z2353,(R (R Z5758 u106 106) u124 124),Z2353,Z2353⟩,⟨(R Z3263 u111 111),(R Z6790 u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4725 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5227,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2507,Z5855,Z2507,Z2507⟩,⟨Z3531,(R Z7006 u111 111),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R Z7115 u111 111),(R u65 Z22 65)⟩,⟨Z941,(R Z4750 u78 78),Z941,Z941⟩,⟨(R u65 Z1698 65),Z5278,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z5994,Z2623,Z2623⟩⟩,⟨⟨Z250,Z3806,(R Z7483 u111 111),Z250⟩,⟨Z1119,(R (R Z4863 u78 78) u106 106),Z1119,Z1119⟩,⟨(R Z1950 u40 40),Z5521,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u53 Z2817 53),Z6350,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z525,(R Z4110 u124 124),Z525,Z525⟩,⟨(R u90 Z1326 90),Z4995,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2212,Z5680,Z2212,Z2212⟩,⟨(R u57 Z3003 57),(R Z6642 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z710,(R (R Z4578 u106 106) u124 124),Z710,Z710⟩,⟨(R u32 Z1516 32),(R Z5148 u106 106),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5788 u106 106),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3341,Z6835,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3671,Z7192,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R Z4775 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1787,Z5312,Z1787,Z1787⟩,⟨(R Z2691 u56 56),Z6054,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z322,Z3862,Z7656,Z322⟩,⟨Z1153,(R Z4883 u78 78),Z1153,Z1153⟩,⟨(R Z2001 u40 40),(R Z5543 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6430,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u4 Z555 4),Z4218,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1349,Z5022,Z1349,Z1349⟩,⟨Z2245,(R Z5709 u106 106),Z2245,Z2245⟩,⟨(R u64 Z3071 64),Z6733,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z739,Z4618,Z739,Z739⟩,⟨(R u32 Z1563 32),(R Z5169 u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2413,(R Z5814 u124 124),Z2413,Z2413⟩,⟨Z3424,(R Z6875 u111 111),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3721,(R Z7262 u111 111),(R u4 Z154 4)⟩,⟨Z1023,(R (R Z4810 u78 78) u124 124),Z1023,Z1023⟩,⟨(R u4 Z1834 4),Z5456,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),Z6142,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3976 u78 78),Z7759,(R u68 Z365 68)⟩,⟨Z1179,Z4915,Z1179,Z1179⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5565,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u57 Z2928 57),Z6502,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4386,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1390,(R Z5044 u124 124),Z1390,Z1390⟩,⟨(R u13 Z2308 13),Z5736,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨(R Z3206 u128 128),Z6759,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z791,Z4672,Z791,Z791⟩,⟨Z1598,Z5192,Z1598,Z1598⟩,⟨(R u64 Z2460 64),(R Z5836 u124 124),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3488,Z6942,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3775,Z7439,(R u68 Z173 68)⟩,⟨Z1088,(R Z4841 u78 78),Z1088,Z1088⟩,⟨(R u117 Z1900 117),(R Z5485 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2759 53),(R Z6222 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4032 u78 78),Z7813,(R u65 Z427 65)⟩,⟨(R u57 Z1253 57),Z4964,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2131 u106 106),(R Z5660 u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2944 121),Z6570,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u13 Z657 13),Z4518,(R u13 Z657 13),(R u13 Z657 13)⟩,⟨Z1478,(R Z5099 u124 124),Z1478,Z1478⟩,⟨Z2357,(R Z5762 u106 106),Z2357,Z2357⟩,⟨(R u64 Z3270 64),Z6804,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z864,Z4729,Z864,Z864⟩,⟨(R u32 Z1617 32),Z5233,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5862,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3538,Z7046,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,Z7128,(R u65 Z27 65)⟩,⟨Z952,(R Z4759 u78 78),Z952,Z952⟩,⟨Z1717,(R Z5289 u124 124),Z1717,Z1717⟩,⟨Z2649,Z6010,Z2649,Z2649⟩⟩,⟨⟨(R Z276 u78 78),Z3830,Z7527,(R Z276 u78 78)⟩,⟨Z1123,(R Z4868 u78 78),Z1123,Z1123⟩,⟨Z1959,Z5525,Z1959,Z1959⟩,⟨(R u53 Z2821 53),Z6370,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z532,Z4118,Z532,Z532⟩,⟨(R u90 Z1331 90),Z5004,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2219,Z5686,Z2219,Z2219⟩,⟨(R u57 Z3013 57),(R Z6678 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z715,(R Z4586 u106 106),Z715,Z715⟩,⟨(R u90 Z1544 90),(R (R Z5154 u106 106) u124 124),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5794,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3355,Z6841,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3677,Z7198,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R Z4779 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1799,Z5423,Z1799,Z1799⟩,⟨(R u120 Z2699 120),Z6074,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z329,Z3874,Z7701,Z329⟩,⟨Z1158,(R Z4888 u78 78),Z1158,Z1158⟩,⟨(R u104 Z2010 104),(R Z5549 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6450,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R u4 Z563 4),Z4250,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1365,Z5027,Z1365,Z1365⟩,⟨Z2267,Z5717,Z2267,Z2267⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6738,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),Z4626,(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1568,(R Z5175 u124 124),Z1568,Z1568⟩,⟨Z2417,Z5818,Z2417,Z2417⟩,⟨Z3430,(R Z6881 u111 111),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3729,Z7283,(R u68 Z161 68)⟩,⟨(R u117 Z1053 117),(R Z4815 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),(R Z5465 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),Z6162,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3992 u78 78),Z7771,(R u68 Z372 68)⟩,⟨(R u32 Z1184 32),Z4923,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5571,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2932 121),Z6518,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u13 Z607 13),Z4470,(R u13 Z607 13),(R u13 Z607 13)⟩,⟨Z1394,(R Z5054 u124 124),Z1394,Z1394⟩,⟨(R (R Z2345 u77 77) u111 111),Z5742,(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨Z3211,Z6779,Z3211,Z3211⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4688,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R Z1602 u96 96),Z5217,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2467,Z5842,Z2467,Z2467⟩,⟨Z3495,Z6972,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z186 1) 13),Z3782,Z7449,(R u13 (R u1 Z186 1) 13)⟩,⟨Z1100,(R Z4847 u78 78),Z1100,Z1100⟩,⟨(R u117 Z1911 117),Z5492,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2763 53),Z6302,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z447,(R Z4046 u78 78),(R Z7846 u111 111),Z447⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4969 u106 106),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2151,(R Z5665 u106 106),Z2151,Z2151⟩,⟨(R u57 Z2948 57),Z6586,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u13 Z661 13),Z4534,(R u13 Z661 13),(R u13 Z661 13)⟩,⟨(R Z1497 u77 77),Z5106,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2361,(R Z5767 u106 106),Z2361,Z2361⟩,⟨(R u64 (R u32 Z3277 32) 64),(R Z6815 u111 111),(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩,⟨⟨(R Z888 u26 26),(R Z4734 u78 78),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5255 u124 124),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5872 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3543,Z7069,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3577,Z7077,(R u1 Z13 1)⟩,⟨(R u90 Z908 90),(R (R Z4741 u78 78) u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5267,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2585,Z5971,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z213 65),Z3791,Z7461,(R u65 Z213 65)⟩,⟨Z1108,(R (R Z4856 u78 78) u124 124),Z1108,Z1108⟩,⟨Z1924,Z5498,Z1924,Z1924⟩,⟨(R u117 Z2784 117),Z6322,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4078,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1279 121),Z4974,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2161,(R Z5671 u106 106),Z2161,Z2161⟩,⟨(R u121 Z2977 121),Z6602,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z669,(R Z4554 u106 106),Z669,Z669⟩,⟨(R u32 Z1503 32),(R Z5112 u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2366,(R Z5773 u106 106),Z2366,Z2366⟩,⟨Z3321,Z6824,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R Z7142 u111 111),(R u65 Z32 65)⟩,⟨Z967,(R Z4766 u78 78),Z967,Z967⟩,⟨Z1744,Z5297,Z1744,Z1744⟩,⟨Z2665,(R Z6020 u111 111),Z2665,Z2665⟩⟩,⟨⟨Z291,Z3840,Z7593,Z291⟩,⟨Z1128,(R Z4875 u78 78),Z1128,Z1128⟩,⟨(R u104 Z1966 104),(R Z5532 u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6394,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z543,Z4166,Z543,Z543⟩,⟨(R u90 Z1338 90),(R Z5012 u106 106),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2237 u111 111),Z5697,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3038 121),(R Z6702 u111 111),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u13 Z720 13),Z4596,(R u13 Z720 13),(R u13 Z720 13)⟩,⟨(R u32 Z1556 32),Z5160,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2406,Z5801,Z2406,Z2406⟩,⟨Z3385,(R Z6853 u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3684,Z7244,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4802 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1816,Z5430,Z1816,Z1816⟩,⟨(R u53 Z2723 53),Z6110,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3879,(R Z7727 u111 111),(R u4 Z335 4)⟩,⟨Z1165,(R Z4897 u78 78),Z1165,Z1165⟩,⟨(R u104 Z2057 104),(R Z5556 u124 124),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z2920 57),Z6473,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4346,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1373,Z5034,Z1373,Z1373⟩,⟨(R Z2290 u106 106),Z5723,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6744,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u32 Z761 32),Z4648,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1591,Z5181,Z1591,Z1591⟩,⟨Z2423,(R Z5825 u124 124),Z2423,Z2423⟩,⟨Z3454,Z6902,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3738,(R Z7408 u111 111),(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),(R Z4820 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5474,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2747 117),Z6190,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z387,(R (R Z4012 u78 78) u106 106),(R Z7788 u111 111),Z387⟩,⟨(R u120 Z1212 120),Z4936,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2089 57),(R Z5578 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2937 121),Z6534,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u13 Z621 13),Z4490,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u90 Z1422 90),Z5066,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2350,Z5752,Z2350,Z2350⟩,⟨(R Z3259 u128 128),Z6784,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4708,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 (R u32 Z1610 32) 64),Z5224,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u104 Z2495 104),(R Z5851 u124 124),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3527,Z6997,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3586,Z7103,(R u1 Z18 1)⟩,⟨Z935,(R Z4745 u78 78),Z935,Z935⟩,⟨(R u65 Z1689 65),(R Z5275 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,Z5985,Z2609,Z2609⟩⟩,⟨⟨Z242,Z3801,Z7472,Z242⟩,⟨Z1115,(R (R Z4860 u78 78) u106 106),Z1115,Z1115⟩,⟨(R Z1947 u40 40),(R Z5506 u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u117 Z2788 117),(R Z6338 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z515,Z4092,Z515,Z515⟩,⟨(R u90 Z1319 90),(R Z4992 u106 106),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2198,(R Z5677 u124 124),Z2198,Z2198⟩,⟨(R u57 Z3000 57),Z6622,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u13 Z707 13),(R Z4566 u106 106),(R u13 Z707 13),(R u13 Z707 13)⟩,⟨Z1510,Z5137,Z1510,Z1510⟩,⟨Z2377,(R Z5782 u106 106),Z2377,Z2377⟩,⟨Z3331,Z6830,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3647,(R Z7167 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R Z4772 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1763 u106 106),Z5305,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2680,Z6042,Z2680,Z2680⟩⟩,⟨⟨Z307,Z3859,Z7639,Z307⟩,⟨Z1137,(R (R Z4880 u78 78) u124 124),Z1137,Z1137⟩,⟨Z1995,Z5540,Z1995,Z1995⟩,⟨(R u117 Z2846 117),Z6414,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4188,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1343,(R Z5019 u106 106),Z1343,Z1343⟩,⟨(R Z2241 u111 111),(R Z5705 u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u64 Z3057 64),Z6727,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z730,Z4604,Z730,Z730⟩,⟨(R u32 Z1560 32),Z5165,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2410,(R Z5808 u124 124),Z2410,Z2410⟩,⟨Z3413,Z6865,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3712,Z7253,(R u4 Z144 4)⟩,⟨(R u68 Z1013 68),(R Z4806 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),(R Z5451 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),Z6130,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3884,Z7744,(R u4 Z346 4)⟩,⟨Z1176,Z4907,Z1176,Z1176⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5561,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 Z2925 57),(R Z6482 u111 111),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4366,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1386,Z5040,Z1386,Z1386⟩,⟨(R (R Z2294 u106 106) u124 124),Z5730,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3183,Z6752,Z3183,Z3183⟩⟩,⟨⟨(R u32 Z772 32),Z4669,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1595,Z5186,Z1595,Z1595⟩,⟨Z2455,Z5830,Z2455,Z2455⟩,⟨Z3470,(R Z6914 u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3756,Z7430,(R u68 Z170 68)⟩,⟨Z1070,(R Z4825 u78 78),Z1070,Z1070⟩,⟨(R u53 Z1877 53),Z5480,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2751 117),Z6206,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4028 u78 78),Z7799,(R u65 Z415 65)⟩,⟨(R u120 Z1224 120),Z4959,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2125 121),(R Z5585 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2941 121),Z6550,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u13 Z654 13),Z4510,(R u13 Z654 13),(R u13 Z654 13)⟩,⟨(R u13 Z1450 13),Z5094,(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨Z2354,(R Z5759 u106 106),Z2354,Z2354⟩,⟨(R u64 Z3265 64),Z6791,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4726 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1614 32),Z5228,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5856,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3533,Z7012,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,Z7118,(R u65 Z23 65)⟩,⟨Z942,(R Z4751 u78 78),Z942,Z942⟩,⟨(R u65 Z1700 65),(R Z5282 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z5998,Z2634,Z2634⟩⟩,⟨⟨Z257,Z3808,Z7497,Z257⟩,⟨Z1120,(R (R (R Z4865 u78 78) u106 106) u124 124),Z1120,Z1120⟩,⟨(R u104 Z1952 104),(R Z5522 u106 106),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u53 Z2818 53),Z6358,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z526,(R Z4112 u124 124),Z526,Z526⟩,⟨(R u90 Z1327 90),(R Z4999 u124 124),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2213,Z5682,Z2213,Z2213⟩,⟨(R u57 Z3010 57),Z6646,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z711,(R (R Z4580 u106 106) u124 124),Z711,Z711⟩,⟨Z1520,(R Z5149 u106 106),Z1520,Z1520⟩,⟨(R (R Z2397 u78 78) u106 106),Z5789,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3351,(R Z6836 u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3672,Z7193,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R Z4776 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1788,Z5420,Z1788,Z1788⟩,⟨(R Z2692 u56 56),Z6058,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z323,Z3866,(R Z7657 u111 111),Z323⟩,⟨Z1155,(R Z4884 u78 78),Z1155,Z1155⟩,⟨Z2003,(R Z5544 u106 106),Z2003,Z2003⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6434,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u4 Z557 4),Z4222,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1358,Z5023,Z1358,Z1358⟩,⟨Z2248,(R Z5710 u106 106),Z2248,Z2248⟩,⟨Z3072,Z6735,Z3072,Z3072⟩⟩,⟨⟨Z748,Z4620,Z748,Z748⟩,⟨Z1564,Z5171,Z1564,Z1564⟩,⟨Z2414,(R Z5815 u124 124),Z2414,Z2414⟩,⟨Z3425,Z6876,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3724,Z7268,(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),(R Z4811 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),(R Z5461 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),Z6154,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3980 u78 78),(R Z7760 u111 111),(R u68 Z366 68)⟩,⟨Z1180,(R Z4918 u124 124),Z1180,Z1180⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5567,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u57 Z2929 57),Z6506,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u13 Z602 13),Z4398,(R u13 Z602 13),(R u13 Z602 13)⟩,⟨Z1391,Z5045,Z1391,Z1391⟩,⟨Z2316,Z5737,Z2316,Z2316⟩,⟨(R Z3207 u128 128),Z6760,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z793,Z4674,Z793,Z793⟩,⟨Z1599,Z5208,Z1599,Z1599⟩,⟨Z2461,Z5837,Z2461,Z2461⟩,⟨Z3489,(R Z6943 u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3776,Z7440,(R u68 Z174 68)⟩,⟨Z1090,(R Z4842 u78 78),Z1090,Z1090⟩,⟨(R u117 Z1903 117),Z5486,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),Z6226,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4038 u78 78) u124 124),Z7823,(R u65 Z428 65)⟩,⟨(R u57 Z1254 57),Z4965,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2141,Z5662,Z2141,Z2141⟩,⟨(R u121 Z2945 121),Z6574,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u13 Z658 13),Z4524,(R u13 Z658 13),(R u13 Z658 13)⟩,⟨Z1484,Z5100,Z1484,Z1484⟩,⟨Z2358,(R Z5763 u106 106),Z2358,Z2358⟩,⟨(R u64 (R u32 Z3271 32) 64),Z6807,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩,⟨⟨Z877,Z4730,Z877,Z877⟩,⟨(R u32 Z1618 32),Z5234,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5866 u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3539,Z7048,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,Z7133,(R u65 Z28 65)⟩,⟨Z954,(R Z4760 u78 78),Z954,Z954⟩,⟨Z1718,Z5290,Z1718,Z1718⟩,⟨Z2658,Z6012,Z2658,Z2658⟩⟩,⟨⟨(R Z279 u78 78),Z3833,Z7535,(R Z279 u78 78)⟩,⟨Z1124,(R Z4869 u78 78),Z1124,Z1124⟩,⟨(R u104 Z1961 104),Z5527,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2822 53),Z6374,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z535,Z4120,Z535,Z535⟩,⟨(R u90 Z1332 90),Z5005,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2223,Z5688,Z2223,Z2223⟩,⟨(R u57 Z3014 57),Z6682,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u13 Z716 13),(R Z4588 u106 106),(R u13 Z716 13),(R u13 Z716 13)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5156 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2402,Z5795,Z2402,Z2402⟩,⟨Z3357,Z6843,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3679,(R Z7199 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4781 u78 78) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1808,Z5424,Z1808,Z1808⟩,⟨(R u120 Z2704 120),Z6082,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z330,Z3875,(R Z7702 u111 111),Z330⟩,⟨Z1160,(R Z4892 u78 78),Z1160,Z1160⟩,⟨(R u104 Z2013 104),(R Z5550 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6454,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4252,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1366,Z5028,Z1366,Z1366⟩,⟨Z2268,Z5718,Z2268,Z2268⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6739,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R Z4638 u124 124),(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨Z1570,Z5176,Z1570,Z1570⟩,⟨Z2418,(R Z5820 u124 124),Z2418,Z2418⟩,⟨Z3441,Z6884,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3732,(R Z7284 u111 111),(R u68 Z162 68)⟩,⟨(R u117 Z1056 117),(R (R Z4816 u78 78) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),(R Z5466 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),Z6174,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R Z3994 u78 78),Z7772,(R u104 (R u68 Z373 68) 104)⟩,⟨(R u32 Z1196 32),Z4928,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5572,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2933 121),Z6520,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u13 Z609 13),Z4478,(R u13 Z609 13),(R u13 Z609 13)⟩,⟨(R u32 Z1399 32),(R Z5055 u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2346 u77 77),(R Z5744 u124 124),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u64 Z3221 64),Z6780,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4690,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R Z1603 u96 96),(R Z5219 u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u64 Z2470 64),(R Z5844 u124 124),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3498,Z6978,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z192 1) 13),Z3784,(R Z7450 u111 111),(R u13 (R u1 Z192 1) 13)⟩,⟨Z1101,(R Z4848 u78 78),Z1101,Z1101⟩,⟨(R u117 Z1913 117),Z5493,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6306,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4048 u78 78),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4970,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2153,(R Z5666 u106 106),Z2153,Z2153⟩,⟨(R u57 Z2949 57),Z6588,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u13 Z662 13),(R Z4542 u124 124),(R u13 Z662 13),(R u13 Z662 13)⟩,⟨(R Z1498 u77 77),Z5107,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2362,(R Z5768 u106 106),Z2362,Z2362⟩,⟨(R u64 (R u32 Z3280 32) 64),Z6816,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨(R Z890 u26 26),(R Z4736 u78 78),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5256,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2576,Z5954,Z2576,Z2576⟩,⟨Z3545,Z7070,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3579,Z7078,(R u1 Z14 1)⟩,⟨Z913,(R Z4742 u78 78),Z913,Z913⟩,⟨(R u32 Z1627 32),(R Z5269 u106 106),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2602,Z5974,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z214 65),Z3792,Z7464,(R u65 Z214 65)⟩,⟨Z1110,(R Z4857 u78 78),Z1110,Z1110⟩,⟨Z1942,(R Z5500 u124 124),Z1942,Z1942⟩,⟨(R u117 Z2785 117),Z6330,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z493,Z4080,Z493,Z493⟩,⟨(R u121 Z1280 121),(R Z4976 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z5672,Z2189,Z2189⟩,⟨(R u121 (R u90 Z2979 90) 121),Z6610,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨Z678,(R Z4556 u106 106),Z678,Z678⟩,⟨(R u32 Z1504 32),Z5113,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2367,(R (R Z5776 u106 106) u124 124),Z2367,Z2367⟩,⟨Z3323,Z6825,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,Z7148,(R u65 Z33 65)⟩,⟨Z968,(R Z4767 u78 78),Z968,Z968⟩,⟨(R Z1760 u106 106),Z5298,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,Z6022,Z2666,Z2666⟩⟩,⟨⟨Z301,Z3841,Z7601,Z301⟩,⟨Z1129,(R Z4876 u78 78),Z1129,Z1129⟩,⟨Z1970,Z5534,Z1970,Z1970⟩,⟨(R u117 Z2843 117),Z6402,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z544,(R Z4178 u124 124),Z544,Z544⟩,⟨(R u90 Z1339 90),(R Z5013 u106 106),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2238 u111 111),(R Z5699 u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3039 121),Z6714,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u13 Z721 13),Z4598,(R u13 Z721 13),(R u13 Z721 13)⟩,⟨(R u32 Z1557 32),(R Z5162 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2407,Z5802,Z2407,Z2407⟩,⟨Z3386,Z6854,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3686,(R Z7245 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4803 u78 78) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1817,(R Z5444 u106 106),Z1817,Z1817⟩,⟨(R u53 Z2724 53),Z6114,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3880,(R Z7730 u111 111),(R u4 Z339 4)⟩,⟨Z1169,(R (R Z4901 u78 78) u124 124),Z1169,Z1169⟩,⟨(R u104 Z2058 104),Z5557,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z2921 57),Z6474,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4358 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1374,Z5035,Z1374,Z1374⟩,⟨(R (R Z2291 u106 106) u124 124),Z5724,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6745 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z762,(R Z4662 u124 124),Z762,Z762⟩,⟨Z1592,Z5182,Z1592,Z1592⟩,⟨Z2424,Z5826,Z2424,Z2424⟩,⟨Z3458,Z6908,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3739,Z7419,(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),(R Z4821 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1864 68),Z5476,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),Z6194,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4018 u78 78),(R Z7791 u111 111),(R u1 Z389 1)⟩,⟨(R u120 Z1215 120),Z4952,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u57 Z2095 57),Z5579,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),Z6538,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u13 Z622 13),Z4496,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u90 Z1423 90),Z5067,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2351,(R Z5753 u106 106),Z2351,Z2351⟩,⟨(R (R Z3260 u111 111) u128 128),Z6788,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4722 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1611 32),(R Z5225 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u104 Z2498 104),Z5852,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3528,(R Z6998 u111 111),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z7110,(R u65 Z20 65)⟩,⟨Z938,(R (R Z4748 u78 78) u124 124),Z938,Z938⟩,⟨(R u65 Z1692 65),(R Z5276 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z5986,Z2610,Z2610⟩⟩,⟨⟨Z248,Z3803,Z7479,Z248⟩,⟨Z1116,(R (R Z4861 u78 78) u106 106),Z1116,Z1116⟩,⟨(R Z1948 u40 40),(R Z5507 u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2789 117),(R Z6340 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z517,Z4094,Z517,Z517⟩,⟨(R u90 Z1320 90),Z4993,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2207,Z5678,Z2207,Z2207⟩,⟨(R u57 Z3001 57),Z6634,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u13 Z708 13),(R Z4568 u106 106),(R u13 Z708 13),(R u13 Z708 13)⟩,⟨(R u32 Z1514 32),Z5142,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2382,(R (R Z5786 u106 106) u124 124),Z2382,Z2382⟩,⟨Z3337,Z6831,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3649,Z7190,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R Z4773 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,(R Z5310 u124 124),Z1765,Z1765⟩,⟨Z2681,Z6046,Z2681,Z2681⟩⟩,⟨⟨Z309,Z3860,(R Z7640 u111 111),Z309⟩,⟨Z1146,(R Z4881 u78 78),Z1146,Z1146⟩,⟨(R Z1998 u40 40),Z5541,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u117 Z2847 117),Z6418,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4206,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1346,(R Z5020 u106 106),Z1346,Z1346⟩,⟨Z2242,(R Z5706 u124 124),Z2242,Z2242⟩,⟨(R u64 Z3069 64),(R Z6728 u111 111),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z736,(R Z4610 u124 124),Z736,Z736⟩,⟨(R u32 Z1561 32),Z5166,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2411,Z5809,Z2411,Z2411⟩,⟨Z3417,(R Z6866 u111 111),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3713,(R Z7254 u111 111),(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),(R Z4807 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),Z5452,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z6134,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3885,Z7749,(R u4 Z351 4)⟩,⟨Z1177,Z4913,Z1177,Z1177⟩,⟨(R u120 (R u104 Z2066 104) 120),(R Z5563 u124 124),(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u57 Z2926 57),Z6494,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4368,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1388,Z5041,Z1388,Z1388⟩,⟨Z2295,Z5731,Z2295,Z2295⟩,⟨Z3204,Z6753,Z3204,Z3204⟩⟩,⟨⟨(R u32 Z774 32),Z4670,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1596,(R Z5190 u124 124),Z1596,Z1596⟩,⟨(R u64 Z2457 64),Z5831,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3471,Z6937,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3757,(R Z7431 u111 111),(R u68 Z171 68)⟩,⟨Z1076,(R (R Z4839 u78 78) u106 106),Z1076,Z1076⟩,⟨(R u53 Z1879 53),Z5481,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),Z6214,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4029 u78 78),Z7810,(R u65 Z421 65)⟩,⟨(R Z1229 u96 96),Z4960,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2126 121),Z5586,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2942 121),Z6556,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u13 Z655 13),Z4512,(R u13 Z655 13),(R u13 Z655 13)⟩,⟨Z1469,Z5095,Z1469,Z1469⟩,⟨Z2355,(R Z5760 u106 106),Z2355,Z2355⟩,⟨(R u64 Z3267 64),Z6795,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4727 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5230,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5860 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3534,(R Z7028 u111 111),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,Z7124,(R u65 Z24 65)⟩,⟨Z948,(R Z4754 u78 78),Z948,Z948⟩,⟨Z1706,Z5283,Z1706,Z1706⟩,⟨Z2635,Z6002,Z2635,Z2635⟩⟩,⟨⟨Z270,Z3809,Z7508,Z270⟩,⟨Z1121,(R (R Z4866 u78 78) u106 106),Z1121,Z1121⟩,⟨(R u104 Z1954 104),Z5523,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2819 53),Z6362,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z529,Z4114,Z529,Z529⟩,⟨(R u90 Z1328 90),Z5000,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2215,(R Z5684 u124 124),Z2215,Z2215⟩,⟨(R u57 Z3011 57),Z6674,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z712,(R Z4582 u106 106),Z712,Z712⟩,⟨(R u90 Z1531 90),(R Z5150 u106 106),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R Z2398 u78 78),Z5791,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3352,Z6837,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3674,Z7195,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R Z4777 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1789,(R Z5421 u106 106),Z1789,Z1789⟩,⟨(R u120 Z2693 120),Z6066,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z327,Z3868,(R Z7682 u111 111),Z327⟩,⟨Z1156,(R (R Z4886 u78 78) u124 124),Z1156,Z1156⟩,⟨(R u104 Z2004 104),(R Z5546 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R Z6438 u111 111),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u4 Z560 4),Z4234,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1363,Z5024,Z1363,Z1363⟩,⟨Z2254,(R Z5715 u106 106),Z2254,Z2254⟩,⟨Z3076,Z6736,Z3076,Z3076⟩⟩,⟨⟨(R Z752 u77 77),Z4622,(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1565,Z5172,Z1565,Z1565⟩,⟨Z2415,Z5816,Z2415,Z2415⟩,⟨Z3427,(R Z6878 u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3725,Z7274,(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),(R Z4812 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1848 68),Z5462,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),Z6156,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z3982 u78 78),(R Z7763 u111 111),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1181,Z4919,Z1181,Z1181⟩,⟨(R u104 Z2071 104),(R Z5569 u124 124),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2930 121),Z6513,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u13 Z603 13),(R Z4410 u124 124),(R u13 Z603 13),(R u13 Z603 13)⟩,⟨Z1392,(R Z5048 u124 124),Z1392,Z1392⟩,⟨(R Z2342 u111 111),Z5738,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3208 u128 128),(R Z6761 u111 111),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4676,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1600 u96 96),Z5214,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u64 Z2464 64),(R Z5840 u124 124),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3491,Z6955,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z175,Z3778,(R Z7441 u111 111),Z175⟩,⟨Z1093,(R Z4844 u78 78),Z1093,Z1093⟩,⟨(R u117 Z1905 117),Z5487,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2761 53),Z6294,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4040 u78 78) u124 124),(R Z7827 u111 111),(R Z436 u77 77)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4967,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2147,(R Z5663 u106 106),Z2147,Z2147⟩,⟨Z2946,Z6582,Z2946,Z2946⟩⟩,⟨⟨(R u13 Z659 13),Z4526,(R u13 Z659 13),(R u13 Z659 13)⟩,⟨Z1495,Z5101,Z1495,Z1495⟩,⟨Z2359,(R (R Z5765 u106 106) u124 124),Z2359,Z2359⟩,⟨(R u64 (R u32 Z3274 32) 64),Z6813,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩,⟨⟨(R Z885 u26 26),Z4731,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z5248 u106 106),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5867 u124 124),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3540,Z7049,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3619,Z7137,(R u65 Z29 65)⟩,⟨Z961,(R Z4761 u78 78),Z961,Z961⟩,⟨Z1723,Z5291,Z1723,Z1723⟩,⟨Z2660,Z6014,Z2660,Z2660⟩⟩,⟨⟨(R Z280 u78 78),Z3835,(R Z7536 u111 111),(R Z280 u78 78)⟩,⟨Z1125,(R Z4871 u78 78),Z1125,Z1125⟩,⟨(R u104 Z1963 104),(R Z5529 u124 124),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6382,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z538,Z4154,Z538,Z538⟩,⟨(R u90 Z1335 90),(R Z5009 u124 124),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2224,(R Z5690 u124 124),Z2224,Z2224⟩,⟨(R u57 Z3015 57),(R Z6690 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u13 Z717 13),Z4590,(R u13 Z717 13),(R u13 Z717 13)⟩,⟨Z1553,Z5157,Z1553,Z1553⟩,⟨Z2403,Z5796,Z2403,Z2403⟩,⟨Z3359,Z6844,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3680,Z7234,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R Z4782 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1813,Z5426,Z1813,Z1813⟩,⟨(R u120 Z2705 120),Z6086,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z332,Z3876,(R Z7715 u111 111),Z332⟩,⟨Z1161,(R Z4893 u78 78),Z1161,Z1161⟩,⟨Z2016,Z5551,Z2016,Z2016⟩,⟨(R u57 Z2916 57),Z6458,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4314,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1367,Z5029,Z1367,Z1367⟩,⟨Z2273,Z5719,Z2273,Z2273⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6740,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z756 u111 111),Z4645,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1572,Z5177,Z1572,Z1572⟩,⟨Z2419,Z5821,Z2419,Z2419⟩,⟨Z3443,Z6886,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3733,(R Z7287 u111 111),(R u68 Z163 68)⟩,⟨(R u117 Z1058 117),(R Z4817 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5471 u106 106),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2743 117),Z6178,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z3996 u78 78),(R Z7773 u111 111),(R u68 Z377 68)⟩,⟨(R Z1205 u56 56),Z4929,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u104 Z2078 104),(R Z5574 u124 124),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2934 121),(R Z6521 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u13 Z615 13),Z4480,(R u13 Z615 13),(R u13 Z615 13)⟩,⟨(R u32 Z1400 32),Z5056,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2347 u77 77) u111 111),Z5745,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3237,Z6781,Z3237,Z3237⟩⟩,⟨⟨(R Z809 u96 96),Z4691,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1604 u96 96),Z5220,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u64 Z2473 64),Z5845,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3500,(R Z6979 u111 111),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3786,Z7456,(R u65 Z202 65)⟩,⟨Z1103,(R (R Z4849 u78 78) u106 106),Z1103,Z1103⟩,⟨(R u117 Z1914 117),Z5494,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6310,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z462,Z4062,Z462,Z462⟩,⟨(R u121 Z1274 121),Z4971,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2154,(R Z5667 u106 106),Z2154,Z2154⟩,⟨(R u57 Z2951 57),(R Z6590 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z663,(R Z4544 u124 124),Z663,Z663⟩,⟨(R Z1499 u77 77),Z5108,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2363,(R Z5769 u106 106),Z2363,Z2363⟩,⟨(R u64 (R u32 Z3283 32) 64),Z6818,(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩,⟨⟨(R u90 Z895 90),(R Z4737 u78 78),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u32 Z1623 32),Z5260,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2579,Z5958,Z2579,Z2579⟩,⟨Z3547,Z7071,Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27649 ok27649)
