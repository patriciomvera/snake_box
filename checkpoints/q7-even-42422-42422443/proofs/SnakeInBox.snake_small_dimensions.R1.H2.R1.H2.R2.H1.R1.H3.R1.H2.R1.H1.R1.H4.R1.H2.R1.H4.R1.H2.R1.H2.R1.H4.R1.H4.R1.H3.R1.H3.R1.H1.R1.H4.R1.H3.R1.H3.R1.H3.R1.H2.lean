import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s25114 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 927837185984806919) (lf 90119) (lf 90119)) (node (lf 53328528777233) (lf 117656066654294) (lf 53328528777233) (lf 53328528777233)) (node (lf 98530627489893313900199942) (lf 6936651393026784149524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 974965)) (node (node (lf 1006739467) (lf 8926494816) (lf 1006739467) (lf 1006739467)) (node (lf 3959791659) (lf 1022408384810631188) (lf 3959791659) (lf 3959791659)) (node (lf 12322920480632667160590) (lf 8560136011600552755226) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 3227913)) (node (node (lf 14027071633) (lf 117655797940252) (lf 14027071633) (lf 14027071633)) (node (lf 1450159) (lf 1022424878559035428) (lf 1450159) (lf 1450159)) (node (lf 122609976533143) (lf 1044957170481561638) (lf 122609976533143) (lf 122609976533143)) (lf 3547567)) (node (node (lf 50029859676187) (lf 963865986091106350) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638576115739) (lf 5903597691702104670220) (lf 34638576115739) (lf 34638576115739)) (lf 66527500755017) (lf 3408255))) (node (node (node (lf 1335435) (lf 98964972765236) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 8456732768) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 999889287162134548) (lf 1646665) (lf 1646665)) (lf 2056419)) (node (node (lf 81000833945388945089052676) (lf 86868129726492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926672416781) (lf 1022407285433204758) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297806) (lf 6936768493214165762080) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3227925)) (node (node (lf 7748434236364146507923) (lf 126452159528988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 124806381420592) (lf 1466515) (lf 1466515)) (node (lf 14564384921) (lf 8560136028093227171896) (lf 14564384921) (lf 14564384921)) (lf 3342673)) (node (node (lf 33537319477275) (lf 963869282746941492) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064438813) (lf 6936669403027247153164) (lf 33539064438813) (lf 33539064438813)) (lf 1958125) (lf 112155286536199))) (node (node (node (lf 188423) (lf 102262903357447) (lf 188423) (lf 188423)) (node (lf 10847144904496058220550) (lf 124803965501452) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012101) (lf 999907978860085268) (lf 15638012101) (lf 15638012101)) (lf 8121147495)) (node (node (lf 96216999387275) (lf 95665833492508) (lf 96216999387275) (lf 96216999387275)) (node (lf 6936768500368374268044) (lf 1022413882771505178) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12470404365078690807826) (lf 999917875270189088) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3277089)) (node (node (lf 10671562903) (lf 963857188387471390) (lf 10671562903) (lf 10671562903)) (node (lf 103915996881045) (lf 1022424880169648188) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967029966) (lf 122059749982270) (lf 14967029966) (lf 14967029966)) (lf 3318163)) (node (node (lf 4093878293) (lf 102262903619642) (lf 4093878293) (lf 4093878293)) (node (lf 1432179320012783646) (lf 122055186432012) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 8389501029) (lf 8926494748))) (node (node (node (lf 1187975) (lf 1035945571099918422) (lf 1187975) (lf 1187975)) (node (lf 7046766629) (lf 1022408384407977998) (lf 7046766629) (lf 7046766629)) (node (lf 5436448781) (lf 999906879482658838) (lf 5436448781) (lf 5436448781)) (lf 1007707)) (node (node (lf 3288473615) (lf 112156226453532) (lf 3288473615) (lf 3288473615)) (node (lf 131403384938639) (lf 1022420480244023328) (lf 131403384938639) (lf 131403384938639)) (node (lf 134154513055892) (lf 999907979933827108) (lf 134154513055892) (lf 134154513055892)) (lf 3309873)) (node (node (lf 3825475609) (lf 94564711612460) (lf 3825475609) (lf 3825475609)) (node (lf 1107986675349635222) (lf 1044959921273897028) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 107598678076773038304280644) (lf 3424627)) (node (node (lf 88521357582479) (lf 1035940072803582028) (lf 88521357582479) (lf 88521357582479)) (node (lf 13624713411) (lf 7969714093854136991758) (lf 13624713411) (lf 13624713411)) (lf 16040911055) (lf 783720902222528556)))) (node (node (node (node (lf 155659) (lf 95666437881902) (lf 155659) (lf 155659)) (node (lf 10625756950164884652048) (lf 8322285658) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 118211393167559) (lf 999883789603913748) (lf 118211393167559) (lf 118211393167559)) (lf 974899)) (node (node (lf 10403029131) (lf 8456503303) (lf 10403029131) (lf 10403029131)) (node (lf 12550774955) (lf 124804502372372) (lf 12550774955) (lf 12550774955)) (node (lf 114912858267791) (lf 7969930273233320935450) (lf 114912858267791) (lf 114912858267791)) (lf 3178765)) (node (node (lf 1543675923) (lf 6711623708) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 124809469263908) (lf 11879686289) (lf 11879686289)) (node (lf 8191327264458147414166) (lf 999902483180912688) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293509)) (node (node (lf 50031738707979) (lf 1035923578652721198) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178115550791936065562) (lf 5682263784414951669772) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 15638257865) (lf 3539327))) (node (node (node (lf 1597603) (lf 98964972994612) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 126452293927014) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028807) (lf 6936804515414115024916) (lf 7047028807) (lf 7047028807)) (lf 1859763)) (node (node (lf 112711552835723) (lf 810742494416699420) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390292621) (lf 1022420479572934678) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292552) (lf 6936804522011184791584) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 3211543)) (node (node (lf 10182836929063844724740) (lf 8456732700) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538661834789) (lf 1022435874480783408) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510305357) (lf 999913478834225208) (lf 6510305357) (lf 6510305357)) (lf 3473751)) (node (node (lf 1946378261) (lf 98964368785460) (lf 1946378261) (lf 1946378261)) (node (lf 68723570810925) (lf 6936696424625011425292) (lf 68723570810925) (lf 68723570810925)) (lf 1941675) (lf 6040027141))) (node (node (node (lf 1237127) (lf 112159112331340) (lf 1237127) (lf 1237127)) (node (lf 11745419427) (lf 1022435872064864268) (lf 11745419427) (lf 11745419427)) (node (lf 5302231115) (lf 5903651740395191353366) (lf 5302231115) (lf 5302231115)) (lf 7986798679)) (node (node (lf 96217938911371) (lf 98962757812252) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709974640019669132) (lf 137999044558874) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134467) (lf 6936768495413189017636) (lf 14430134467) (lf 14430134467)) (lf 3227941)) (node (node (lf 118208171532435) (lf 86869740879902) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002839869819446395028) (lf 122058407960636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609909481630) (lf 999917877686108228) (lf 122609909481630) (lf 122609909481630)) (lf 3457381)) (node (node (lf 18144022454287) (lf 102263037886522) (lf 18144022454287) (lf 18144022454287)) (node (lf 1548473) (lf 999917873928011788) (lf 1548473) (lf 1548473)) (lf 7315497005) (lf 783713199668314119))) (node (node (node (lf 1187973) (lf 9060483162) (lf 1187973) (lf 1187973)) (node (lf 11342766245) (lf 124804099719182) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 6936696432321592819738) (lf 114912724033677) (lf 114912724033677)) (lf 1720444884832141422)) (node (node (lf 5435957261) (lf 112158239719452) (lf 5435957261) (lf 5435957261)) (node (lf 1071953480082866318) (lf 1022425977802244128) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 12618104419557713788998) (lf 6789194543922755797030) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3227961)) (node (node (lf 10805780631) (lf 94566456492076) (lf 10805780631) (lf 10805780631)) (node (lf 1405154423310975000) (lf 138003609075782) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 57731273252903) (lf 3408249)) (node (node (lf 122606218076311) (lf 1035941170838765646) (lf 122606218076311) (lf 122606218076311)) (node (lf 1613893) (lf 999890386271125518) (lf 1613893) (lf 1613893)) (lf 16040927441) (lf 918828890909671468)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95666438111278) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829777) (lf 126452159529050) (lf 10805829777) (lf 10805829777)) (node (lf 127007486173379) (lf 6936696429023057936404) (lf 127007486173379) (lf 127007486173379)) (lf 2056437)) (node (node (lf 11476787339) (lf 8926494820) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 1022435872601735188) (lf 11745452171) (lf 11745452171)) (node (lf 113813078204559) (lf 6789140497428692369440) (lf 113813078204559) (lf 113813078204559)) (lf 3293453)) (node (node (lf 10134659219) (lf 8456454172) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 124805710331942) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 7969930285327948841008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260743)) (node (node (lf 837756402512576650) (lf 95665834098734) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1126003273486450842) (lf 6936642381429482881036) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 893027) (lf 126452897726469))) (node (node (node (lf 303109) (lf 963872580610506759) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 1022399588180606988) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047094345) (lf 8560117993903508357140) (lf 7047094345) (lf 7047094345)) (lf 8389599349)) (node (node (lf 7527046280383705464964) (lf 94564442800156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 1022435872735952918) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632368042000) (lf 999902482107170848) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3326231)) (node (node (lf 12147957909) (lf 774706005379743774) (lf 12147957909) (lf 12147957909)) (node (lf 31339638464533) (lf 1022420481854636088) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107537437) (lf 1044938474622795836) (lf 6107537437) (lf 6107537437)) (lf 3277145)) (node (node (lf 18143888187405) (lf 98964368982068) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107381) (lf 7969732107153134878732) (lf 12685107381) (lf 12685107381)) (lf 1958059) (lf 8926265372))) (node (node (node (lf 204807) (lf 1035940073541779532) (lf 204807) (lf 204807)) (node (lf 8486285992611741450374) (lf 1022398488803180558) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980291) (lf 999887088273063958) (lf 13758980291) (lf 13758980291)) (lf 66527500640313)) (node (node (lf 6420178585566483398790) (lf 102260621656092) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 1022435873004388378) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443449541) (lf 7674674287159932289060) (lf 16443449541) (lf 16443449541)) (lf 3211559)) (node (node (lf 1253401) (lf 6862999537914772619308) (lf 1253401) (lf 1253401)) (node (lf 12416606359) (lf 124807723647038) (lf 12416606359) (lf 12416606359)) (node (lf 53332287299617) (lf 8560262142076933308496) (lf 53332287299617) (lf 53332287299617)) (lf 3309929)) (node (node (lf 34636831121423) (lf 102263038115898) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416589985) (lf 999880490666328078) (lf 12416589985) (lf 12416589985)) (lf 8523735143) (lf 86870344810526))) (node (node (node (lf 1253521) (lf 9060712538) (lf 1253521) (lf 1253521)) (node (lf 11879653541) (lf 1022435872199081998) (lf 11879653541) (lf 11879653541)) (node (lf 936861435992506508) (lf 999889287564787738) (lf 936861435992506508) (lf 936861435992506508)) (lf 14093884496544902529086)) (node (node (lf 9731956877) (lf 113256140750876) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 124809469231136) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748119) (lf 8560118003799113007142) (lf 119311441748119) (lf 119311441748119)) (lf 3391803)) (node (node (lf 12416393365) (lf 810743598894448686) (lf 12416393365) (lf 12416393365)) (node (lf 1515701) (lf 138003609157712) (lf 1515701) (lf 1515701)) (lf 128108608413863) (lf 3219847)) (node (node (lf 8191075032088930599054) (lf 117654187360342) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 112713432342723) (lf 7674692289463813898254) (lf 112713432342723) (lf 112713432342723)) (lf 15906709681) (lf 94566926286892)))) (node (node (node (node (lf 1138823) (lf 918833288956182580) (lf 1138823) (lf 1138823)) (node (lf 11208532131) (lf 8456536160) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 6936714443421567451156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2056439)) (node (node (lf 7453250302387237781643) (lf 8926511228) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417261) (lf 1022401787874983958) (lf 1417261) (lf 1417261)) (node (lf 131406606491791) (lf 999889287967440928) (lf 131406606491791) (lf 131406606491791)) (lf 3293455)) (node (node (lf 10403111059) (lf 8322285596) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 124809469280294) (lf 12148170915) (lf 12148170915)) (node (lf 12691792317210438467608) (lf 846777889176649784) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3178833)) (node (node (lf 102264984453258) (lf 837768495059386420) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548349) (lf 5903633720499123699724) (lf 1548349) (lf 1548349)) (lf 909355) (lf 95666437472284))) (node (node (node (lf 1351813) (lf 102261024309255) (lf 1351813) (lf 1351813)) (node (lf 810742502202318980) (lf 1022408384273760268) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14564270279) (lf 999902481301864468) (lf 14564270279) (lf 14564270279)) (lf 8389566517)) (node (node (lf 43433863553039) (lf 94566456066076) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915460010125) (lf 1022405086678351898) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432137) (lf 999906880153747488) (lf 14027432137) (lf 14027432137)) (lf 3277083)) (node (node (lf 84023517438318590189256710) (lf 810734802667208734) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996995733) (lf 1022435875017654328) (lf 103915996995733) (lf 103915996995733)) (node (lf 8389402653) (lf 1044957171957956668) (lf 8389402653) (lf 8389402653)) (lf 3391835)) (node (node (lf 2214830093) (lf 963872580879171642) (lf 2214830093) (lf 2214830093)) (node (lf 34638576082975) (lf 999895883695128588) (lf 34638576082975) (lf 34638576082975)) (lf 2056363) (lf 126450682527751))) (node (node (node (lf 335889) (lf 113258623877198) (lf 335889) (lf 335889)) (node (lf 3825541159) (lf 1130488178395004942) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 999895884366217238) (lf 1679437) (lf 1679437)) (lf 13872496543862660726840)) (node (node (lf 7600842271574514024582) (lf 102262634922012) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524510351) (lf 1022407286104293408) (lf 97318524510351) (lf 97318524510351)) (node (lf 134154915823812) (lf 999902482375606308) (lf 134154915823812) (lf 134154915823812)) (lf 3178801)) (node (node (lf 5972893719) (lf 837764095133827116) (lf 5972893719) (lf 5972893719)) (node (lf 16577257623) (lf 16846143550) (lf 16577257623) (lf 16577257623)) (lf 1892579) (lf 3285391)) (node (node (lf 34636696838159) (lf 927853681746493516) (lf 34636696838159) (lf 34636696838159)) (node (lf 103366442483872) (lf 999883789201260558) (lf 103366442483872) (lf 103366442483872)) (lf 7449731119) (lf 86870345089054))) (node (node (node (lf 1646745) (lf 9060515936) (lf 1646745) (lf 1646745)) (node (lf 15637815465) (lf 1022399588717477908) (lf 15637815465) (lf 15637815465)) (node (lf 1062963875027648652) (lf 6936804518712649908250) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3514795)) (node (node (lf 10805715085) (lf 113258019799068) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 1022413883442593828) (lf 11879702701) (lf 11879702701)) (node (lf 119311441649815) (lf 999907980068044838) (lf 119311441649815) (lf 119311441649815)) (lf 3309885)) (node (node (lf 14564139161) (lf 918829989817319470) (lf 14564139161) (lf 14564139161)) (node (lf 12416622761) (lf 1044959922616074328) (lf 12416622761) (lf 12416622761)) (lf 9076870068535266394278) (lf 3441021)) (node (node (lf 999886538786652302) (lf 1035945568885276758) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 7969930266636251168782) (lf 1630279) (lf 1630279)) (lf 1908913) (lf 810743599364210734))))) (node (node (node (node (node (lf 155655) (lf 963865983540641799) (lf 155655) (lf 155655)) (node (lf 10625473221738958618640) (lf 6711672922) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 98531217785703672605851654) (lf 5903651739295679725588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 958547)) (node (node (lf 1812045835) (lf 8322285575) (lf 1812045835) (lf 1812045835)) (node (lf 3959808043) (lf 1022413882368851988) (lf 3959808043) (lf 3959808043)) (node (lf 114912858300615) (lf 122056125956122) (lf 114912858300615) (lf 114912858300615)) (lf 3260681)) (node (node (lf 14027202705) (lf 117656066375708) (lf 14027202705) (lf 14027202705)) (node (lf 11879702673) (lf 1022425978070679588) (lf 11879702673) (lf 11879702673)) (node (lf 135804653068439) (lf 6936804530807277813808) (lf 135804653068439) (lf 135804653068439)) (lf 3178821)) (node (node (lf 32437539397643) (lf 95663954804782) (lf 32437539397643) (lf 32437539397643)) (node (lf 94905178124558541550665770) (lf 6493893502061884063756) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 66527500754985) (lf 3441023))) (node (node (node (lf 1597579) (lf 98964972798004) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 126451891093604) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 6789194534027151147028) (lf 4899528773) (lf 4899528773)) (lf 2056403)) (node (node (lf 81000834017446539126980612) (lf 1035914782559158300) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538124849165) (lf 1022408384944848918) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125265038) (lf 7674638256163890004000) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3277077)) (node (node (lf 1220629) (lf 126452293746716) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 1022424879364341808) (lf 12550824099) (lf 12550824099)) (node (lf 119311374549144) (lf 122058139222072) (lf 119311374549144) (lf 119311374549144)) (lf 3162451)) (node (node (lf 2214830107) (lf 98962489688116) (lf 2214830107) (lf 2214830107)) (node (lf 68723570860077) (lf 999883789067042828) (lf 68723570860077) (lf 68723570860077)) (lf 1941731) (lf 112159246352412))) (node (node (node (lf 319495) (lf 102263037575175) (lf 319495) (lf 319495)) (node (lf 10847144907794660253702) (lf 1022424876948422668) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564335817) (lf 999913476418306068) (lf 14564335817) (lf 14564335817)) (lf 8121147479)) (node (node (lf 96217938927759) (lf 837768490630152220) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709976289488486564) (lf 1022418280818081818) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761491) (lf 8560262115688654241824) (lf 1761491) (lf 1761491)) (lf 3326241)) (node (node (lf 118208171548823) (lf 86867861782558) (lf 118208171548823) (lf 118208171548823)) (node (lf 6936804533563976614036) (lf 1022425979681292348) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609909481630) (lf 122060286918718) (lf 122609909481630) (lf 122609909481630)) (lf 3490145)) (node (node (lf 4093878285) (lf 102261293056058) (lf 4093878285) (lf 4093878285)) (node (lf 1432213954964602910) (lf 999906878811570188) (lf 1432213954964602910) (lf 1432213954964602910)) (lf 7315693613) (lf 8321728519))) (node (node (node (lf 1253511) (lf 117656804851798) (lf 1253511) (lf 1253511)) (node (lf 3825606697) (lf 1022413881966198798) (lf 3825606697) (lf 3825606697)) (node (lf 5167947789) (lf 999907978994302998) (lf 5167947789) (lf 5167947789)) (lf 1007675)) (node (node (lf 5435957263) (lf 112156629106716) (lf 5435957263) (lf 5435957263)) (node (lf 792729753094504590) (lf 1130506871300915232) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 134154915709076) (lf 999913477492047908) (lf 134154915709076) (lf 134154915709076)) (lf 3424565)) (node (node (lf 5972959257) (lf 94566322225196) (lf 5972959257) (lf 5972959257)) (node (lf 135252279607446) (lf 1022431477910601798) (lf 135252279607446) (lf 135252279607446)) (lf 107598678076773038304280612) (lf 3473779)) (node (node (lf 122606352326807) (lf 112158508515404) (lf 122606352326807) (lf 122606352326807)) (node (lf 13624729795) (lf 999887087736193038) (lf 13624729795) (lf 13624729795)) (lf 16040911023) (lf 810742499852582956)))) (node (node (node (node (lf 286731) (lf 95663954444295) (lf 286731) (lf 286731)) (node (lf 10625756950164884619280) (lf 8456503386) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 127007486189767) (lf 6051252713483388846100) (lf 127007486189767) (lf 127007486189767)) (lf 679987)) (node (node (lf 11476770955) (lf 126452763508836) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 1022424877485293588) (lf 11611234443) (lf 11611234443)) (node (lf 122609573945487) (lf 999913476820959258) (lf 122609573945487) (lf 122609573945487)) (lf 3195149)) (node (node (lf 1812111379) (lf 126450683035676) (lf 1812111379) (lf 1812111379)) (node (lf 1450157) (lf 1044959919126413348) (lf 1450157) (lf 1450157)) (node (lf 9076798002144061571222) (lf 8560136023695180660784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3342661)) (node (node (lf 85231410240267290920763402) (lf 95665833902126) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 94905178124557991190806554) (lf 5903624713299868942348) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 15638257833) (lf 95666437472263))) (node (node (node (lf 7158066364012550996100) (lf 98964973010996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 8456732792) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 828743699457835028) (lf 5973286981) (lf 5973286981)) (lf 1728691)) (node (node (lf 112711552868493) (lf 837764092583575580) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059301) (lf 1022424877619511318) (lf 103915460059301) (lf 103915460059301)) (node (lf 101553310987325458780586000) (lf 999900283083882528) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227927)) (node (node (lf 10182836931263069331460) (lf 6420241643651337650206) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 29140480991253) (lf 124809469362224) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389402715) (lf 999917876880801848) (lf 8389402715) (lf 8389402715)) (lf 3490135)) (node (node (lf 33537051025421) (lf 98964503003188) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810909) (lf 720652910354235404) (lf 68723570810909) (lf 68723570810909)) (lf 1958115) (lf 8926216220))) (node (node (node (lf 1368199) (lf 112156897542151) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 124809469067276) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107537483) (lf 6936669408524805292054) (lf 6107537483) (lf 6107537483)) (lf 16577781975)) (node (node (lf 113810124955787) (lf 98964099989532) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707709976289488437388) (lf 1022424877887946778) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 999895885305741348) (lf 14430134419) (lf 14430134419)) (lf 3260709)) (node (node (lf 14429642899) (lf 1035914782559731742) (lf 14429642899) (lf 14429642899)) (node (lf 9002857884217955877012) (lf 124809469460540) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288977) (lf 999917877820325958) (lf 6510288977) (lf 6510288977)) (lf 3408231)) (node (node (lf 34636831121435) (lf 1035930175722520634) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685025441) (lf 1044957168736731148) (lf 12685025441) (lf 12685025441)) (lf 1941709) (lf 810734797835190279))) (node (node (node (lf 1253509) (lf 8926298202) (lf 1253509) (lf 1253509)) (node (lf 11879653543) (lf 1022424877082640398) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323533) (lf 7674566195271317061658) (lf 130306155323533) (lf 130306155323533)) (lf 14093884496544902529086)) (node (node (lf 3288604689) (lf 112158508154908) (lf 3288604689) (lf 3288604689)) (node (lf 1071953480082833550) (lf 1022431475360464928) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12618104419557713788950) (lf 999895885439959078) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3277113)) (node (node (lf 12416393367) (lf 94566322307116) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 1044959921408114758) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 108203214782563847118798918) (lf 3424633)) (node (node (lf 122606218076303) (lf 113258019946574) (lf 122606218076303) (lf 122606218076303)) (node (lf 11953832472922519257092) (lf 999895883829346318) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1958097) (lf 918828887084204039)))) (node (node (node (node (lf 1138821) (lf 95665833492487) (lf 1138821) (lf 1138821)) (node (lf 88521290481808) (lf 8322482266) (lf 88521290481808) (lf 88521290481808)) (node (lf 127008023044291) (lf 720657308400746516) (lf 127008023044291) (lf 127008023044291)) (lf 2007267)) (node (node (lf 13624270987) (lf 126452763689062) (lf 13624270987) (lf 13624270987)) (node (lf 12550758563) (lf 124809469132820) (lf 12550758563) (lf 12550758563)) (node (lf 122609439694991) (lf 6936714450018637217824) (lf 122609439694991) (lf 122609439694991)) (lf 3162383)) (node (node (lf 10403094675) (lf 6711672860) (lf 10403094675) (lf 10403094675)) (node (lf 3959840787) (lf 1022425978204897318) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 999913478297354288) (lf 1777753) (lf 1777753)) (lf 3293511)) (node (node (lf 86871821664394) (lf 95665968316462) (lf 86871821664394) (lf 86871821664394)) (node (lf 1126003273486385306) (lf 666609714825691148) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 893003) (lf 8926511111))) (node (node (node (lf 565253) (lf 102263507599418) (lf 565253) (lf 565253)) (node (lf 774711505958748292) (lf 1022401787203895308) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7047159881) (lf 846758097967349780) (lf 7047159881) (lf 7047159881)) (lf 8121131109)) (node (node (lf 918828891447050372) (lf 94564711235612) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390243469) (lf 124809469149206) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448525) (lf 936836688792502304) (lf 14027448525) (lf 14027448525)) (lf 3162395)) (node (node (lf 810731505810817156) (lf 774706005648179230) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661720085) (lf 1022424879901212728) (lf 33538661720085) (lf 33538661720085)) (node (lf 8389353501) (lf 7969930291925018607676) (lf 8389353501) (lf 8389353501)) (lf 3293529)) (node (node (lf 33537319477269) (lf 98964503199796) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685107373) (lf 999889286625263628) (lf 12685107373) (lf 12685107373)) (lf 1859787) (lf 9060483100))) (node (node (node (lf 335879) (lf 112159112495180) (lf 335879) (lf 335879)) (node (lf 1384489) (lf 1022399588314824718) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 999889287296352278) (lf 13758980235) (lf 13758980235)) (lf 13872496543863466164312)) (node (node (lf 7600770206283894702214) (lf 102261024309276) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637904994319) (lf 124809469181978) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564237461) (lf 846766894060372004) (lf 14564237461) (lf 14564237461)) (lf 3227943)) (node (node (lf 1677910037) (lf 810742497369554988) (lf 1677910037) (lf 1677910037)) (node (lf 12416508055) (lf 124808529051710) (lf 12416508055) (lf 12416508055)) (node (lf 1585320401054597152) (lf 1044957173837004888) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3359083)) (node (node (lf 17044242358287) (lf 927853679464792140) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 6936651389728249266190) (lf 1515697) (lf 1515697)) (lf 7449927759) (lf 86867458637831))) (node (node (node (lf 1384593) (lf 8926511194) (lf 1384593) (lf 1384593)) (node (lf 12416524453) (lf 124809469083662) (lf 12416524453) (lf 12416524453)) (node (lf 8707800064226900869260) (lf 999890387076431898) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3195139)) (node (node (lf 10805715087) (lf 113256409186332) (lf 10805715087) (lf 10805715087)) (node (lf 1369121227842879504) (lf 138003608764448) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 122610110881991) (lf 999902482509824038) (lf 122610110881991) (lf 122610110881991)) (lf 3440955)) (node (node (lf 14563877013) (lf 837765194242801710) (lf 14563877013) (lf 14563877013)) (node (lf 12416622761) (lf 1044959922079203408) (lf 12416622761) (lf 12416622761)) (lf 131407143297191) (lf 3375485)) (node (node (lf 999887088878043286) (lf 117655797973078) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 13758931139) (lf 999902480899211278) (lf 13758931139) (lf 13758931139)) (lf 1941681) (lf 94564711235591)))) (node (node (node (node (lf 1204359) (lf 927840488345157684) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 126452159529056) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 738671706910261268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2023651)) (node (node (lf 1155085) (lf 837756396002066460) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 1130488178931875862) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125297862) (lf 7674593220167616217120) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3326223)) (node (node (lf 14161207443) (lf 8456503324) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 138003608813606) (lf 12148170899) (lf 12148170899)) (node (lf 12691900403601495359512) (lf 7674692312553558081592) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3244369)) (node (node (lf 837756402512576650) (lf 837768495193604148) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064504365) (lf 999881590043754508) (lf 33539064504365) (lf 33539064504365)) (lf 811051) (lf 98964972404764))) (node (node (node (lf 1613957) (lf 102263507681338) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 1022413881831981068) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 8560136008302017871892) (lf 15638012103) (lf 15638012103)) (lf 7852564533)) (node (node (lf 81604190059559036492267526) (lf 927837185984806940) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304812884133) (lf 1130491477735243802) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027432081) (lf 999907979665391648) (lf 14027432081) (lf 14027432081)) (lf 3178785)) (node (node (lf 10256777027746147745798) (lf 837756398552432670) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916265447589) (lf 124809469427768) (lf 103916265447589) (lf 103916265447589)) (node (lf 8389238813) (lf 122058944577598) (lf 8389238813) (lf 8389238813)) (lf 3440987)) (node (node (lf 4093911069) (lf 102261024571450) (lf 4093911069) (lf 4093911069)) (node (lf 69823216705583) (lf 999900281741705228) (lf 69823216705583) (lf 69823216705583)) (lf 1663147) (lf 126452897726492))) (node (node (node (lf 598033) (lf 113258623926350) (lf 598033) (lf 598033)) (node (lf 7046766631) (lf 1022405085873045518) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 999902481436082198) (lf 42336231399437) (lf 42336231399437)) (lf 13872496542763149099064)) (node (node (lf 1187857) (lf 102262903357468) (lf 1187857) (lf 1187857)) (node (lf 97318524477583) (lf 1022408385615937568) (lf 97318524477583) (lf 97318524477583)) (node (lf 118761350267028) (lf 8560136017098110894116) (lf 118761350267028) (lf 118761350267028)) (lf 3211569)) (node (node (lf 2214797333) (lf 837764097012875308) (lf 2214797333) (lf 2214797333)) (node (lf 101167016493206) (lf 127558583386174) (lf 101167016493206) (lf 101167016493206)) (lf 1859779) (lf 3482023)) (node (node (lf 88521357615255) (lf 112156629221452) (lf 88521357615255) (lf 88521357615255)) (node (lf 4765294659) (lf 6493974567954688507918) (lf 4765294659) (lf 4765294659)) (lf 1958119) (lf 86869740339207))) (node (node (node (lf 1646761) (lf 126452763508832) (lf 1646761) (lf 1646761)) (node (lf 15637881001) (lf 1022401787740766228) (lf 15637881001) (lf 15637881001)) (node (lf 1695823) (lf 999900282681229338) (lf 1695823) (lf 1695823)) (lf 3383707)) (node (node (lf 11879456909) (lf 117653784674332) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 1022418281489170468) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631447) (lf 7969930279830390702118) (lf 122609976631447) (lf 122609976631447)) (lf 3162431)) (node (node (lf 7969822190145161576596) (lf 927837186790375470) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622745) (lf 127558584352872) (lf 12416622745) (lf 12416622745)) (lf 9076870067985174806694) (lf 3473789)) (node (node (lf 1318945) (lf 117656066457686) (lf 1318945) (lf 1318945)) (node (lf 56630151028807) (lf 999913476015652878) (lf 56630151028807) (lf 56630151028807)) (lf 15638077617) (lf 837765197128482862))))) (node (node (node (node (node (lf 286727) (lf 95666437832750) (lf 286727) (lf 286727)) (node (lf 87046200935750735069642768) (lf 126450683084890) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217821732469624815622) (lf 6789095454835348815892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 958515)) (node (node (lf 1812062219) (lf 9060712544) (lf 1812062219) (lf 1812062219)) (node (lf 11745468587) (lf 1022418280415428628) (lf 11745468587) (lf 11745468587)) (node (lf 114912858300559) (lf 999906879751094298) (lf 114912858300559) (lf 114912858300559)) (lf 3293449)) (node (node (lf 7674638256168252850316) (lf 117656200593436) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879686313) (lf 1022431475628900388) (lf 11879686313) (lf 11879686313)) (node (lf 135804116066455) (lf 999900284157624368) (lf 135804116066455) (lf 135804116066455)) (lf 3195205)) (node (node (lf 50031738724379) (lf 95665565417518) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665754) (lf 6936615359831718608908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 66527500738601) (lf 3473791))) (node (node (node (lf 1335443) (lf 1035926879402246196) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 8456732772) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416071) (lf 6936768486617095995412) (lf 5436416071) (lf 5436416071)) (lf 2056371)) (node (node (lf 81000834017453136196747268) (lf 86869471903772) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90673421238059478307651620) (lf 1022413882503069718) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092016033906830) (lf 7969786161343779700768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3293461)) (node (node (lf 83417800140907063963435012) (lf 8322482204) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824083) (lf 1022425978875985968) (lf 12550824083) (lf 12550824083)) (node (lf 6107586587) (lf 999907981276004408) (lf 6107586587) (lf 6107586587)) (lf 3359063)) (node (node (lf 15944730714125) (lf 98964368736308) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860061) (lf 6493974566855176880140) (lf 68723570860061) (lf 68723570860061)) (lf 2056429) (lf 113258757996572))) (node (node (node (lf 581639) (lf 927853682350473292) (lf 581639) (lf 581639)) (node (lf 11745435815) (lf 1022425976460066828) (lf 11745435815) (lf 11745435815)) (node (lf 15638077641) (lf 999917874464882708) (lf 15638077641) (lf 15638077641)) (lf 8523800679)) (node (node (lf 113810124972175) (lf 98962086723612) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707655931444491223180) (lf 1022420479841370138) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728707) (lf 1044957170078908448) (lf 1728707) (lf 1728707)) (lf 3178789)) (node (node (lf 14429659287) (lf 86868130218014) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424759972) (lf 1022431477239513148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967029918) (lf 127558247841854) (lf 14967029918) (lf 14967029918)) (lf 3514795)) (node (node (lf 1302559) (lf 1035930175722487866) (lf 1302559) (lf 1302559)) (node (lf 12685090993) (lf 999907978323214348) (lf 12685090993) (lf 12685090993)) (lf 8389501005) (lf 9060712476))) (node (node (node (lf 1384583) (lf 117656670666838) (lf 1384583) (lf 1384583)) (node (lf 7046832169) (lf 1022418280012775438) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082829) (lf 999913476552523798) (lf 114912724082829) (lf 114912724082829)) (lf 2056379)) (node (node (lf 2214731789) (lf 112156897542172) (lf 2214731789) (lf 2214731789)) (node (lf 1071953480082866342) (lf 124805307678752) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1761367) (lf 999917875538624548) (lf 1761367) (lf 1761367)) (lf 3178809)) (node (node (lf 5973155865) (lf 94566456442924) (lf 5973155865) (lf 5973155865)) (node (lf 135251876954262) (lf 1022435875957178438) (lf 135251876954262) (lf 135251876954262)) (lf 107598678076771388835266596) (lf 3252619)) (node (node (lf 122606352326799) (lf 113256140849230) (lf 122606352326799) (lf 122606352326799)) (node (lf 14161600707) (lf 6936714440123032567822) (lf 14161600707) (lf 14161600707)) (lf 16040714415) (lf 837764097616855084)))) (node (node (node (node (lf 286739) (lf 95666437914670) (lf 286739) (lf 286739)) (node (lf 10625756950164750401552) (lf 126450683117658) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 127008023060679) (lf 6493974571253223391252) (lf 127008023060679) (lf 127008023060679)) (lf 111830139851395718072385586)) (node (node (lf 13624254603) (lf 126452897726564) (lf 13624254603) (lf 13624254603)) (node (lf 11745452195) (lf 1022425976996937748) (lf 11745452195) (lf 11745452195)) (node (lf 131405666967695) (lf 999917874867535898) (lf 131405666967695) (lf 131405666967695)) (lf 3244301)) (node (node (lf 1812127763) (lf 8053800988) (lf 1812127763) (lf 1812127763)) (node (lf 1450153) (lf 1022413883576811558) (lf 1450153) (lf 1450153)) (node (lf 9076770979996205891734) (lf 122057602351152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162439)) (node (node (lf 102815008776339) (lf 1035923578652753966) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399583387) (lf 6493920523659648335884) (lf 103916399583387) (lf 103916399583387)) (lf 128108541313192) (lf 102263507337223))) (node (node (node (lf 106501) (lf 98964502642695) (lf 106501) (lf 106501)) (node (lf 99517413499043) (lf 1022395190134030348) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028805) (lf 7674674278363839266836) (lf 7047028805) (lf 7047028805)) (lf 9224480056518695862450)) (node (node (lf 774698310208405636) (lf 918828887084204060) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119232770189) (lf 1022425977131155478) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396576851988690042896) (lf 7674692299359418548256) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3277079)) (node (node (lf 10268876947) (lf 6641602572536254922782) (lf 10268876947) (lf 10268876947)) (node (lf 33538930286629) (lf 138003608895536) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510305309) (lf 1044957171689521208) (lf 6510305309) (lf 6510305309)) (lf 3211609)) (node (node (lf 1946378253) (lf 98964503035956) (lf 1946378253) (lf 1946378253)) (node (lf 68723570745373) (lf 999887087601975308) (lf 68723570745373) (lf 68723570745373)) (lf 2056431) (lf 6040027143))) (node (node (node (lf 1630343) (lf 112159246549068) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 138003608600588) (lf 15503515811) (lf 15503515811)) (node (lf 6107553867) (lf 999883789738131478) (lf 6107553867) (lf 6107553867)) (lf 2023655)) (node (node (lf 113811198697611) (lf 98964368424988) (lf 113811198697611) (lf 113811198697611)) (node (lf 1433647) (lf 1022425977399590938) (lf 1433647) (lf 1433647)) (node (lf 14564352149) (lf 8560081973902582349860) (lf 14564352149) (lf 14564352149)) (lf 3309861)) (node (node (lf 14429708439) (lf 86869472477214) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424645268) (lf 138003608993852) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288929) (lf 1044957172629045318) (lf 6510288929) (lf 6510288929)) (lf 3424615)) (node (node (lf 18144022421519) (lf 102262903865402) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548465) (lf 5903624714399380570126) (lf 1548465) (lf 1548465)) (lf 1941677) (lf 837756396002066439))) (node (node (node (lf 1384581) (lf 126452763508826) (lf 1384581) (lf 1384581)) (node (lf 12416524455) (lf 1022425976594284558) (lf 12416524455) (lf 12416524455)) (node (lf 130305886822541) (lf 7969714100451206758426) (lf 130305886822541) (lf 130305886822541)) (lf 1720444884832141374)) (node (node (lf 5436088337) (lf 963883575726948380) (lf 5436088337) (lf 5436088337)) (node (lf 1071952929991475342) (lf 1022435873407041568) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12618104419557713690646) (lf 8560081975002093977638) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3309881)) (node (node (lf 14563877015) (lf 94566456721452) (lf 14563877015) (lf 14563877015)) (node (lf 1405189058262794264) (lf 1022435876628267088) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 108203214782563847118798886) (lf 3449251)) (node (node (lf 122606218043535) (lf 113257751543886) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940559313576148996) (lf 6936804512115580141582) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1958065) (lf 94566926204972)))) (node (node (node (node (lf 1204357) (lf 95665967710215) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 8456732762) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 999887088138846228) (lf 127008023109831) (lf 127008023109831)) (lf 2007251)) (node (node (lf 11476885643) (lf 126452897906790) (lf 11476885643) (lf 11476885643)) (node (lf 12550758539) (lf 138003608666132) (lf 12550758539) (lf 12550758539)) (node (lf 122609439662223) (lf 738678303980027936) (lf 122609439662223) (lf 122609439662223)) (lf 3211535)) (node (node (lf 12013707411) (lf 126450683084828) (lf 12013707411) (lf 12013707411)) (node (lf 1482931) (lf 1022431475763118118) (lf 1482931) (lf 1482931)) (node (lf 53332287348809) (lf 999917876343930928) (lf 53332287348809) (lf 53332287348809)) (lf 3342663)) (node (node (lf 102265185853586) (lf 837768492777685044) (lf 102265185853586) (lf 102265185853586)) (node (lf 9224218816401005428890) (lf 999880490532110348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 892971) (lf 94566925828124))) (node (node (node (lf 1155205) (lf 102260621656071) (lf 1155205) (lf 1155205)) (node (lf 810740302977712260) (lf 1022405085738827788) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13490512069) (lf 7674692292762348781588) (lf 13490512069) (lf 13490512069)) (lf 8121131061)) (node (node (lf 918828891648401540) (lf 1035922479140667420) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915728511117) (lf 138003608682518) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858316945) (lf 972865486348337184) (lf 114912858316945) (lf 114912858316945)) (lf 3195163)) (node (node (lf 1237015) (lf 774706005782396958) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 1022425979412856888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8389402701) (lf 999913479102660668) (lf 8389402701) (lf 8389402701)) (lf 3342681)) (node (node (lf 2214830101) (lf 98964503232564) (lf 2214830101) (lf 2214830101)) (node (lf 12685058221) (lf 999890386136907788) (lf 12685058221) (lf 12685058221)) (lf 1859755) (lf 6711115783))) (node (node (node (lf 598023) (lf 112159246712908) (lf 598023) (lf 598023)) (node (lf 2751782949) (lf 1130485979371716622) (lf 2751782949) (lf 2751782949)) (node (lf 13893198019) (lf 999890386807996438) (lf 13893198019) (lf 13893198019)) (lf 13872496543863466164280)) (node (node (lf 7600842263877932630150) (lf 102261292744732) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 61027123601455) (lf 138003608715290) (lf 61027123601455) (lf 61027123601455)) (node (lf 16443449493) (lf 7674692301558441803812) (lf 16443449493) (lf 16443449493)) (lf 3309863)) (node (node (lf 2214797335) (lf 810742499248603180) (lf 2214797335) (lf 2214797335)) (node (lf 16577405079) (lf 124809065988158) (lf 16577405079) (lf 16577405079)) (lf 827491) (lf 3391851)) (node (node (lf 34636696870935) (lf 927853679867445324) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 999881590177972238) (lf 1515681) (lf 1515681)) (lf 8523735119) (lf 1035914782559158279))) (node (node (node (lf 1646737) (lf 8456454151) (lf 1646737) (lf 1646737)) (node (lf 15637749925) (lf 138003608616974) (lf 15637749925) (lf 15637749925)) (node (lf 1062963875027697804) (lf 6936768489915630878746) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3326211)) (node (node (lf 11879456911) (lf 1035941170838618140) (lf 11879456911) (lf 11879456911)) (node (lf 1369121227842846736) (lf 1044959918857977888) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 135804653084887) (lf 122056931262502) (lf 135804653084887) (lf 135804653084887)) (lf 3473723)) (node (node (lf 12416458905) (lf 837765194645454894) (lf 12416458905) (lf 12416458905)) (node (lf 1515689) (lf 124809469689944) (lf 1515689) (lf 1515689)) (lf 135805189808295) (lf 3391869)) (node (node (lf 999887088878043278) (lf 117656066408534) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 13758963909) (lf 122055320649742) (lf 13758963909) (lf 13758963909)) (lf 15906513073) (lf 94566926483500)))) (node (node (node (node (lf 1597575) (lf 98964972716084) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 126452293746784) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 7674584206371291693076) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 2023635)) (node (node (lf 42334217805837) (lf 86867458637852) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 1022405086409916438) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191291231262545068174) (lf 7969741125347505913888) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3178773)) (node (node (lf 12013756563) (lf 8322318364) (lf 12013756563) (lf 12013756563)) (node (lf 1532083) (lf 1044959919260631078) (lf 1532083) (lf 1532083)) (node (lf 12691900407449987383320) (lf 7969840217733447778360) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3260753)) (node (node (lf 18143888236565) (lf 8486430114392524308532) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064504349) (lf 5903651734897633214476) (lf 33539064504349) (lf 33539064504349)) (lf 614443) (lf 98965106622492))) (node (node (node (lf 1105927) (lf 102262634921991) (lf 1105927) (lf 1105927)) (node (lf 10846892702916925472774) (lf 1022418279878557708) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027399365) (lf 122055723302932) (lf 14027399365) (lf 14027399365)) (lf 2007221)) (node (node (lf 81605370651179753903570950) (lf 95663551791132) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130303739076749) (lf 1022407285701640218) (lf 130303739076749) (lf 130303739076749)) (node (lf 941365585509941392) (lf 999913477223612448) (lf 941365585509941392) (lf 941365585509941392)) (lf 3211553)) (node (node (lf 10256777031044749778950) (lf 837756398820868126) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 103916265447573) (lf 138003608961080) (lf 103916265447573) (lf 103916265447573)) (node (lf 1567305452923486236) (lf 122059078811710) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3539291)) (node (node (lf 33537050976269) (lf 1035930175722438714) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705567) (lf 846753699920838668) (lf 69823216705567) (lf 69823216705567)) (lf 9224444023323630321834) (lf 8053293063))) (node (node (node (lf 598041) (lf 113258624155726) (lf 598041) (lf 598041)) (node (lf 3288670245) (lf 1130491476929937422) (lf 3288670245) (lf 3288670245)) (node (lf 5436448837) (lf 8560136009401529499670) (lf 5436448837) (lf 5436448837)) (lf 1024123)) (node (node (lf 1140973581) (lf 102263037575196) (lf 1140973581) (lf 1140973581)) (node (lf 131403519221903) (lf 1022413883174158368) (lf 131403519221903) (lf 131403519221903)) (node (lf 134154915823764) (lf 122056797044772) (lf 134154915823764) (lf 134154915823764)) (lf 3244337)) (node (node (lf 3825410069) (lf 837764097147093036) (lf 3825410069) (lf 3825410069)) (node (lf 135252279705766) (lf 1022425980218163268) (lf 135252279705766) (lf 135252279705766)) (lf 1859747) (lf 3359091)) (node (node (lf 88521357615247) (lf 112158508269644) (lf 88521357615247) (lf 88521357615247)) (node (lf 5570617411) (lf 6936696425724523053070) (lf 5570617411) (lf 5570617411)) (lf 1958095) (lf 86869874556935))) (node (node (node (lf 7379454317793767374980) (lf 126450683084807) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1400875) (lf 1022405086275698708) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 846761396502233114) (lf 44535523106831) (lf 44535523106831)) (lf 3178761)) (node (node (lf 14026940557) (lf 117654187327516) (lf 14026940557) (lf 14026940557)) (node (lf 11879702697) (lf 1022420480512458788) (lf 11879702697) (lf 11879702697)) (node (lf 118211661586583) (lf 999913477626265638) (lf 118211661586583) (lf 118211661586583)) (lf 3309887)) (node (node (lf 1269787) (lf 927837189072076846) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 138004280361064) (lf 1531963) (lf 1531963)) (lf 1908841) (lf 3359103)) (node (node (lf 53328528793625) (lf 117656200675414) (lf 53328528793625) (lf 53328528793625)) (node (lf 56630687899719) (lf 999917874062229518) (lf 56630687899719) (lf 56630687899719)) (lf 1712305) (lf 918829990421299246))))) (node (node (node (node (node (lf 548871) (lf 95663551791111) (lf 548871) (lf 548871)) (node (lf 10625756950164884652056) (lf 8053850202) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 118210990497987) (lf 6936669407425293664276) (lf 118210990497987) (lf 118210990497987)) (lf 974931)) (node (node (lf 9597722763) (lf 8926511200) (lf 9597722763) (lf 9597722763)) (node (lf 11611234467) (lf 1022420479438716948) (lf 11611234467) (lf 11611234467)) (node (lf 122609573945543) (lf 999907979262738458) (lf 122609573945543) (lf 122609573945543)) (lf 3326217)) (node (node (lf 1204243) (lf 6443188252) (lf 1204243) (lf 1204243)) (node (lf 11879686313) (lf 1022435873675477028) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061571270) (lf 8560118009296671146032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260741)) (node (node (lf 50031738740763) (lf 95665833852974) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550600218) (lf 5534689831825006821388) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 13282128667113555558440) (lf 3506559))) (node (node (node (lf 1597587) (lf 98964972961844) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 126452159676518) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286983) (lf 999895884231999508) (lf 5973286983) (lf 5973286983)) (lf 1859795)) (node (node (lf 81000834017453136398098436) (lf 86869740339228) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 90673421238057828838834188) (lf 1022418280549646358) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 999895885037305888) (lf 1712209) (lf 1712209)) (lf 3162391)) (node (node (lf 10182728842672787832836) (lf 8456699932) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1482805) (lf 1022431476434206768) (lf 1482805) (lf 1482805)) (node (lf 12765696388194831515674) (lf 7969930289725995352120) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3424599)) (node (node (lf 33537051025429) (lf 98962758172724) (lf 33537051025429) (lf 33537051025429)) (node (lf 33538661785629) (lf 6789122472035066576908) (lf 33538661785629) (lf 33538661785629)) (lf 1941707) (lf 117656804573212))) (node (node (node (lf 1171591) (lf 112156629106695) (lf 1171591) (lf 1171591)) (node (lf 15503532199) (lf 1022431474018287628) (lf 15503532199) (lf 15503532199)) (node (lf 15638143177) (lf 1044957169273602068) (lf 15638143177) (lf 15638143177)) (lf 8523800663)) (node (node (lf 113811198713999) (lf 98962489376796) (lf 113811198713999) (lf 113811198713999)) (node (lf 8707709976289488486540) (lf 1130506870898262042) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728659) (lf 6789194542823244169252) (lf 1728659) (lf 1728659)) (lf 3195173)) (node (node (lf 10671546515) (lf 86869740830750) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759956) (lf 1022435875286089788) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14966964382) (lf 999913479639531588) (lf 14966964382) (lf 14966964382)) (lf 3424613)) (node (node (lf 18144022454295) (lf 102262903668794) (lf 18144022454295) (lf 18144022454295)) (node (lf 12685090977) (lf 999913475881435148) (lf 12685090977) (lf 12685090977)) (lf 8389500973) (lf 774706000279355399))) (node (node (node (lf 1646727) (lf 6443188231) (lf 1646727) (lf 1646727)) (node (lf 7046897705) (lf 1022420479036063758) (lf 7046897705) (lf 7046897705)) (node (lf 112713566560397) (lf 1044957169407819798) (lf 112713566560397) (lf 112713566560397)) (lf 14020088513050675347516)) (node (node (lf 3288473613) (lf 1035940071326973980) (lf 3288473613) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 1022424878290599968) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 1044957170347343908) (lf 48934106488855) (lf 48934106488855)) (lf 3211577)) (node (node (lf 10268893333) (lf 94566322274348) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 124809469542470) (lf 1515577) (lf 1515577)) (lf 1892455) (lf 3375481)) (node (node (lf 87421577519247) (lf 113258019897422) (lf 87421577519247) (lf 87421577519247)) (node (lf 8338874188302428700867) (lf 999889286759481358) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1958121) (lf 837764092583575559)))) (node (node (node (node (lf 548899) (lf 1035923580867362862) (lf 548899) (lf 548899)) (node (lf 10805829785) (lf 8322318426) (lf 10805829785) (lf 10805829785)) (node (lf 118211393151171) (lf 6789122476433113088020) (lf 118211393151171) (lf 118211393151171)) (lf 2023669)) (node (node (lf 10403045515) (lf 8926462052) (lf 10403045515) (lf 10403045515)) (node (lf 12550791339) (lf 1022431474555158548) (lf 12550791339) (lf 12550791339)) (node (lf 122609439695047) (lf 1044957169676255258) (lf 122609439695047) (lf 122609439695047)) (lf 3260685)) (node (node (lf 5570256915) (lf 8322236444) (lf 5570256915) (lf 5570256915)) (node (lf 1450129) (lf 1022420480646676518) (lf 1450129) (lf 1450129)) (node (lf 9076798002144061472918) (lf 999907980739133488) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211591)) (node (node (lf 102815008776331) (lf 1035923580129165358) (lf 102815008776331) (lf 102815008776331)) (node (lf 1126003273486450858) (lf 6789068428839538032652) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 909421) (lf 9060515845))) (node (node (node (lf 172037) (lf 918836587491065914) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 1022398488668962828) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352521) (lf 999900282278576148) (lf 5973352521) (lf 5973352521)) (lf 2007157)) (node (node (lf 918813498284261508) (lf 94564040146972) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915460059277) (lf 1022431474689376278) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644407632502292496) (lf 7969840204539308245024) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3293463)) (node (node (lf 12147925139) (lf 6862963501421172195358) (lf 12147925139) (lf 12147925139)) (node (lf 33538930286613) (lf 1044959919931719728) (lf 33538930286613) (lf 33538930286613)) (node (lf 8389353549) (lf 122058407657532) (lf 8389353549) (lf 8389353549)) (lf 3227993)) (node (node (lf 4093878299) (lf 1035926878798266420) (lf 4093878299) (lf 4093878299)) (node (lf 11658617006051033448476) (lf 738667308863750156) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 1958091) (lf 9060433948))) (node (node (node (lf 139271) (lf 1035940073407561804) (lf 139271) (lf 139271)) (node (lf 15503581351) (lf 1044959917515800588) (lf 15503581351) (lf 15503581351)) (node (lf 13893214411) (lf 6936696430122569564182) (lf 13893214411) (lf 13893214411)) (lf 2023639)) (node (node (lf 113811198828687) (lf 98964502642716) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637904994343) (lf 1022431474957811738) (lf 34637904994343) (lf 34637904994343)) (node (lf 14161584277) (lf 828752495550857252) (lf 14161584277) (lf 14161584277)) (lf 3162407)) (node (node (lf 7895918115861830975622) (lf 86869740912670) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416606375) (lf 1044959920737026108) (lf 12416606375) (lf 12416606375)) (node (lf 6510223393) (lf 999917878491414608) (lf 6510223393) (lf 6510223393)) (lf 3457383)) (node (node (lf 34636831121431) (lf 102263038083130) (lf 34636831121431) (lf 34636831121431)) (node (lf 1548449) (lf 6936642382528994508814) (lf 1548449) (lf 1548449)) (lf 15906480301) (lf 963857187447488519))) (node (node (node (lf 1646725) (lf 8926462042) (lf 1646725) (lf 1646725)) (node (lf 15637749927) (lf 1022431474152505358) (lf 15637749927) (lf 15637749927)) (node (lf 1062963875027697860) (lf 999887088541499418) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1720444884832075838)) (node (node (lf 5436219409) (lf 113255738097692) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 122056528912416) (lf 1450033) (lf 1450033)) (node (lf 12618104419007622332438) (lf 999900283486535718) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3359035)) (node (node (lf 10805780629) (lf 810743596881182766) (lf 10805780629) (lf 10805780629)) (node (lf 11511308765289616048152) (lf 124809469624400) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 108203214782563297027211302) (lf 3187075)) (node (node (lf 720663361889681550) (lf 113258020143182) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 11953940561512800755716) (lf 999900281875922958) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15906709713) (lf 94566926254124)))) (node (node (node (node (lf 1335429) (lf 837768495663366196) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 8322318432) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 6493992585651732906004) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2007219)) (node (node (lf 13624369291) (lf 8926494840) (lf 13624369291) (lf 13624369291)) (node (lf 6862972516324592599178) (lf 1044959918052671508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131405532684431) (lf 7969732118148251156512) (lf 131405532684431) (lf 131405532684431)) (lf 3244303)) (node (node (lf 14161191059) (lf 8053850140) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 1022435873809694758) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769431) (lf 1044957171152650288) (lf 66526963769431) (lf 66526963769431)) (lf 3457359)) (node (node (lf 102265185853578) (lf 837768493180338228) (lf 102265185853578) (lf 102265185853578)) (node (lf 1126002723126591642) (lf 5682272791614206427148) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 909387) (lf 94560953008135))) (node (node (node (lf 1220741) (lf 102263507648570) (lf 1220741) (lf 1220741)) (node (lf 810742502000967812) (lf 1022407284762116108) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027399367) (lf 7969840197942238478356) (lf 14027399367) (lf 14027399367)) (lf 8389566565)) (node (node (lf 1171471) (lf 94566321848348) (lf 1171471) (lf 1171471)) (node (lf 130304007577741) (lf 1044959918186889238) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448521) (lf 122056528609312) (lf 14027448521) (lf 14027448521)) (lf 3244315)) (node (node (lf 10256524826167014998022) (lf 6862999530218191224862) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 93091568025196665124454420) (lf 1022431476971077688) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510190621) (lf 999917877149237308) (lf 6510190621) (lf 6510190621)) (lf 3359067)) (node (node (lf 33537319477261) (lf 918836586887086138) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916332548268) (lf 6936768482219049484300) (lf 103916332548268) (lf 103916332548268)) (lf 2056395) (lf 9060515868))) (node (node (node (lf 204817) (lf 963883579015348302) (lf 204817) (lf 204817)) (node (lf 3288670247) (lf 1022401787338113038) (lf 3288670247) (lf 3288670247)) (node (lf 13893197963) (lf 6936768487716607623190) (lf 13893197963) (lf 13893197963)) (lf 13872496543863466033208)) (node (node (lf 7600842271574581174406) (lf 1035930175722176540) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34637770711055) (lf 1044959918455324698) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443285653) (lf 7969840206738331500580) (lf 16443285653) (lf 16443285653)) (lf 3457325)) (node (node (lf 3825410071) (lf 810742499382820908) (lf 3825410071) (lf 3825410071)) (node (lf 12013854871) (lf 15235530814) (lf 12013854871) (lf 12013854871)) (lf 843875) (lf 3457387)) (node (node (lf 34636696870927) (lf 927853681478058060) (lf 34636696870927) (lf 34636696870927)) (node (lf 1450145) (lf 6936669404126758780942) (lf 1450145) (lf 1450145)) (lf 8523735087) (lf 86869471903751))) (node (node (node (lf 1384601) (lf 8926298208) (lf 1384601) (lf 1384601)) (node (lf 12416589993) (lf 1044959917650018318) (lf 12416589993) (lf 12416589993)) (node (lf 1062962225558880396) (lf 999895884634652698) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3416479)) (node (node (lf 14026940559) (lf 113257751363612) (lf 14026940559) (lf 14026940559)) (node (lf 1369121227708629008) (lf 1022408385884373028) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 122610110881943) (lf 999906880556400678) (lf 122610110881943) (lf 122610110881943)) (lf 3522875)) (node (node (lf 14563942553) (lf 837765196256067630) (lf 14563942553) (lf 14563942553)) (node (lf 1515673) (lf 138003609223256) (lf 1515673) (lf 1515673)) (lf 9076870068535266394310) (lf 3416479)) (node (node (lf 999887088878010510) (lf 117654455844950) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 918844288368394372) (lf 999907978457432078) (lf 918844288368394372) (lf 918844288368394372)) (lf 1908945) (lf 94566456066055)))) (node (node (node (node (lf 1204363) (lf 98962086723591) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 8322482272) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 7969732111551181389844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023603)) (node (node (lf 80999653353768227677749252) (lf 86867861291036) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350157) (lf 1130491477466808342) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781587041621250719886) (lf 999890387479085088) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3195157)) (node (node (lf 14161240211) (lf 8456536092) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 1022418282294476848) (lf 1466531) (lf 1466531)) (node (lf 14564384969) (lf 999902483717783608) (lf 14564384969) (lf 14564384969)) (lf 3293521)) (node (node (lf 18143888236557) (lf 963869282344288308) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860085) (lf 6789095450437302304780) (lf 68723570860085) (lf 68723570860085)) (lf 109412288176133264657432618) (lf 102263507337244))) (node (node (node (lf 122887) (lf 102263507877946) (lf 122887) (lf 122887)) (node (lf 88859811084653856798556166) (lf 1022420478901846028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 999906879348441108) (lf 14564270277) (lf 14564270277)) (lf 8523817079)) (node (node (lf 81605370723237347941498886) (lf 95663954444316) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130304812884109) (lf 1022408385213284378) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107619411) (lf 8560226086891635212320) (lf 6107619411) (lf 6107619411)) (lf 3244321)) (node (node (lf 118207768879251) (lf 837756400431480862) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973625493) (lf 1044959920468590648) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976598687) (lf 972891874627551294) (lf 122609976598687) (lf 122609976598687)) (lf 3178845)) (node (node (lf 1946329101) (lf 102262635184186) (lf 1946329101) (lf 1946329101)) (node (lf 69823216607263) (lf 999902480764993548) (lf 69823216607263) (lf 69823216607263)) (lf 1941613) (lf 9060679708))) (node (node (node (lf 79791760605869320014184452) (lf 117656804687958) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3825541157) (lf 1022407284896333838) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 122055857520662) (lf 44535388872717) (lf 44535388872717)) (lf 1040507)) (node (node (lf 2214731791) (lf 927853678659469340) (lf 2214731791) (lf 2214731791)) (node (lf 96218744414351) (lf 1022418281220735008) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098997070428668052) (lf 999906880422182948) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3260721)) (node (node (lf 5972893717) (lf 94564443177004) (lf 5972893717) (lf 5972893717)) (node (lf 135252279705750) (lf 124809469526084) (lf 135252279705750) (lf 135252279705750)) (lf 57731139018789) (lf 3391859)) (node (node (lf 122606352326811) (lf 112158508318796) (lf 122606352326811) (lf 122606352326811)) (node (lf 13356277955) (lf 7674566188674247294990) (lf 13356277955) (lf 13356277955)) (lf 1958063) (lf 783720896249823239))) (node (node (node (lf 1138699) (lf 126452897726560) (lf 1138699) (lf 1138699)) (node (lf 3154485291) (lf 1022407285298987028) (lf 3154485291) (lf 3154485291)) (node (lf 12322920481182758551622) (lf 999902481704517658) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 3211529)) (node (node (lf 11879587985) (lf 117654455762972) (lf 11879587985) (lf 11879587985)) (node (lf 11879702697) (lf 124805576114212) (lf 11879702697) (lf 11879702697)) (node (lf 135804653068487) (lf 999917875672842278) (lf 135804653068487) (lf 135804653068487)) (lf 3350935)) (node (node (lf 32437673631771) (lf 963865983809404974) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638710399003) (lf 5460875833932270125068) (lf 34638710399003) (lf 34638710399003)) (lf 66527500755045) (lf 3383707)) (node (node (lf 53328528777241) (lf 117655798054998) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687948871) (lf 5903633724897170210836) (lf 56630687948871) (lf 56630687948871)) (lf 1071986469257216176) (lf 927837189676056622))))))
set_option maxRecDepth 524288 in
private def p25114 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x106a20fc04d083d10660268418882f013420b441d809a10726aac04d1aa908ce01c8232816700d405940af806a02ba110c55d04410f9e2ad83e6826700dc09940d5808e035206cc04701b115ee2ac857a829f01240a740d7808e035a068c04701a1034e02380d2816300d405840b5806a02d22bcc5590af115de2ac8576846300e41184239807208e211ac039046908de01c823687ef00ec1fb438f8cca0e3a1c8c66507210e4e3328392872b19941ca4d6b8cba35aa732c0471cc9397632e8e5c9cb3197472c4e498b9a39226edc04b1bb539ce06880911ce3024c2de4e6f8c5a04847344e6d8b6a0a54149862d1cd71324265802a9cd316d4734472d82be00cc3964e698b6602646eb4e678ba215b2732c0f7090a3982241c4831cc70f8c20c4e618126034a72fc04700960b9a72ec6610cc6270272dc31d1bc13966330865f1429395e26184de9cab10e421f83e69ca7177422784a09ca338cc012811904a20d92726c1b503722e52609cc99182a0cc46554bab975606fc60948178032006c0c9467b8cba19ea3f2c3bb1c991f8e01a80390732393c3f1881707521f92727c30b059539362eb877d8cba1df2725c6370b82199e32e86669b770c2c14482c48daf1d6c36b4d638506358a5d7c037006a00e45d7477d8cce36ec3be47178eb61c5a64ac6ef1752069463446ef833a06c45d0467b8cf61bba5d7cc1b192a06c45d74e49806a00e417d828505891bce379860c9c8f095458e4e399c72017a1cbc2d9072d391602f8e39014d2a7e2ed85788e931d6c3a44693807e1dbc34980bc8ad717442b546818eca1a0402f4a9b8e42081437f86c294eb0d341b047478e8e1db43bc4a5982d601f252aca9b14ea296428081c714a92a6e0e681c91536140456a4a5d95e62aec52e850103a62a7a353c76f0d4d38960ba8e248ebf1ddc3af860c9c8711f427388569c770814714ce290d551cb671d81270e5a1a7e3b8869e9c830e7c4ac4e3f92ae38f61cf895c9c7710ac28e4e399c4e19fa71bc6bf041938d617a836d1b5f1ba436e468b9b5e1a2a719c04900960d92718c63b0ec31db43b0860c8e5f1d943974e2f8d7638b63b786929c571cbc714c7650d7d19c632285d1093e0fe4338874d0ad5389e3b8868a9c4b03fc03e4e238092012c1b047e387460e7c3f14e21820201f2341c05f0d061cc270fc42f02c6154428e84b11c3b1cbc3b2871a8d931d943644e1b81ee01f20cbc17900f906560cb801f03293866187830d00f9385e17d8e158bbe0ba2709c15702ca13aa37bc3870dee149a708c36506ba04640b5814e89c7097411344db89b618542714701864a0c8c22946f78dee1c0439e47278eda1c9a707c7010ded1d3e3ad874e8efb1df4377866b8cbe19ac30483829c1b36043b94dc18aae3702705c6450ba219a2704c0f501a5381e1478dd49c0b0ffc2b54e038c2e0c8c26c83f3005536fe18e8dbe9c0312cc24f4dff889e11ba6fec44100f91ace35d876f0d6537ee3608df98d06017a6fbc6bf0dd31d9437447338e661bb63a086ec8eaf15c42c6459f8eae167a3bac5df05c919de33b87749beb0c746e4467b8cf61dcc3334df38cca0a3c1c94df1851e16f26f7c4530b7937b606784a088af115c3934deb8c2e18ac26e47378efe1cda337c65f0cdd37a603a807904251d0e20a8d568cf319e43a14d618cca35826f3c295031e37526aec6651ab9379626284c70055378e33283969bc3193c0a683648a1f0534284c50f0c3a142222bc76d0f05115622b84550055377e32f86450ba219aa2b7c5570add37762ac85e1082a192c2bd4d95889e36526edc5590aba09423aac7550cd11d4e2cf87730efe1d4a6ecc7770e71114e229845100551d363a687829baf156c2ae802a9bab199418e83969ba7191c3344d958b9e36526e8c65f0cd5372e33d8dca9b9f033c6e6c28f05d1372e3be86689b93193c0a6835e9b8f36ec3be4dc586be370e31585108e9b1db43a64dc187fe15ba6dfc5b10b5a0e3a6dec30b058535de6bb86708cd3197c3344dbb8efe1dca6dcc0d901ae007c038814e8d071d643414db7864218b408d835e9b6b0f7c20c434d807209a410c823486870d0c30b834c815b00d415a80ac9b67056c0858125040e36c634f8daf8ee21af26d6c0e50405045e08b81150c5936ae0008003031536a618b838e9b4f0c541af4da5806e0c5419081329aaf19346ab4da3806e05c403e4da18ab215cc2de4d9f843208ca6cec63d068d366e574842515d5366610f8296891f123c6cb841d0836121c1ef846e9b2f10d421b846e891f123c6aa4d958cca0a242de4d93806a0af423580b09b23012c136807c9b1f044c0994d8d84c60da26c5c11302e204ca6c4c04d087601f26c3c2b91b0536166c180af0b9e0b0a6c1c03501591b1e3b886c68e1b1dbc38646f38ec21db43794d818efe1bba6bfc14d03f135f6207802a9af7199414483b3072535e632f83bb0bae0a0c3378d779aca0e1a6afc5550c76170c6af4d75862e0d2a6b9c6ab0eca1a5a6b8c64f0c5935be0c3838a9adb0c743164d6b8c72171c1d486669ad3199418e838e9acf197c336866f0c02163c3334d658f021bc63bb86f09ac70c441c14d61863a0a3c1c74d5f844a15926aec31d07211d562cf87810eee1d526adc6310b8a199a6acc77f0ef9355e2ac85e3049e15ea6aac3e3083d) (q (ReplayFast.packedGroup 6 0x3d344604f598c9a18b27abc63f0cd10c2616182c9061202ba73cc7850f061d2438585630caa088c73c4f558c3e0d127a9c4c30a453d4616582c7045a0a2c0154f4f8c720e7c3334f4d8a7214ac45e4e6d8cca39b209fc025003e04fc7794f4b8662089a7a4c08701e2360c0578f0701a23d1e22785e51d693d162f182e49e87008407981e1049203427a0cf330ce93cfe0b684f9029d11e62d085af08e511c623c85a708e12a6e0768a9b09553cf60928f3b86d21bb43524f3985c23ad279bc569047d3cd607686bf0e36081425581c508f63c1a799c6a70d0e04dc11e81c5059a0342798c5a90b7611d22f4c5ef0bd216f2797c1b1024d3cb6085819d024d3cae223858c8d631c5435844a38246137a24ec49d0945318e022804118c53ca603b85229e4f01c42914f2588761072791c60f0c3a137275ac5cf1d693c860bb85228d2702143494f1f88521a026e1c64f029a370c6f046cd8c9a178c127857888d7119423585bc86c7097c018804102ae37e21adc3630c3e0d6a1b5c15f0212139c09d422b842e015c02c86d50dda1b34120836b0afe08aa78ec48901a93c6e08481269e330c543164355891210721a8c35506a218b278bc64f0a153c5608581a5024d3c4e04480ae9e2302540c94f0f8d0e1b12786c081017a028471386949dc3049477081389e170c840154f09810202fa783c08701e2034a335cd591b0219aa1b0c6290c360d82782cdd11e0735941c14d7d9cd63bcc28381491af93c0613882349dff14bc29988e29bfb00ec6fe47478e8e1582304c60907053bf60868136895f021405e44a98952016c2574efb8c9a15ea77cc42f16e53bde10b82409deb2d9458b856916f13bce735850a9de318ac2854d6f886a35ba777c70b0f053bb610b82269dd70acc1194ee9952e0ccc5854ee7807600d42394d718cca0c746b84ee581e6035a771c5e1049a15ea770c69f0d513b7e04481929dbb023c0c94edb81e202d276cc5d71ba13b5e1308df89dab1a3c3514ed3851e378a768c63f0cd93b3e323866c9d9b093c1b24ecb8232053a764c63d0c593b1e2f0864b082a15da762c2250c76158a3aec6f10eb93b0e1df866c9d830dc475fc3151b391d661cf87589d7b0ecc74c4ebb863e094275cc285058d3ade14282e89d6b0a142de4eb387aa0d7a736c3171cda36a2758c4550b793a2e2f08e8a9d5f021c0154ead862e0e426bbc5d91aed3aae14a83929d530a3c74446858d0a1dca6fdcdfb04053a9e039807704253a961fb84da9d47130c2834ea18986137274fc3f309b136be6d782f69d3b10440154e9b862e0d1a15dc2bb0b793a66144838e9d2f0c5c3164e9581220362749c2891d113a4614982951bc93a3e0458d829d1b08b41614e8b882a126a744c3b11b513a1e6e38666843b08741184e8581ee0ba2741c3df082d3a0626184d881830a4406082e89cff0fac37f805e9cfb1dfc24f4e7b8ebe1e0273cc367068939de04780d09ce705c40994e67851e0e3a728c08f01b1045e08b81329c9f19fc37082f49c8b023c7044e25811e034a1c5c3110715387e07b80d69c2304041094e0589e6148a701c271047136ee1848305860a01f26dcc5170ca536ce141838a9b0b03d406b4d7784fe167a24ec5af093935be1ef841a9ac715fc32946718cbe19c252ec3251c0529560168e448def198c37b477f808e39ca3bbc3211ca11dc652a8a5c8edf38cc708476d833a36ca3b5c0351b091d960768e1e8ec71924702448f809a123a3aec6631add1d6e2ab8e66872f19941cb46ef83661bba3acc6631ac515ae2ab856a8ea3173472747458b9a36ea3a0c2771c49138e01884e28e6b01246dc43878cc60e1a2b0c5550ac104960178124845300c4114422b806208aa113c031044d0fae01983ea87db00cc1f640a3805a028a052c02d0149027e016809e814300b405040a7805a029a09dc041027504e60208138827b010409e4137808204da094c02f025102ee01f80ba817f00fc05f40bd807e02f211fc043047d09060218240847b010c11e412b805e04aa1f7c03307dd090e0218242824f00bc0934403808a100a202c0450809100602284008cdb197c336456d8aae15b2342c77f0d091c963bf87248e0f1d6438346cb8eb21b2a347c7590d1d1b7e3ac86de8e3b1d6438e47118eb21c42369c7650da51aae3b286aa8d431d94350472b8e8a1caa2cfc75b0b3d1c2e3b6876a8dc71db437146ff8dfe1c2a391c6ff0e691c8637f87208e2b1bfc38a47058e821d4237ec7410df91be63a086f88dc31d0437046d58e821b52366c7410d9919ce3b886728df71dc438246b58ee21ad2260c76f09811b3e3b786fa8d0f1dbc367460d8ec61832342c75d0c19130639184c080bf1a1c02f467f8d0a017a33ec67f00bd19d633e805e802319d400846738ce600422cec3bb0bae197c0c282831aed0e161de8187070a182c32f83870b3a18242cc8dd10e731e043bb87390a4d0e0e33183828717198c1c543858cc60e121c4c6630711356e32e8d5a8a4f198429345638aaa158a2b2c5550ac9398e0268e62890701342414e61808e398272ac55b1ca938260238e08953f156454f4e538966394a70bc2851c2d02b607d80ac9b6b01346da4dcf8bca373a73ac5d51ba536a63328da89b3f09a46cf4d8b806e362a6c7c0371b1d364e07e8d9284a3012c128441b809a) (ReplayFast.packedGroup 6 0x3c47f14e83886a3a0a241c437090536d621a8db49b3f00e46cf50bb8bca033c176431986360c6275cc2fb1d7142e66c08382a16f163c2ca8f04832f09dc0cb50b584e208c2859c0fd0169135e220858c899f133c26b862ca163021c78385e501a142be328836ca15b07b470f50ab8082056434050a984b6157c10b8228a14f0a441708e70a14b15c420c50a381ee122c0f58e24a143179424f509f8216057c0d48126a13b099c84dc1650d0142662e685fea12f0594328851ca12b001c1f5509381f641c2848c0f51ced423e2d885bb09494236198812aa1171a2c10650078392401a844c5a10b620b0a00ec03b01fa11a403e801d07ed1b7e36f86c0a10f025c04a85bca0b703f482d4319863200aa842c5dd089e172c2de4e2182d238827c7cf8f07d53a5e3328e96a10703d43bf4f65862a3d92840c43708313c9e26d84d90c7a363a175c0751e4d0b8e17585b105c51e263c4866ea0d741ac237507f9ece22c283ec64f0a1941ee1d188d2a0f303cc712507786e2369a83ac61706bd41ce1eb85fea0e302246c1506f8b9609e42fd8dfd08dd41b63188f6ca0d7173c6c18470a0d3176c2bb4f1b82a63c6a833c08120cd090e16b8242a0cf03740505065855a16f2831c2170479005600d801502e6110c03e4fd59faa0282830c43900f940e60429038a0bf078c109505d886e122420b505b88d202ba650c6510a35090e2b48242859706d465042c1858216a41654fc3864e0da209dc13b0d6210121b5c3db06d63f0c1f6505982ee40ba7acc02504a20c847ac4f8f9f1e14626d8c1251b62080a82bc0f91b0512f623484bca0ab03a422f80a09c77020c050413982aa071c71d8138a0a709ec03e50518dda1aba827c1db1d9537de1018df706d9413635e820ca01f0424807504b810e03c405750498886148a78fc0451e3d411e00a801b00f940d60f490348ebf01040e38dfa87c30f841fb474b8ebe1d2c2b75045808a0f6c73f504384f616322bcc5e10af1410619e8e729e5b056c796503f823e066281ec33d1b1540ee045808d0b7940d627b90348e671474399836e9f1709a47c5503988fa02f27ffc1d3095d23560178ffe91932354464839f123940de1ed8569080540d60b68ecaa06703c46c1503189861442817c03501f201f2816c485091a16f2815c491092e16f216cc2d905ba16f2814c1e91d95409e273813881470a74051502584b20da2811c43b0ae2398a715c2051c56146233fc67f20431bb41b4501f808610a42b4867f203b1b541204ed78062056402084331dad13ee0aa810d038e38ec09b411b89f6046c0a7501b84be0da280cc41d083e01d401180d4a02f094401080d09f1b03ac7c65015897a404e2e58476a023024416c80d4a01f06d4806c2051b62049a805c2db2013094401080d4a00f021405d46ef8dde2e240d08b909ff73fec0db81a114653fc62738ab69f37023c6eb4b319fce3e6a57dcff115f62cc41998a84a00b037c537500387d2137a4cec5691339391e0a98109026d2bde57b8e47161540061998eec9fff37e435181269ffb03c404380d09fa73f4c1014ffb958a067c51f4ff981ca3fde041809e9feb15747804ff381de03845374ff19fe22a1c1968a7e9fe30cbc1988afc9fdf2d142a88b4695ef098412d8af69fdb3fb40d981a114f53fb6543819d15893fae07280ed148d3fa67e7891691cb239c2bf88e49fcf006403080ae867f0cfc7e84fe5808600fc5304fe3810e03527f0cfe1165e095c58e4fe184ca096c586479d88721e727efcb6f0aa22dd2396c19d02161cb237ac59f0dea0e227eec1a315a52a460aa815b15623e4c5484fdb8e6214727eccd8f00c63e727c9c1671f253f5e71680ba9fab1a2c1024fd38d761a9c09b4fd18aba3e9a7e7c559122a15fc4894fcd88de3f2e00f80ae9f932b0c55e833114f53f1e2af8ae69f8b055409c4fc38e0e1ab27e0c04500822ab27dfc61b0c4e15642ad850d0a16121c20c4fbd8a9e15345b64fbb8aba09d411a479d8ab2156c279841a8f371e6c3ce807c9f7310f41fb4fb784de0d72711c61b0c52388a7cec0371f393ed630d862906bd3ece5858a9706622cfa37fc05f0dfe0fba7d8caf5034606d47cf8ad7152e018c6c74faf836a06e45174fad9f5a28d40d181b514663e045174fad837206b40df8ab91f0229f27cfc1a31f3d3e363408f8c9f5305e403e82771f513eae1a682e49f5309cc1624fa784e608d27d2cadf15b20cc453e4fa396ce2dd42738ab29f4309ac1284f9f95ae06d40dc8a97149e3e760898f9b8112375a7ccc087015d1d5e21d87568d071a0c28c4f9786da1ccc28d4f958b4216a41744f93822204ca7c8c3b11ab91d5e13787569f1f1c1c398450589fa14143164f8d8d7e082a7c5c21904613e2607d8d829f0f0c74326835e9f0b0c8c149838e9f07173c1644f8182e6363a7bfcbbf19b20a746844f7d8b963dee25d8f7981f211d21f8c5cb09720fc42394f778bfa0f627bac17d1ee712fc2934dcb9b961d9a7b8c4c31ae139e62e0857f1cf13b262618ec89edf171c7b6ce870cd11d8e2ab87629ed705a40a74e378d0238da7b4c3e90ac135b63328d6c9ecf0a241d98d689ecb0ed41a2450f8a7e143a7b1c3151ec3193c1af46db81ce0bc404f8e270db518362cf860c9ebf3bbc6e84f5d918222fa7adc44107ed3d3614083829183))) (q (q (ReplayFast.packedGroup 6 0x46462dd846ea0f3077483c518f99823b945fe456b8afe15aa897c2a701ce0a92810d0210d5d3b8e3178617219535de2e18d769d17103c24d49018c8e24026e3cdc70cdd0e1e1dc83868c1310548ad8e8b1dc6052c22a45c98cde19b42cc860889df17242774db182b636c274ec5e1049a128424d80cb1d39414e02280430add37b62e5910a9b87177c18085fe937b0dc46e448d791ae26f24e2c30b225d235e46b89c49aff04640cdc08f03351d062229052893b05041bb835e81ff0534327853f0bca033c6bf81f701fe370c1248245093a3bcc287850b012a102431582e90e820d7a24ec17700fa10e4221849c9b8714fc6e18de12176103c1488f0a81ff033c2f2810101fe37b28c6c4090939235e29688d6a31700840128198a313020405d5187856a424a8c2c43f0076011c07a8196974f2e9c0df8c0ea307113c259846ea303007c8bfc071026545f62f6903aa2c7172c76986290e02442a88bc12309c1444e08488d48b3f112c2cf4385877a0e12885c665222d42be13390ae827f018c09f4f418c8e15da2b7c6450add3b162e591129cf316d48854e4d8b863b124c7c0431e81260631b8e7892fb0be48b1473d9302263c1ff897c8e77393460a81bf1759166e39d873d0ec2383c2cd8388a2f712cc24d51798ab2176c2ff903b06163e228bbc3791b453b860848ee0a2eb0a0c1c1515b8c96456a8b9c57d0ac545c61ef83f6a2df177424f4f698bfe11bc2be8f688dbf1b7c1014eb18bba3ac28b2c63d09b213741fa9164a2db172c25c83f50bfe111c26d516b8e060faa8b4c5250ec1459e21f84e0a2cb04c403e5163850a0b0a303c0cf05f2179475b4385870a35943035161850a177c17d82e4a2bf165c293515d8a16192c6da515b882a14428acc5dd0b9612cc1e685fe8aef17546e8440d8b12192c2ed840d0aed455e2dc82e89d0f42dc7435155830a250a773c5cb1dcd454e4ac8d6b132d3b9e01d803522263b9a2bdd0e50af5434e20783e68e53012402381ee841300940c84207840e015c10445c9a1a61ca2224c663050211242e45151a10e0662882c64d2209453e735850c9e0b0eec2eb82831e0945368438190a297033c2f28ded9bda16ec17451499b3e0d6a8a3c0b705d9451618a837106b9450e14882ec8bb311342ec46f38de60e228a0c30105c544fe714813ca27b16c4163513b8bae41b289cc24906b944de2e3906ca26b0c2c1ec51338baa19a2898c57f0eb544be2e682c68adf17442b747e587460a042e387e4a18b0c4485b90c51e9d44b61dd8ed8a25735847c28250a2530dd41af468586221a147a75127850a0be47a2500b84d6402a892c0f301a53c2e18f8f0aa24700e401b834aa193059c8645121852a375288fc0cf05c5436e14285cd05f6436a88ec5dd096617fa54fc64d153d4426259910921dd446e1348250a23307dc0f9808f01a9445e2ef8df08def177c37b51158ae21432729c4b31ca53b9e037803b006a01a480a8ee6a1df172c25990eea22712cc239c44f08e534462a78d10a22306f45ce510f81e61dfa886c6230c4e4212885c61b063a37540c78e33031a375a884d033093d441e81d80b2a20b17842bb51039c72419a2ecc5d90b3d44062be86cca1ff012c026857aa1fb16ec16250fb80f6094287ccd6f093543de10c82509c5f38bc1024fd5810603940cf8fd4a1eb042c09250f38112066279ac6811e69092e2d385bb05910886146824b044143c60bf8187121d43b601190eca1df113c23a50ed804e066a875d03303e943a607d80b08b9317242cf446d98b607345f9446788ce11b42de50e7a07602ba5d5c0fb01692e4e5d581b503722e4a872c04d082600aa871c26d04a1438607e90709cfb16c42da85bb1cf9437e0b6814e9e8b093c7a24ecd8c9a3b3286ec097011211d286dc2c720963ada86cc049008e07da86bc2e51c120bb286ac02301a5434e3a7856e9bdb17946f64e53889e172c729903308e9434604480b29eab183c7aa4e8d850e3a32867c24f21860d941ae8027219b05ac0a750cb849e1934366835d0afa0d9c32a50c98222053a2b1c5c10c6e158a37ac6630de9431e2ef828505f61734172834d0585431674390b98ee6166485c46f7850a17342de4607830e19bc33685990b2e181c37b50c39aae1b347c1c43b082d3c062e78f831e020b1a860c021004a064a743ce871ba13e5e7a78e0d0eb13d36188839b1e991d2e2ab874a8ebf05543af473382ca1cca7c7c1651f2d35f629f8d7c8ce3155c3384a5d8c562972215c42b1f1d411612f9020a01b056c806500f82aa403a211c4232089407e12d901e9e7b057479e50af82ca42ba84ec433213904e608681388487096c1214f599bb63d621b5c42706d541b631f906c827f01ac09f4f2b84f63caa3b6c02f0ed9425e2199096a11b0574846401d887a0072710c0491c413d961b88f64a073038c81c40a381ce028a81bc42d206d409e0ac9026a00309548004a9182c62a42598c0351661402e07a900a9e5f056c7974f0d81ba3c3279bc25b1e6d3d2e12f8f4a9dff14ac77f50bf84ea135a856c48b2159429621d90a4a17b05dc8244eed84aa3bb21f8c45107e13fe60cf8ff88ec7174c3b14ee38c9a3b8a784c0dd1e113bae1388eea8eb719143ad456b8c8a15aa7ebc0e105ea3f5c36c50b181e242c2819c0872065404607a90109fc7) (ReplayFast.packedGroup 6 0x46c27b8c0df01d6298a77cc1cd14ad396e72d8ee9838e07245294e79954a04445414e5b953a074c52d4e3f806e15742ad808f022600aa71ec6bb0405266e4e889b513360e9446749d19c7a0eac1ce89d09c7b24a41cf88dc9b7b2a8c55b856915592d6e7ce806120e1245e48b88b8935b26b45b1497192e22ba250ec47b1b6926ce4d9843308622db24d9cef916f126be214842716f126b65b98569162925c656d856915e925a67e38af492cb06340c78dd692bb245c4b688b9074a257248bc91713a20eb446e491787460e84494482b885e12c23d8c55d229d0f0e56e829b15c1007600e87b104f616d42ac83710b1a37d47e88447079226b46b483c312e23f441e48afd135a0f545708fef143226ac1128968878700741b889b51fa216d44d68d6907851ec600e8917105625941b883c90f622d3a4b2c01d122e16d44b2837107922d3c6b4897092cb00742da85a306e20c2c1e48fd1058520ae00e83c9003a245c2da8629169e20ac7e88b0b12ca3f641ca89ad12e246ec4da497192e238fa4d6c5b50b4636f24b8c3a90746266a4b2c917003a3f445858b4f0b6a168c52782c9054625b44ab8d691c7920ae1b8801c8f633f4477489b48d9f156413d84d68ac328d456e829d15b10cee119833b058d0d86137825084e309ac6ed401d84e20f3c3678361003a16d431485a30c260d146b482c3136a0f0e8de89d086c309c400e89170c3616d431485a30ab21574309835f06ba05a41e7834505863e4c57d8957119e0eb45a7826f04a2163403a912a84e3007471189170c3616d431485590aba09c42b082990d9e0f0c19383b71baa0d7c1ae81191f263ecc2fb826f06c2094403780750f6239e46eb80cd1c491b3e30d862914390f0e2b0801d122e18a4415917b1c46186c31386290c260d7c1ae8965078609bc781844123850f0e14c8b3f165e2c2c57a8b5b02c2363414e8f710dca293c36790331cb60f0a415c561053209c471189170c3616ac2da862910560edc6ea835f06ba04646eb808f12ca0ba44b88ddb04de396a4b2c5590aba46da2b0c271003a245c3098fb72382158445c853312c915861cc861b0c4e18a42ac86131eca26b44d785c10c6e0d7c7c98e4b13661dec3bc86410e921c2c32985610a26400a8e0c9b51eca25b28dfc3010f6146de186830104a13ede314861b06ba0d7c193801d122e189c3098f931f6609bc7818441088e137a1b0c61b0b5618a42d185ff1f6e3c0a138c6290c3628741ec401d8c3618a400e834d06b900762ae82712382471471186290c260d1c2d185ab06c2059c2ff861b237e16d42d1822f058e46dc00e91b4a38b184c3138559217e09d478191c3888e13628e0c61b0c520ed48dfcd9f06b946de22186290c260d1c0b980390b6a168c163822f01fa01f2515c46907ed28962a78b62923f15642ad84f90835245e48b8a25143214e448f427184e228a61858232943b0c341808ddb06b9245e51289170afe15645148a1c922f156448b8a298a72248a1b0c361236e0d32512ca250ab228a42bf8a2a9f8f3f1c56c51bda37625b41cd8afca25744ac10951bb944a08944b651b986623cf28dbc3711f6946d6313861309b146ce078807c866b0c441cf8334a36309bc6ed51af8c3618a416d835c85631574158914f84e208ca895c5ab0b6a3ed40f082e8a23310fc26e4f2f80123cba7d0cfa106b93e6e5818b6b0abe2d727b8c1d1039629dc56b8e6d82323e6a72dca7716b60b4c5974df5888a3c0a491c927123e15fc49148878c7a448c73647b18bbe3732268cde7063a37d426883c9072113460098e791cb6221c126864f063a38cc7358d71029a37d40c687b121ca00ac26883e70b760f246b44f278986143270dc4431c35221e6fa8e5b04da0f24895456f9c161d342b747b18c9e0934872914e8f2b00a412684188027004c6b083c91be9004e00988050f3214cc40840139ece004c3f687950a661fd2009c9bd1bea396c136806b00d201bc00982cb0f571f041d3882885970ea41d6879a802f14ac44340139bea005c72d826d04a2004c01b8035029a193c7b886151e4e1d5c28881df03d61eac5c983c90bf20b2c1698bdd03722e12165c2cb18491eae3d887c10a561eaa793c61500d601a401d8ec71e4e0f5488c84f320d13dc672d8df504da376c7b840139bea0c740a68ed307220f1c0348013234a03540f74e018bba0134023844f1c01358e3208d62a35b17547ab51ab8872110c24d51a98092013428851a7815e02d42e6903aa34b14fc0f95061809a4182869c44f07e6434a71ac2631c69451e11d9146a3470ec47608d5d1ad2044c78851a187460a041dd877d8bae1df28cfc13504760d6a8cec0d11cee3aaa85bc1c917e91d6e6ef874d0eb5287e21b841a940f287c50346058c0a199a6e0c6491b81287e85b8a1e8ea715542e087531c9519ee33d8388870f0a0c1c34f038ab216323bec77d233a1814781519d9ba218043be432384ea08ca149c3230526378a228c4511bd9457e6ac8737097e457c6e94dc18ba637028cdc6451ed9245e48b8533140d42e6044802aa16f14cc48b4e87a16e3a1c85c8666a33307cc04781f6a2f718f401c8037069126f618a89bc8d93113c8bd400584ba0bc436e86c90d02001411351978afe1d8a6dcc6431b7135de2aa8d769d73173475c51958b42126a8c9c3b10329)) (q (ReplayFast.packedGroup 6 0x2b961a98adb05ae2b92121c4290da600fc31386130a26427426e8adf067e2b6413090ab153a0d4c572824315b535f60518d7c9c87189c2ad861322320fda47bc57f11ed35f62d983f90b5602dc2538d7c91bf237c29788f89afb127c47c88ef0a5623c24f2c52b11dd25ee27b85428e7b09bc17340a3816e0fec2d585b301461cf455c8d7d095a2bac07181a914fa134c576854b085e25ec22c8693093e2ba423e84ab0e3238b481c818113c91a4e07180b70b5616cc2ac8db51ade11ec25084ab0a021c6472d869292f712b457580b70b5616cc2ad83f7086a127c4bd8ae89afb2ae40d68a348e7b028c39e8d7c92f711f44bd4d7d879e35f451981c3158935f60d781ad147d2d2e2d585a320e5274e01d86270ab601e403b806300e205dc4e983f6827f14b48e340998b6a16cc04c803b0c36189c31486210b4615642ae855b0c26013421a8d6f1cd20fdc23a84b5090e04fc10981491afa134c737413f82ee04fa39ec0b707f616ac2d985590ab603e4256873d1b6a10d46b784a107ee14fc3ce8b4b04251cf605183fb0b6612b42d580b7093e1cf45abca2b13ca14cc4f54b4b8076189c03b806313a745944e94a2b8a72279e29689e693b305bc10949d38c4e184c1fa84dd02de411c099497b92f6276429989d292f714c429d89e68e7b12b439e8acf035e0f3c5a2473d8ab211ec6da847d159a06bc1e78b42895b156c21e8a2a814702dc1fd85ab0b66156405184ad1c86022482d84a11b6a38a4721855907f616ac2d980b70112416c2508db50c36275c313851115262d9c0e08b4b230e2cac05b85ab0b6a15645ab82e905a61cf4299897a803b0eec00e4e43952606fc5254e2996de11f45b34d9b82d2413a4ebc049023242e21b1c55b087a0fdc2348362895b028c1fd86270ab6184c256843d07ee137423489d703be32860808b6182ee084a256c4ad03be06542da8629079e0e3a5adc0f9042512b6051803f07f616cc2d1855b14fa2bac0718b5b087e1e7481a83f71b362ba454e845908ea43740e0847d02a6042457080ad15ba2d8438d84ac96c300bc2ae86a10d0204a4129825d064e08d456c4b5b81462cc6313861309b9275e53e8363837e28d2051c0b707f600ec2d585b30b46156c269811301460d8c5988aed15d62d6c6eb8f9d21ba28d41fb81c308c2110421a8ae115ea127c574903d08fa2b7c32889d696b72bac57680b70b5616cc024804d16822a7424f8e4315d12cc60b78d8f03be468c0ca43638146044c269803f016e16ac2d985590ab62dd45788b6f0942152c21780e31b6a2d9c23e836307ee2cc42208a4b16f600b423081c309562d2c38d903d213a2cea1b1c16f1b1e044c2d985a308ea43745ad8e930331028e269803f0ab2156c21e83f708b211a45b08db506c62dd45258af116ce00b404080dd038605bc2138b4b1b1e40f41a08b3b1612059412f86810d1a028c1e58b2a86c7116401f861b0c4e37ec1b18aed146a2ba4272850d005a020406e81c3084e3e4c5708341207a2b6456f825f02ca1a0402f868d0e4638a21b1c03f0aba37ec5768a3515d2020406e81c3084e2b8481e8adf02ca3abc03b8167026208d454e8ad909ce0d8c781873119422bd2757cdfb207a2b7c0b28427005a363c8148341153a2b64273825f06c61a04398868d1c53146c051865115ba17ec57a4dfb82de077c7084b618ab610f425983f696bf076c10949d593aa14c44f24b5d89ce04e25a8c6a702792d0630d8627009201342864b33808e3aba591ced71fb52c061698fd695cf05cc8244a438222375a1fdca4307f616cc2d189df0bee11ba521ca4307f615645b08ae71f9e14ac48e857f12412b9e2ac852d0a66286c545c57f142d277e77f89df151523962ac88e49597153c0dc88e293bf14b429889de9557281c295852d12492a2e77f8a6b923214a44754a43940e0fec521852b1249290e503852d07f527763a68e0a917b186c3148eb287f70fec434890716be46ec54585ab0b66189c2da85a30c26282429d84d913b605cc237847701fa3e7456581a3035e2b9c5a08213079607945a88b2305d229ac169898287f716cc2d183fb013611dc1fe87a9921e14d447043fd8a6e14e44ee43fba3762a2c309862709b205cc5af85ab0b6616d42d18a4307f614dc29c887113ba3e742378acb01fa068c0d78ae71682084c1e581e516a22c8c1748a6b05a6261a1fdca4316be184c31384d90f3a2d748dd8a8b02e616ac2d985b50c52168c3d7890f1f3a14d456588e108de03f41fd8ae7042607945a88de314d623441bf8b4107962c8c17482d311790fee309862709b2168c2d9890f0a6a238423784430f5e46ec545803702e6290c07e807d04a63e74565855912161ea42ae855b07f602a4015810702222aac0e3815523762a2c01b8dbb164603ac3af820307fa38a21fdc253148646ec54587af1f3a2b2c2ac890b0f5201148198b0114d6037c0e48379166605841018dfb0d760fec3494b01915e24242ae88c5046e089458051c793e223ec29c89f49c7f011c71f4a1f8ab2156c50f51c586e23e4a714ce291f89470e15c8236a17315742ad80352171470613582db1bb546f61328f1ea377048c8dbc6270c2613826fac27b1be944ae0f38e76a007010c12d867c9feb18a430982b1068e3fd27f7c08701591b7e07586df05e13ede2d585b505d2) (ReplayFast.packedGroup 6 0x2b7c13b8da3086a25c41fa8ab90ab211840d688e682bf2bd4575843114fa1ec451a80e90fc223cc0ae815f15be461457648f38a362b648e08adb042e010c57a8261006200ec33e869f11e63c5455c48f3a3822b6c07a80470aba156c0478e6d00562a74083898e8f6329f42d585a30f6205740af8adf15da46142ff47b1808e156c2ae803b010e00ac0838a7d15d62bd428d8ad90c4e184c47980ef15ba470456d821711ea0b3447b8e6d157206a44bd81250d3a1a1c79b87b115d125ee1e98fa491ef470447b48f5a382011c2ad855d0076021c01580f10c3618a47f180d106ca16ac2d9855903da052487c48f395ea146c56c826100622bac21888f30cfa1a7c023855b0aba00ec043802b020e29f459881291f4a46143f048f38c4e184c022804115d22a743d8c435123e137228dcaf50b56168c28d87b111e63fd42ff48f38f622b7c57a851b15d616cc2d1855d09a62bb432887e11dd60ac451a847515c2070c23088e88fc316ac2d185fe8f632bd428d8273067e2cc42a1c047007616cc2d1855b087e05e41fb91b308e9146e023803b0c4e156c21e80f707ee146c1398fd100fa05e48b2451b8ab209045748429095a28d4016855d15be146c14c87b1046e367c56e832715b6039c14f8ae1068229f41b1815d02561a7c801451b95be099c2ac824115d210a4022855b087a0fdc22c84ad146a02942698a7d1fea0d8c0ae8add01ce2952052c55b087a0fdc22c84ad146a189c2ac861315da137421981650ca238fc55c81ad01060294346872f0a3613945788d6f09162ba42a184e703da2a72053c4d314fa156c1fb8459146a00ec3f086a30d1e1b2c05380a501ce002c56e8f4b230a2b7a3f0ca7d008e16d42d185591e36423454e8adf123e05b47d48d9112e222d234cc27b1b450c8e256843d0bf60c8c51a8add01ce156c1fb845909a637d453e8adf06c60574053868d0d4204ac1938fbb1f490c8e2ae829906461582121c3f70b66168c7bd40bf8aba156c0238087017d09062448db4817f00ac313862903c2077409040a387f6028c05f82430ab20fec23d8db50c3616cc31385a30ab60904714869909a605bc47983f708ea03e482f87e091e711045a546998c4e184c26e855908f636d434c8e2891db2dcc23e8b6a8d3316cc2d1855b087e0fdc23a869901f205dc01d88f30c3618a4719424187f60904313861309ba23b421e810112f623d2514c1531dc125ee02588f78c3618a41b248f58c4e184c26e8177007623ce03e861b0c5244a2476c43d020205dc2568b5f009202dc01d8e691e420524590469983c625ea120c3fb095a02dc01d816f0482012408886991cd109061fd84d30ab610f41fb8459095a156423d8db50c36189c28682410d1a419c2a08a4a84830fec269855908f636d421e84ad007623b45b38a4b04822dd2476c4d30ab236d4313861b0fc314342a0424181ba00b40b78101007e02dc2d585b50b46109c47690ab1d5e2a9c19f8d9115422a8c10b82410bf609ec1738aa5058a01f414e82d10fc1090655186d31b7a0902476c16f02021574129807d009617dc57b8a291fc1090e2ac847b1b6a156c574847d15d62bc421e84ad07ee28d422c90670d1a1a8447684d315da1b4c51a80dd005a00fc05b824315ea17ec7db8add15b60b4412b823d1d5e085c56f833f15b123b6313861314fa137478d8a9d02da1a5e27b8522817f028c1fd80bf0d2e2ba4476855b086a0fdc22c85591b6a013405b85ab0b66189c3098aeb09421e74576842f11e613747ce854b0d262ae2479c5b30b4611d2476cae90ab236d42438af08d2f0fec2ad8697087a040425683f708b223b45228ed71e1923b62ad843d07ee22ee2ac87a5896636d234bc0b707f61a542d985ab016e127c1fd86971176274c1fd84410f4a156c1fb85b31efa37f245dc0b70b5616d413c826f164a2c4c17382d111751a5e05b85ab0b66156434a849f16d623d447b88f28d2b16ac2d985591b6a12846b7853f0ab610d41fb85a31ef22c8205fc0a307f635f45728695169602fc2ad843d07ee116478681c51dfd02fe2568101007e02dc527842907ae28ec0708265017e1a5c39ec16916bd1a660808b5e8d2f12b45188697145e054c8894697895a28c421e83f90b5616cc2698a491f7e139c4768dfb094902fe070843d095a00ec51980bf1462074c7ff86970d421aac58640bf9466021413280e10852040401f80b7009238840b48e69020e044451788d502ba28f46c88273147228dc1688217017e3cdc36a86988d2b0fe434a80dd01c21cf425685fb14753b5e0e28b208e7b110405b85ab0b661cf234ac55b08820fdc22c83f9016e16ac2d98695038a3c342fb873d893e291c4e987a5205e09e4137873d164e0b4458a4b0d9e36043451790271dad1a561fc80b7161a17e434a80810e7a3bfe0808b208d2b02dc1fc85f9161a156c22083f708b202fc34a8e27014217dc39e4ed789a62922590c9d304251cf622085ab0b6616d424f8a470f4a274c45d873d205d2c3616691b1161a2c5416885f9164d2c362fd8b21059a46c458682d316212c8616882d70bf62c82757c42721352b962ad8aeb087a12b41fb8a3508b200b404080dd01421a343448e2d017e0b3457291b115b60b44737c5fb15b92b96350803f15ea10a41218aed09a629f478d8a9d15ca2b7c0ae82670d01)))) (q (q (ReplayFast.packedGroup 6 0x12c2ac87bb0f6e1e9c77a89ad014a15fc3b240a382a20fec09c842f0146026419e82770613068c18442778b46028c19f86270b660fec2568139136602647de803b0b5617fc13b80fb154a0d1c0b188f516da012438c8da322ca021c21a8a71093e2d9423e88df11dd0d1e2d585a307f612b42ff80fb04ee0cfc04c834709f62bdc521804720960fd46d14a4394be290c53044fba3820d4c27d8a52954b2b5c5688abd02c600c41308a43157e470452b803f1c6d290e01880431c6d1c660248a4281470fec256813901323ef45588ac10132146c1fd84ad136616ac31485a30aba184c2ff8eeb068a02b415a808717561164051871915492b06558813907f612b404c85ab0c52168c2ae86130bfe3bac1a282b5175611640d180a2956304e40a883fb085f0c14099430983762b12182c01f095a00ec2d585b50b4615742ff8305015a3bac7c483f506110c1600f801b0b56168c2ff8f8901f60c120a8c3fb095a04e44d980991f7a00ec313855d0ab6184c03c807700c601c40a883f722ca137409684591f2639cc7ec82350056021c217871915ae2a961a38a768e3326cc04c80a3068e29bc5388a650ca21d92051cad1159e028c3b2442f813207ec1fd803b1f62109c0d18ad1157a2c8c54c44278346028a09cc3fb088204e403b8f028273156c1fd844107ee11645988099095a3ef42ac871902c6109c0268db51ade3e7423d84e5085e2b3c0d18139155e14045b7442f885e12ac70e8518884f026438c816307f6110459884ad1f7a109c5b1842f1e060194129826f04ea3e745898b03159a010c01881a31c6d109e38c83fb08822cc404c84ad1f7a2a947818427008a058c032825304ea09e47ce8ac1157a00c47c68683038a139427390c915312a9638c809907f62cc42568fbd0346109c022809902c60fec22084ad154a3c0c129827515622c12552c427008a02640b1855b07f611041fb84590ab212c438d87210e5e1b0c2c690bf0a32081412984e509ce071434090c900622a8238cc3fb08822cc404c84ad1f7a299c7ce8ad1154a1c645b24ab1806238da552c09903460fec2ac8d6f09ca04e4558850116e91c661fd8b31013212b47de84410ab60fdc5338f9d15a22db422c85b3084a12c438c871f1c5a1b8453e8a7101e240cc6fe906f0532094c17b8b2894fb072481c4a6780ca3c0a4e9cb5d155d0d8e2188a4f149228dc0b1854d06c5030604c80df0ab20fec21e8fbf1ade25ec47a8fc1095a10c40608a4f149228c45228a370a9a139c1b1c2610d0503061fd84ad0862026406f855b087a0fdc22c803b0b561574833868d0d02094c57b8363009600ac03e810301811f862ac83fb087a3efc6b7897b1f82156c1fb84590c4e184c26e84ad013200ec2ae833f08621f8402380f71c7e00ac6d1807f04a609dc47989af81d6039451d48f391ea23cc33e8e270142263e2a68a4892f726bc5b2843316d523d60b18155156123ce6fc867d0d82389c10280a11462071c51947e188623f0453b8a7114be28b45298a6d0866058c2a6826101ca139c34147b1808a010c589469596e61184527456188c2419a28dc16302c22ce2218c031005a28da1a3c03f01320fec2ac81c9068e081416686bb0d8238b4257847b1b6a0d8c6fc8031160a40e4581436384a6376c57b4347839238bc803432381da4012121ca51151a2a3c0afc47d1535029e017803114fd02965bc8ff116d502661fd80a5014e02620acc2631e7904a655b84291559029e4e980f30426078445e40a395a22b5c3288ac28133029c05280a307f6026452886290c260f5453283cf14ce0d1c0e0832f017f2334463852b118902662ac84d302de29c405f80991ade29b409484e714e6417c5294099817e05bc269855902b236d421a8695095a3efc5af809882b3186c313850d20be141a094c4d314e229dc1ea91c714ca194455540bf8ab601d412140a787f6029c2fc86cf0c3616ac2da862905d246c41ae40a787f611042fc855b07ee029401d85ab0b6616d42d1804701e617dc053812902ee11d46fe80bf010e09bc17280d082530fec05285f71662029e0798047088217e42ad83f70b6616d42d1816f1bfa11d48198275079e0b0a052c0a307f6189c3098a5b014a029c367812906461372094c3fb0146296c05380a508823c0c56f8a7d02ba156c22083f7008e00ec2d985a30aba09d456c8fa508ea021c01581070252411435240a78ab6029422083f7008e00ec2d985a30aba134c57680a715d611d421780f1010e00ac0838111025a04bc54e8dfd1f760564129826f04f22b6456d8add0062085c077898e814f17dc052c15f0bfa10f407b84ad0a362b6431386130ac2029453e84dd06c6029a052c4ad146a2b74073851b0ac22bd42ac824115d210a4022855b087a0fdc22c80f715b2098401d84d31c7e2bb40528ab915be06b4041817114aa02846c881590d1a2b6c4b88a9d0da6085c11f82cd215a2bc20afc7e102be2bac023803b0aba156c21880e9146a021c015811107a63ed2218c51b15b2470456d821701ea057c2698aed1c7e2bd4575843104c200c4023803b0aba156c3d88a35010e00ac0838111153a05644c747b195b6010c2698aed15ea2bac2188ad904c200c43d88df90e6223cc56f854b212d23ce57a8ad915b600c43d8821704ee368c21a901f15d11ec62698aed02ca) (q (ReplayFast.packedGroup 6 0x10be1fd84ad085e0262213c3fb0016090c1a3809902b6157477584d315f604ac35286ed095a109c217c05901da0da459b442787f6002c12183470132056c2ae8eeb09a62bec09583638d3e4132121c3fb0016134c2ae8eeb014e03ec2568347087e026401d8a8f0a9e03b4121804902da247c0cb807d151a2a141298045084a058471b424387f6002c2698a791f6a02640aa83fb0016134c2568a8f0a9e03ec1a38e4308b210fc01d9185032e294402681cd151a1094121434787f6002c26980991f5e04e48c3833b03762a1a19dc1b5013104e61fd800b09a604e404c43058aba3f847758af684ef16d42d1855d15f20cec7e8425d9e5e02820afc19f1c7501e60ce805f82162352005c09900be002c03c81b9131d01e600580990372002c313861300f2137402f8099034606ec5198a3f207a17dc51e8a49149e03063288a068017057c313861307f601e421e84dd0ab60fdc02f80990076186c314827704ba030425d843101ca002c182826b1b4601f40b3835e860b10bc597400b87f600ec03c843d0ab60fdc13b8363018202640af816300be1564218802d060a0904213800b068e38e2182c09900be01e42ad83fb087a0fdc0af827700760304218802d06c6058c4bd87b1060a1a04346800a818309dc313861300f21374024801b00c6388c3f0833f0181002e13b809902be058c2ad83fb00f210f41fb845900be00ec2ac8431001602846b7807f1f7e052c6eb43638c4e184c26e855d04a62bdc7f0833f046a3ed4024810322c9002e01680a120ce002c53b8a61203e29b2182c2770132057c0b1855b07f601e421e83f708b2189c30984dd00be00ec2ae804701ee10c407284fb04a62bdc8b2823484bb09dc04c815f02c6156c1fd8079087a0fdc22c86270c26137402f803b0ab203ac12e830501ee09044bd83630f6210c427dce3f005a1a0433a868d014201fc004800b01061c6455f8f3315310d8e13b855907f601e4182824112f6189c309843d09ba38fc12e809901d6057c0b1855b07ee116402f843106c601143da87b90f7a15fc5b54363805a29543408299053a1a346cf8e3b15790c16313861307f601e421e84dd04ee097404c80eb02be058c2ad83f708b2017c182842708620d1c1b14431949e10be2a68fe8884f156c21e83f70ab2011401f87a514d90d8e016868114aa1a3414c829d20ce367c52f425d84ca09741318b0b067e2cfa1a3c3fb0ab225ec2198db5090e2dea182c09901d60bbc13b815f02c6156c1fd8079087a0fdc22c805f1fc23f94182802d068e2c74530843322050d1e04c805f00f2156c1fd843d07ee057c13b8305005a3f941778fe101d6058c22c834714ee10cc2a68e36847b002c11e4347805a156483382d10d1a1a243408e2d12f6287478443058b6a16ac17782e7145a28e42a682d1117d057e13b815e859309ec6fe42778bee01e20afc6270c260fec03c843d09ba156c1fb845900be292404c80e5060a389c0af802d16f209dc4bd8ef5162e0b2480143058142419c0418a711c7e2b42164ca490b6a168c2ac8a910a360cf419f82c9168e2c1c15188b484ef01e402f8a4902be25ec5bc8b65008a0264072802d0ab60fec21e83f708b2189c30984dd0076012c1828a7101ee38fc8e08ad11652020c13280a111e61a347c9827722c90c16072802d0ab21574833868d0d1238b413b8251059a46240e88b5484ef094c136851b1e3d057e1fd85591b6a121c5ba40a58b5616d42ac855d04da09446c881031d0901e602f80990b66168c23a815f00f229242308aca80f302640af80ed07f6156c2d1805f0b6611d41fb84350882108403c8e431f7a058c05285190e5e1afc13b81b9034606ec5228a33147e01146c7834106c509de076820c814b02640b1815f07f6156c2d1805f0b6611d41fb84350882108403d807900ce390c7de803b0ab2139413b8f9f16d6029434a90c911ce07141ff8a9a84ef168c2d9847504ee099c13083050372118447288e8860b28dc19f8a3c84ef168c2d98475060a3ef42ae8277005a10c419f8235147a0c9c3288732860b0114522830503721ef213bc16301da3ef46fc867d0e62389c28e8277068e3fec1e48426868f3ef47e74305948a06e423088e484ef38fc13b8a45060a29b213bc4e50b4616cc23a8fbd09ce09dc8148a3114a60c160dc856084ef16cc2d5849f14e638a44ea8fce82bf0fec2ad85a300be16cc23a83f7086a1104210807900ce390c04c8fbd00762db45238b7316c6058c01681b901ca01140af83050d0613942738277155e2dbc8148e68860b099c1308b37067e2c1213bc4e509ce2abc5b781ed2191057e089811113a62b3a02fc09907f600ec3138613095a017c06d80ed01d60c8c5938047010e375c0af84dd008e00ec0438dd7025a0c120afcb3104f204b46fe405f8c4e184c02f84dc82a307240af4139834606d453d40a3836a2a3a02fc13907f612b404c85ab0b66028c71f89d71f3a01345a08fe7093e11640a8805f14ee0294476885680bf01344eb88f513663ef413b805f0e421c8c2588b6d16c62abc273851880bf00f41a3857f0b061e3c02f4347807a156444687910b0a017a13bc04d13ae23d44d98fbd04ee1c84391851d16da29c45b2847d095509de2d5804b007a26cc2d185ff13ae23d42ae8eeb230e2bdc02f81bb00622bf20a8cb41009a) (ReplayFast.packedGroup 6 0xfec00584d31c86116405285a30b6611d405180791f5e419c2fb80a6814717dc527406580ca02641fd800b087e12b4051816d0a9e1a5c5b740a387f612b410286a50dda1a8c0328099014a056c02e800b0a9e2c9c5578b6f00821e7451280a3166e098c106836881470264052815b005e0fec3678b73014610c2106c3270aba0cbc1988b4523862c12102c065014a02640da854f1e362aba09cc3fb0016029404c869f1e5a01942698e4308b204e478d8205095a08344eb854f155d083603280990a9e2b3a102c00b146628c481a8a4a80cb0264052815b005e01741fd800b09a6390c22c8065095a26bc7d782050456083435e86bf027228ec8de8a44841b02641fd800b09a601942568faf00ba26bc052815b041908ae03283fb0016134c45d8e42840b02641fd800b09a601942568faf00ba26bc052815b04560814826809907f6002c2698faf00ba26bc052815b1c86116434f8139025628f419383311f7628da102c09907f6002c2698065095a3ebc02e89af014a056c7218459040908ae04c83fb0016134c03284ad1f5e01744d780a502b6390c22c8df5040b293c82681399c4e1a7c12e40a380ba002c1fd85ab0b6a15642ae82531fc2150c174825080cb16ac2d1805d0bfe0fec3678151013202940ad802f07f6002c21f84d30ab242fc2c6806504a609bc09c8db50f6208143508681045610940518b37211a2c12115c0a501322c0c59a81b5211908160a88099014a056c35f81b50419054602e809901da03ac5934139813202940ad805d07f6002c2698e4308b211ec09c86bf0e3612a40518b2701d6083209cc5a307f6002c2698e430b6611d404c80a502b600ec2d586a10272127c0438dd7020e0cec09341398d42168c1fd800b09a6390c2d98475013202940ad803b0b561e7425080871bae041c0da8126814b0fec00584d3014a1e7454940a581320fec00584d30b46390c2d98a8d014a11d40a8813913ae29e40aa808908b2017454180eb151e10942a784b10e421b0c38f86e1041607140e68a5101e2034481982cd05320bca0a8c3fb0016134c72184590132017454180eb151a029454784250a9e12c439086c30b4616cc23a8207041a055453c89d714f6072c54440a587f6002c26980a50bee2a5a052c3fb0016134c2568a2f005a02647d7804500ba2a0c0758e4308b210fc01d85ab0b6a15641328429040a2a140bc80a502a22a0407b856905ce294483382d10d1a1a244c486811c5a07f48c4420580ba0fec00584d3150609942568a2f005a02647d780eb1c8611640b08f1f0d1a419c0af8a9314a2428c53d415180ba0fec00584d3150612b451780991f5e10fc01d85b50b4615640bc8d91150215a40a88a51008e386c7d4827314fe0a7445a415187f6002c269843f02f200ec6c88a810ad228bc04c8faf00ba2a0c72184590b5616d42ac80b720ce0b44173868d101e1b4c03e8f3704e6085c53f40fb80160fec2ac8151048203ec566415194da1e7453940fb8ab209048518b66814f2b5c53b90a316f501e60728f2d1daa057a02ec5a307f6002c2698e430b6601742fe847480bb0fec00584d3013212b402e80790a9e2a3a03cc05d0132153c04c83fb095a029c191815b00ba090c8c3855d1dd6002c5828a6f159e00fc5b7879d0bf228945b98261085201e2053c09902b60174121918701f60fec2568347001610fc269803b0c4e18a402380872382375c083812102da247c03e87b1144a094c13c80a711aa10942148b72814f02640ad834707f6002c023803b010e375c08381270d4a1bb48c2855d1dd612b4076842f160a0cc459b405d8486461c07d855d1dd60fec256800b09a610fc04c803b0c4e18a402e80ed06462a3c5828acf008e021c8e091851e5a375c58a8b370d4a0484198816d00fa09e41158b7280bb090c8c383fb095a0d1c00584d31c86116404c81fb02a22a3c53d80a714a207241b1869b1c5a1c8435d820500ba12ac349847d15190d8e04c81c907f6002c269855914fa12bc50e8a8c814f157477583fb0016134c0a88a7f095a2a3c1219187014e0d1c7218459087e026401d86270c52011c04391c1230a375c5408a850242010c12a8161123e2a342128f3482a303ec1fd83470016026401d8151008e021c8c28dd7020e40340e291af01a10546121918701f6157477583fb095a0d1c005843f013200ec0a8819706c6109c27d8a990aba3bac1fd800b09a603ec01d843f032e090c8c38fc9095a2b3c3148613069216ac2d9855902da247c03e849f04f209ac55f8acd15ae11f44ce44fb8216072480644278132056c1fd800b087e299452b8a6f14be294c12f891f14da0114212807886c7026409a836282a302640ad8049009a14640a88363821240347748ef882a30fec00584d31c86116404c8aad14a62a642128150848703ec2ae8eeb07f612b41a3800b087e134c04c803b0b5616cc31486130696090c2139185032e0c8c024804d093e13ec28c8363155a294c5508aa908fa0ccc40d43638132056c1b18f1a8a3302641918a6f155e073480744fb8b6616ac026849f009202640ad83fb0016134c30986290696156451284fb160a2d145378aaf06660734770882507fe206a27dc54f0131109e04c84270a9e0264121815b0aba3bac1fd800b09a62bec1a3812b0d4a1bb42568b3720362c12218c4291bf1))) (q (q (ReplayFast.packedGroup 6 0x41e21b8fbe80cb019407dc00b014f0fa48db4065803a28d40328a2d01c228ec052c3d11f69019600e8a3501b6292c0b7805d83ca084a00ec05b01b6002c07280df00ba01947f58a2d0bf647045278a3900f229141ed8569003a28c40528a33021a071c05384050d623f12053c079148a002c1f485b309ce292c524848b08864052052d0a314950076072806500ba3fac2fd8a4f01be28b48e08a3900f229142b480a5008e39b400e40a58016156401c80a51115007603280e500ba037c51691c114723fac2fd8a4f00f229142b485b50c521564519801d147e0e5446b837f148102962af8a36803b029401b871900ca039402e80df145a470451c8feb0bf6293c03c8a450ad2002c1588a370abe28cc2da86290ab229046f181cb11ae252c064801d1319029607280651466017406f8a2d1fd60294158806501ca017406f8a2d238228e451b800b1fd617ec527855f00f229142b485591482072c4a581ed149502965198a2f033a470451c85fb149e16d43148a3f072a029c520855906fe072c46b889b0ad2032c0528a44814f470451c85fb149e011c2ac8a4106fe072c3cf88d71136375c2b48149143e2912032c05d01da015c00585b50c5215642ae8613006a3bac03283231fde2c14023808723822d146eb8b15020e029c2af8b73021204a45678395024a1c6407d834b151e2d4c352833306fe072c376876d126e40940f68b371e563f7a094c55d1dd62c147ce8a8f20020a64849412580ca017447b8322821303b4032855d00ba3bac582832323822c5410b8047006a021c6eb81071fde015c02c80db0d8a1b2c35180fb1e662aba07dcb45006a0422053c0ed0aba01747758065160a0c8c8e08b15042e011c01a80871bae041c7f78b4500ae029c36286cb0d4603ec557810993ae1c647f68a8f0666049207dc05700b2036c79940a7842e016411482991f11028e36386e706d101962ae805d1dd6037c00585fb00ca29dc52f855f014629b407d80a714e204a40258a69025a275c1a98a5714ca04240e5865113da25341ff814d13fd04b65348a7114da07ec005861b0c4e294c28684e706d6073c52889411f3a07ba094c0df00ca029c0518a6d001601742fd8a770aba3bac52f855f14c215a41e9810994e229dc2ac8a650ca2288a053c0df00ca028c536800b00ba17ec53b855d1dd6297c2af803501b615642218109014e29842b4888d01310426221800b01be01940518a6d07b601742fd8a770aba3bac52f855f006a016c06d804902da01f41358a610ad2042438483ec8213085c02c901c81f7002c06f8065014629b41ed805d0bf629dc2ae8eeb14be157c01a805b01b611ec07d80490212110c0b6807d07da09ac3818a610e1a40da084c03500ca157402e8eeb01be297c05180fb009211ec536800b0bf629dc02d80db07d2189c30984b702122984135807d02ce128c528410980160f6c2af8109206d03ee23d80df14da002c02e85fb14ee157c30d862714a603ec2218a710a1a139c4fb820111fd03ee06f8a5300160f6c02e85fb14ee157c02d80fb14e2139c20081098e1e1bec1f640fb81be002c02e805901b6029c53090370ad21c4c36a8ef6814f012c04c40a381be0194052848714e502660cb8fb480f31224052406580ca184c00583e9008e3e7431384e080cb011c01a80871bae01748e085fb0aba3bac02780db0c52019403c8e0901aa0b341cb80a3014a051c083800b0ab22a645508aa3155a36f410b83db1e6e235c04c86d0814b15642ad90808147017404380db00f203541668065008e00d46eb8107238217ec2ae8eeb00ae016455b8b1d15ae2c2c38c8a97033a028c092869d0d0e418a03cc047006a021c6eb810700ba17ec2ae8eeb08f6122c244807881472a5c2ae8eeb16160ccc7d983c5169d026600580330ab2085c2af86730312283203cc62900ba4704027800b006616d42ac8b1916122b4c5b38b7b042e0f6c2af8569206e283438786731bc606244e5406580ca07140e38f0709162b4a032c05d010e011c01a8dd72382036c03280d508f6122c2448b19020e015c09b805d0d5a1c445b3800b206e17ec5bd40658aba01747758087008e00d46eb91c100b20b3403c86af00ca1b5455f9063157901e60838057026d019602e82cd010e02b48e0855d1dd6016435786fd0daa01e40328aff20c62c4203ccb0f20c62bf2032c37f0781017607589af1ee2011c0768b2700ba019401a80871bae002c1f486270c26138426c812d20961164595844300ae016c005879d164a0f6c1f585230e0613945a84065838a3c1c2458b2a80bb011c01a80871bae002c1f486270c26445c73c400b87f6026402e800b135e12b40a8400b81320fec00584d300ca3ebc2d18e430b6611d4052815b00ba157403c80a304a603ec053868d0d4204ac78d8327046a17dc57b8fb306a62ada07dc25304ca099c1308277163d01e603280a507f6002c2698e4308b2026407d807914961e7452240fb81320fec00584d300ca3ebc09c86a90b46390c2d98475014a11642ac80fb0252042478d81cd0d463f1434784e520ce35bc522412987f6002c21f812916ce247c55941298f3a2ab481a8acc814702641fd800b09a601947d781390b46390c2d98475014a056c0178459008a0fe433e8429014601e4053868d0d423c6c2fb8ad716f640d409440a78132) (ReplayFast.packedGroup 6 0x3b143ff430787761d6215acc151886154462242b1829a0d6a13cc865107e13443ec4277904214ac40e42718a5e1fb20bac017006e00ec036806f02ea09dc158863f04e20ad42be858d04f246b442284db00d601bc18342b582ea09c413b82b1002e18fc366884f0afe09e47054271856209dc19182710afa15fc366886c84e30c8c00b82b10c7e09dc13c82710646005c158863f04ee09e4705866d002e21b4178824f10660ef415a87d084f318cc01b803b0f061c2c13c43238a5214bc44043078e86148a179c3011b9d0bc61478e07063a1d0c127864d21761dba15ac0cf22810ac60ba8a0710a614d444b427790ee05d44248535112105d600b8e49048605d413b8877112214ac43542778afa15fc13b910110f614ac43642778d9a224a12ec5d51ed9090e44b8a070a5621ba0bac03500763b1412e817504ee216c3f785d5048618f441083a920d909de01a803b1d8a0974318863f006e09dc13cc6530a26136a13bc03500763b143b38d590a5609c68d6885884bb18fc01b803b110222443fa885d0c6646b43c287830e921c2c72686531b7220a428988650c7a395a00bc899002e21ca121c06b006e00ec03784db1ea61382120c5551c6108fe14f8cca845714e43cf422983a63142106cc91066632a2102c62b09c10806307861d09c106265c88c11033e301a0bac5c10b8e1fc209dc31506e245ea096c63d062a448a01ec03d0b96318c096818918ca010c62a8175007a367c629813b1736117c3f5884b053a157c62c85f118cd06260218c5502ea00f46cf8c5302762e6c63184370bea17bc8b88c5918ce318414e855f0fe505d62e6803c827700f42e6803f20662f52096cc61018f10d48b8403d807e2f540218c5518c62ad4559803d00ea04ec16f82e1018e04b42de413b82ea00fc5ea803d01ee03d40398075008631546318ab5156640ac3ca82510ae604ea0bac03f17aa00f407a80f700e6010c62a8c630b62087c128813b8ae217fa01ec175008631546318ab5007e2f54559813b02a240ac0c484110ae2125c24485ff18be010c62a8c630aea00fc5ea809107a600f41af8f871e161e2c1dd878c82eb318c01f8bd5156a010c62a813b02a2062455984970efe40ac10f8201082215d40ba8091007a1e4c03e8f0b093908060218c55048e0626631804318aa04ec55a803f17aa0544559902b043e125c244825104d609bc2ff417580f6102c128415181aa008c01080910126368487d8418827700fc5ea804318aa318c55a8ab305be0b6c170902b0b7a408c2ff86cd090504e60c683251da504b681186cd1cc5029e16882f0814b071c0aa8fd28133133426a862c80f3236c29588d080cb0cc461d401591a2234c29588da801b007400688bd153900360068fb4802319447c7400d801a004400583e90c4e16d42d18613078e0f44161833f09c100360088175002a003406d800b07d2189c3098d830032007c27084d90266110c8bb4015802a03ea02ec38f03290056008800d002a168c2d9800b07d2036c7e6816f0c521574309805d0266019477583cb06890056008800d002a01741e880659fe6298c0718b26802b0cfc008800d01b616d400f83c707a21daa008c01d0c3618a4052801d001a00540328ab9021a004431386290242036c00f809915ba038452d812d15b2006c053813915b6085c005807915d20f6c057845900ae016c02c8f3322d5029e00e800b07d225a40534139888a09bc6d18fb4825b186c314833f06bd029e0538539017314cc50140a7921214ac4894099803e2ae400583e90b6a18a42ae8eeb0bf602b44b48ae1072a06bc09788c88023007455c800d006a036c2ae805d14b603840428add1dd617ec56c80a70022013450f84370132041a053c55d1dd6002c1f485fb12d22ae402e8e5b04e2381c0f7893d114206144a240118016007457483db15ea013c02c803315b625c410b80110ce61c543689037017208fa032c00d003a002c1f485590aba019457580a721720174025804d14b6038456e8eeb0bf625a44b8888c814f002c08980a680cb00740324015803a0054096406581c603bc52d88f715b90056006801500160fa4313861300ca044c2704065803a156485c805d0096013444a8a5b12e203847374015801a007400583e90aba04e400a805d14b6038456e8eeb0bf625a403240158c4e04e400f86290242007406d8ab900160fa430d861309b204bc00a815102760cfc53a413b81b6003405784591b06043400e805700b6016400583e915b204ec15a8add01c2296c03c8ae907b60fac381896904de2b6c10b8f3282a32474507852d142d04ee06d8d830b6a0c1c3b54139803a04b630d8629014b2bac07180ef14b62b748e0836480cb2ae472d81ef129d017601a855d0ab62cca006c06500ba003407380dd14c6007456e80db166205bc10981e5165500367da806501ba007400691c107a2296a006cfb5014a17ec02e8107143e007402b805b00b2002c09683d115da2b6c4b88ae907b6139c202813b0e26003480e412d9f6a00741e88a9c820f186c31381070a19029603280e701d2007457580a5164d0176032805d01d2007457580e707ae2c9a02ec06501ce037406d8443025a04e4531807902ee186c3138f2100ba144209cc0a5025b0194073801d0bfa2b72094c00b07d204962d985a308ed042600583e92369)) (q (ReplayFast.packedGroup 6 0x4e02380128dc7086c11846d58b5a16dc24f46d38b6616ac24f46d1803e051c06845838b06432225ec0fd087a12f2367c1631c5509e607b804702f209e2342c1192199197632e86848453072411446cb97be326c1688ca28d8b31ec604833118e11b0e0f781f3019e1502357c17f113e455449d417f82fe234c0c089ba82ff05fc0c389068bc3113c2f0849e8cfb0124025835a8547012c137807c837b06f40db8c14853730f46978bc1037a19f211fcf7f047e0a6c1518bb8847f08fc5d9467d987a34bc66e867d0d5d1ac65df8c39036232c2357c33311510bf614f892e84733e2c11c82fd05c91ab662681cd17b11a8e1ce822a8d43334c68c833118651a7645989610a6625aa316cd9f060d0cae31684d907d2002a192c325031a0e42178cc3906623362176c5e3051e093c70382f121ae023c176432986520cac61c424186220902337c24f0cdd1a6e8b384dc8d2f121c2a046958c9e19346b74693853a3fe2346c0e5033e0292341c10b23711a062b8826f01ea0b6c2258141202d160e1388f928a77277c4ed845904ee14ec2c14349873e0d22339c315068919be2f08efb0822033c1768291051a13ec01581471d9919863c38ed10a56377c51386730cde175c2ea86608cfb2f041518cdc8ce71e1c7674661940226443a189ee82cb059433f45618986158231dc26921ed18268cc84fa8b17091c2c58a9e8ac33b1c6ee826f049a105432685e121fe1584283915b029605b422a80130949104e0a68d57049e178c766841309f603248a145f58422083c03e459f8cc2167a2f8c45b07cd064604481908bdf1d8c3a68e748bb307540ab842720a236322c2c10d03aa062a205c2d30815160e4ef83fd1411004e0098e1a8af7004c4b24575802641822b0c0130c11150e0098e9c8a63004c8b1451d8026459228dc0131d611466009857a89f7004c78544cd80264392264c0131c410c660098318832f004c0cb44b180263d42257c0131d2112b60098ef28957004c73544a9802636ea251c0130e01120e0098e1888fb004c52e445580261152229c01308a5116e0098de488a3004c6c8444b80263622015c013005501f6009807c886319940ca442f9b821d347a040ff802603fa214c14303ed109e0ab81368073039401c40a781c2029a052c10d0149109618b8886872f17741cb43958b720e521fec52d07f9108e0b4905e848703dc121425584aa418a205c0df200d10062ad845087f7132486943d18c7a3a6a1e5c63d1d2d0f1e31e8f64868b18f41a2403d808200f21e2c5cb1ed10f0631e8980872f113c88443958b5239f21b5c64d219d0da633085d886c700cc211435188be04ea1a5c3ad0752233a1a4c6770de20c447a7859507050d1e29c87ba867716842d3849e866f07440e78bd4866b152c65e43238932124c2de43078c7a0d2208dc16b02360d42165c0131e163782152c0131b6e37ba138c31504e109e6009874084ef277c48342718c9e3b22125d05b09b5090e24480d282eb193c283850d029a151a0afc35b1d760d7a09dc0e502bd017e1cd82810622089431d85c30ef61de43b987490dae1b8c6c08d5f054a44bc1538335066e0e242168263034a057402f412d830a0e2204ec0130c4a1c046f8406f8046009c0cc406b81ee3c72032c5cf051602a4162403b811e066201cc19f21163fe200bc01300922962009c013002d00de0328d21066630c201ac63d1ae9004e01d8175027620a4125803b04860274096813b1052225c31f822b107e1f040358037006a00e403783cf11022ebc1df87d904f2004c28b8523183e2ec40d88c96848700ec09d882902ea090c125c2251121090e01d809d025a04ec41488970c7e08ac41f806b007201bc4408cd3077e1f6413c80130a2e148c66b412d807605d41cc812d0076090a096c12d1051090e19387aa84570c447824175807605d401a80390ea21fd20bac03b0fea225c01d8035007205d43a2883e82eb18fc1cc809d00763c1418883b5105102760ba803b10210196196806480d30eec1a5403b807605d4121822b007609c409d833b007617140348823075201b431f888e80db175c7b6406980d601a4036806f059609fc2eb803b0cbe01ac034806d00de392c3a9877b0e92092c04e845b1abe1e6a125ce4b0ef61b5c01d827f0bae197c3a9844b0b8a0a9c112881c845704ec01a803904560e643a8422b8676092c2eb822b007617146e38666849700ec0ba82438a761e62115c03b02ea08ac1dd87990a622012115c175006a00e411587450ff508ae12585cd0cbe00d401c85d704ee0c2c3f182c504fa1d4c2258832807705d401a8039007604ec11587fd10321fa418383bb04850c1e42485c102ea1ff401a80391f2e090e3a2882e84570d8c1218307077609dc115430782ea0d1a13bc03500721d12125c175006a00e440683bb0495090e121858f0b82208c01a81750072203433787810de20c1c125c7451075090e13b8035007218e412183230f0219dc333839904963b9a121c63f04850d8e3f6852b0fdd0d2e141877c807704ec01d43478f3214e4404422b845620da01dc3470752171c0ba803b10a644ec3fe403b9ad61dcc6ac803500763b1412191ad0752171c0ba913b0ffd0d1e2e3817500d601a4036806f0ff2209c2eb82cb20d90cee31b863910450c8e0ba803500763b646e887fd0baa) (ReplayFast.packedGroup 6 0x26a47a689669137454c4e34899938e18dc4e14897888e110c2ff4893850219ea320c6411db612962ee84a4912303ac0728bb884cb09941318d2c911f09141ad47899c1e1e22181c24d00550bfe17f830300f91826304835e911b197c3228e7b1c15222e2ef80c31d6d221e2e5911c8e0317448cd46ad9cc20b6216ec2dd1b09178620a85e0845308a43568700910340cc83881f884c30984133825b069a331a43bc87715e521ee08c8ede89f713ec1af486f9916072c6a0446d88da32c23fac6170fe908a60be82288c6f170431b40a784ae029a42bc1e71afd1dee04888568da71b4c43746c984c61dea325c16f16b519062ee86c8854b19f41524005806200121e0c64107811466325851890ef2d640e58ad4904340ec410487383de13dc0fa486f8b6616ac250486d973206fc5ff486b970206fc5e64865829a07da42ec61b0c3220864108d82909f113c83547a7909e1e9c8ca47f58c4a18a43fa485b943614cc5024859809a00ac22d83df09c107060e08c1490af0b7c6cc48538572361c0398232909f1e9c16285b1093520ee7c981f288c320fc0d1883b1e9111762308bc308ba2f1a230c46108c6351a076c84f01da03ac689484f994e03bc65e484b8a7214b44c341a39096068c0dc8ba2909731bc0d68bac909303b406f8bfa9047208c0d781bb18dd208e65881a318fd20264248823101206bc6014849904620246084845908a31bc0d48c14908b068c0da8c08907f3f74578483b95e6068c56a44ed81be03945c244578c8e19a422b84ec906f06ec0d18ac69067044c7c08317033120be84987e29053231429588cc903320644148b9d037e300a414c1ad03522e2a413c647045520966d2835e902f06a440b47b1822606623a8c9c7073a26a237dc6fb0ea11c3e38787b09047070440481a918d120862e782af0b79207649c892d074624da40dc44f21411c3e3878c23065a305a40cc1b5034606e45c446fb81d61bea40bc1bf03822e82100c61b040120462e782c6901f019c0318522901b11c43d44809836a06ec0d18c068f5314ec3d447ed8fda22723d5c3c90f551e568608817032611543ca405f918e2464458805f11a511c626984708ff306ec3fc4805835e070c5ce447195ce11c23e0c7c1037206d45c6462d8c5a45123ffc3cf1d811ff62d185b308dd181622986050be11c4e7c283250e251ea64ef87a9120d08767c5821d06b90c6618c8d9c8e1f1ec4199832f198d1bbe7c2802a83131bbc0c4870f2222300a03dc07b1e511fee0b083628ff306e40d18ba08feb026419c87e08a770ff429d47f3918e24641cf88d28fe3249446c839f11951b4e3ce86d28fdf227444f87ed8a56229a3e0c7c118191fae1a082c4856f0aa415b85bc8fd341ac05747e58b4244f23f1c7e50fc607040e18b8a8fcb06ec0da81b917211f8e5d481bf18210aee21c841c85570aac15d47e182e6045a3ecc949113e1f4629989428403119c100465b811240fa32cc5cf08e9180632c86010cb50c1e18a83068f8306fc5d246f585021bd23dec21b046d0a3617182e9009616ec14682910be108161af84fb07e608123dcc455093d1ec66648d03066230923d5c20506bd0af615e90648f4f169c87e47a5925e0e7c49945f18be200aa106c20d1816303c1968c108f371e943cd8c35066233523d2c79b065e0cb460e479f82c237da3cdccd1185a0ccc68d4209804208223ccc15506c51e5604784a08f2710e47024791889e127a102c61704091e3e2d491908f1b071c0e78c828f17055489f82028efb421c015477b84be099c66646ff8062157c21686fe8edf012c135807c841b083419783311925139e2738a288edb154468a4765851a0a1411947518ea22f6c06e8ba48ec7011c078807c8ea71534688475181ca037c5c14747888e148a266c4cd07cd1d162d285b708e918de72586370e8d1d0e2f190fe85cf0a4473882e6886b013421a807c82b7056c10147418a9e15346a846fb81c2039c5c040bd817a38b471e46eb84660c1a1b7c03306de1b9c37586fb212a37e22ecc10d0bb11cce0ae8f3b02551cc6295853912211c8e2e5918282d305a43918af28e5f0f241af47238a9e2dc2390c43909f205b4291416982d22dc42a58b7682d305a479085ad0b4a111c839471f8c4a18641af416982d20f3c5a641698e3e05a40ed843082d31894391861902d20f5c39083d50b5a16942ff872f01f20a8c1ae472f949a2cb459e8ad5152a2d6414f832f02ba0eba391c71f07ae0e640b4872316b60f541cc86250c320d742dc85a5058e18947c98d9f06891c8e39081690c4618648d483d50c4a16b42d282111f2601f41a282750bfd1c862d685a50bfe188c30c84470876141a38fc6190c4a3aca0b4c6230c3205a40bb850a8e370f546e44719975a31bc0d58cb084b71c6412d826504ae33c212dc71919d2096c683471984b2099c1318cec8e2b0cbc1998cce8df311ac05846a582da15d21d7c1a721ea0dfc35286f9075d054e0a990211c8d1c4e755802a8ddf06240db86ee8e232f7463481d3189d1c3e0d381ab1715062664a818884531c0411481c717a91c06637822917c518161f9802a87070e8c14085c70c0a0e0a37ec63d0ab2193478c409d8c52027202fcd6b0ef61d3c3a486391c9a15f402f88890fca414c40586cd10f9017e3bd874900be3932376c5c72341))))) (q (q (q (ReplayFast.packedGroup 6 0x227c0c78988865315543c287830e921d841948564849700ec7c287a90112092c0898d8f0f1e114c302802b00e20f7c835424b811200ec7c287a908fa02f433281f109b6092c1f9802b023206347a48e992126081c0768cb11872316c236900e84171f444a4420789160eb4249417f8c7201b20b1cbf518be073465b412b87c2129201dc03b03e202f44118919025631fc69b8cb102c6241c357817f0a5e081c7ea86bd177e1a7c84f8c3904161bcc875420b98fe20ec357412b817a028637086f30a9900ee0ca81c503e202f410583270fda153469b8cb10f621ea40b1820708b21af4713869f025630e40898199007601fc04484ed01422efa3f6c20b0de70dc489a420b9cb205f40f880bd0dc22d243bd820b0f62246447e88d31162241c46384bf0c8e0a0418886390de51ec665881b50ea230e438ec0890f61082e3708d37032a1ea422c8cb102c607141858d0907b203ac1ba83770416239c3608d350e3a20aa3a8ccb103722efa1d6c48b07560eb44a9454d8a9a1c4e38983ad074a2562389c9670742271a370c7f30ea20a5e3f983a50756265a0f8c0bd052e1b843d485410a8a172c391839707e6123c38987a90ef61c8c1fa83e921de40cc33781ef140e051c0a08483110e0f642be83711ce60adc0f8880911320eec45f46e18dc215023bdc8a514411b863d4830b21de1c8c05583f50d9724bc1ec46c3975206b463446918afa23fa32dc371045a19ca32cc371229219ca02fc05f1225153648c907b116112ee2f983d8852f0a5c2a08499a1de1ea217bc64313f90a5e04485450a82196c25d87a909b63c8c14b80ab07ea0bda249c8c7075222c2245c96712320e9c4d442f7925e081215bc2f7056e0ea472042f79352265c1d18952856f259c1cd89c6853f0acc1ec41f18c7e226a06fcd491aa6157c67240dd81fa122c85940bd817a0cd42fe80dd017a07c406f833503ea0f6407b91c509b610f449740df83e202f419a80df02d60dd447387a881bf037405e882303e2432419a88d50f52260422c877b09b625ec23480e112a20a7c83386910dc20bda05ec1f101ba0adc06f83d30a8211ec2a281ed0f5202f40b3830f12c102f649b88d9038a202426d80bd07e61c4c03c837f18d6152c63640df8bfa0ada05ec54f0a9a2fe46448d2701be02140b080bc856f03740f8854507b24714404816b0a821ea425984db11b20fcc38987a921de0b240558371105107c615b81f10bfa0cd2245ce8f08d50ade2a0854503e203743d4844f0d8607bc24580f50196126446c89370d96213c1f98713056e14b429c884b142a0eec4e042b7889e01e446082b70776196448b41f181ba124c0f987a903e21dee19a80f711aa3994411898112d63d244a8829f0ea6173c3f28eb50efd1d4e45b852b115d07c60f8822910461fb2249c0dd0a8a15041ec81ef0916031406584930d971ea483583f5125d1a2663781d518a10ade0658d5d06b61c7c15b90e90ef64212164c7230592221a25ac7530d96153c2a58be105a2327206ec4b50cb60cd449d88f3129a07140f387a908b203748e28f7681bb1f8c19a895112f6037404090670d1238b405d82d30bfa26024a6c119129924ee08c808921c23d9c0cc465b83d2151225ac65b066a12d43d4893b1eed25360ca8f111ad124ee49d8d8a8f1f044c04490e1129a066434bc47d1d7912ee0898089033212ec08990d11e263a4c8bf465b896a044c2a087a90976022487744bb8a8a06647c2898908fa18141f9838f0d2e1e3a25ac4b5066a17f419a87a909b60fd41ec84bb125d0bde2fb826505ed12d62a085450f5212d4877829789b60fcc044909320e201cc4c4918b0cb6066426e811d0c22421444382971d9a135a414c07910520e7c46649899f0a0c9401544b58f52136c1fa8541089e26244c684b50cb126363d483f5015624ba4c4c3d902f612a24c0cd150a9a329a4bdcbe30a9a2ff24b5cb770a9a2bca4b2c23b0add258622785dd0e460c3421a849e92a32eb42a68bc891b70eec6d944a5818e1292466c8db119a0e6c45b44b5896a24ba4a7c60f20e91d4e3a9894f194522e6494834b11711b2e36587530a9a33ec1688bf8929f152c652494d81fa3c4a4a5c24f06b524de49b854b0a9a32ca4a2c63d1e311d063a08cbf0a96330a4a1d17d1f1125061b883d8927b0efc7ae493b86f60de44734939887a10dc1f349379a7e153c65a492f86ee0dd403e491f875a254210fc21f06b5230e1d183a9118523fe31f8dcb0ca923de7ad8fb90bfd23d625980d48483198c12048f3996e15346a148ed91fa23c448986470baa17047b648e98de219dc1c148e7897612e403e48d991b215342a78d3291cb0a1c015433591ca0cd466048e58a9a153c6a74739889a1ce489948df889a1ce42bb48d9995e152c65648d59962153469b48a5941614cc48d48a3a2be1dca450c8a1114a15fc45148cf987a348c1988cdc91972f8c0ec8c508dff002c37f8363160523262da86290af6378a462c73b20e22112082c4bb020922f62db90130f5122ee0548604916b22d460a8bad034a31ba45ac8b51812067c5ca48b5836206745d148b39c9602e223bc5cb0b760a543c784770976360a453c4750bd616f244ec3bd1e9a359476846f981fa1be23bec20921da04643be48938b8e224a44dc66d0f021bc433b889b113a0d241c18952913b) (q (ReplayFast.packedGroup 6 0x17bc4f5911f04762774898425b8c9a093c8a2412d817227ec1008a21140e096c50d89a906222a2c2e886470259096e4d48635144227ec323888500f619bc6ab89eb21863a0c8d683e51dde0bda100ca210c8e22144c583bb1db21e143a7820107321c4c3708ec10cb60dc418583c7026204bc50386f3045e285c108807d046a286c12891970afe0d6c4f581e10bba115425b8670846b176c3268589213210dc83440b98ef6096c1c080b9074a281c11a8315064618c433387731ab2382c42d43238c62093c86591610ed219dc191438181720e0220bc3ff0add0e061d28a07046a10fc31886670ee6105c18883811342457c4d1441784b60e945038235082e18c433387731ab2119c1d28a070c62199c3b98d591cea382c1808a070c620e944f480cf1c2a09f433d81851409119e70589f8887f281c31883a51d0e0c4430444178c6201ec32686cd1aae093c3a1858922c219bc741841707ca0c8c3bc870b05ed0c8e72586670b8e1a7217bc6cd0afa3b8c32a84df06ce3e4c4a5425b874a096c03480b98b8202e212dc533130504b633487810de21e143a785ef0ada27ac11d90bb141209f409642019316191c2ce8a0883bb40cc0d140a1816a360c06e84670b960234237407b80f6080450389190c62246c0ee80a10f52096c87788ec84b7281c03d891b123208040ee80a10f5218c4175880f0646096c17b830b07b205e416488ec864735ec17b425b940e01ec48d8919040207740508631046a234c17b83b5118e08ac4768607117d02861cc86b10141080603d8a0702fa080447e891b046a241c25f87a921de1ce4478420182fa281c03d89190c6223f448d823505d6203c0ee85131e2641c42e5890722be1d9c3b986531226392c2bf8399122a176c18586c080f70c8c10081dd00f606242c784d31d8a14ea03dc07b0402077418582f680f7077410082f703ba0c8c10082eb00f617344048ae702e6096c3a385752096124c0fa4323864608040ee82f70932163a17bc2eb016a40cc6c1808d101e01ec0f781f502da1c842a088e722dd08d631f82f6840308d4175843f20e2203c0ee8201031a063c7c2802b08b61f8c7c081731d12148c2dd8e54846b08041d88f81071a203c2bd866505d610fc0ee8235210a1ea221fcf6704010c8e1d983b50616173410081dd064610fc12d820103ba173418583b5064610fc15c8065055e0bac07d85970bba4564227908510ba1d1c312849c8b2f1504422432390323eb457384d302e63e4c3a381ef03e60ca445e83230a8110fe82581f503de15040b685dd087d163e2a081a284030bac100907103ba163c40687e28b1f0bac100907103ba0f343d485cb04b643bc11ac5411189080618581dd040208d42c7425b95ce134c0b9825b08dd08d60ee86f305d63c4c185880f00f607747c0918b046a42248b686ca8b1f17343f187e502e610fe44b85228403281c0ee83b51f021ea421f820113fa28844e489ab1432190c31885550b82197425f8a0a887f43bc2a0873a84030e641da87a91f020f240be880f140e02241578199023217c46bc843f1316081438f85df040110fe31f8631087e22cc33487730b32163c2cb87370cf6182c188852713451b0644b86ca8d6335ec7c88206887f1e042998677087d182629989a28be326ec29989c68bb31c1c360443f9c96280a1c9c9f10a6627ea1bdd12d1aca236a178ce011fcd0b5e1788d1e836706cc35841bd8ba224520d9c1bd175a06cc5ca4261a1b218220eec3d503b9096e3a384ec83bb42f40ee41f985a60b5c67541dd8bb207742ee817707ae1d1c27691ab1e4107760ee81f9031a063c0bb83d7079e1d1c2768f851e42203c21c843f0be107e60bb83d7079e1d1c1c941dd83f2366c0ee81770e8e01ec1eb83291c2a462c3d8835b0bb609420fcc1770e8e3c845a58439101e01ec10885d907ae0f3c3d885df0bb607e40a385ad03c2096c1ab83590132367437082610fa1096e3d885a104b61f44370854d1d1a0dec45d87a88fa331fc6848d2f010a2fca0fcc1f920120d6a3d8c5ff0b961ea201bc0371a611e962d685b70941176685e85d88f1f31f461981a5177917660f2817707ae1d1c3c984938a8213b48b7439386520e4a01bcc811a42342c62e8cdb006e1762125c493049632da3c6c67d09f5184e139835a8657184c314862706551d4610685510f3505660ac81d303aa2f52344c2851f5516be13186da8acb33040e58d4282b3075c0e94085810a075c580410b82160562130c26504c2345a276c5a70b5e17fa01dc03b103912a60438ffd049200aa252c045007e2fda249c24b0d11074e5fa8c8303a6317a21ec4db087a3a92245c441054511f6011905c82b30cbc0ac43ad875a072c85b43ad990607445ec424b84960eb223bc30121210eb63c68c4c86f71f9484c43298b5216c42ff424b8396071c62f40bd8392071c5e9403b8f4a0e6c1d4893e806b042401d8d5d00761ea405e863d1f0a00d408981f1031e468a0e1c1c303762eb20f8c45b1d3e00aa01ac63d09b60f4401a84dd07ea0de41bd84af08b608cc2548089102102f63d4803b03e202f472c8f850ef6092c19481131f260eb40c7898908fa0fcc1c78e9908ed0eb60c98f11011e3c04103846d0ea2227a194c4db1bd61f8c1f483f31cce246447e89071eba231c4898647097e18e42e083291d86) (ReplayFast.packedGroup 6 0x1b2401b815301de027409e8a070b02216a044c5cd0036026c32780f907aa372430b814d0e3e18a408b835b0cfa0d34844903b040a439a00dc09b09a2193c0a68531003602241e483b706b610042e68095069a0b12044c2250fc5006e29881eb01361344327814d21e6022408e840100363b347ca8e17035a438403a90431b85006e04d84d10c9e14c4044840106ea0d9c0a690f3023a1cbc037801b0596132c8c5853f04a210342ed86cb01fa154c86885cb0bfe15f485281750a262d5c04e8a070ef6180477791ac8aa7026c26885312316193c044840106ea01bc879801b059609440a6811d0e5e1034365854d815614ea298c09b0a7e1344327814d03de1ca42988819052e0f241db872f06b61c7c41285cd0c2e18ac18f83210fea01c40ba853b03e203240a84531813605340f7864f209640cc7f185cb0bbe12d41248285218e0f24397871f1f6a185c15244e189861382262c4f50fc1122e1e483d50fc50fd60dc81b516fd0e962f580dc810b098c0428817180d06b670b8e8f1c2902160d68085170902761d285390a5a0fd431f809c88e7172c25984730916221a25ac2e322c240ca253c64f02bd03be07080ef17e105760ae84a6827b19d433f86a70d4204f45e982d31c9d12b61eb83cd03e63e4c0c444a782ae30020a9cc570e1e30940a98d0289330abc15f85bc8927142402684ac837f183c30a850a835306fc0d681a9171d06fe5cf81bf18090a5e3fc88050d8508966c583d8829301bc0a6864f04c100c686c814d0c9e46640a4402f805e00c460c4201844a0a5c1004149a31612b40a48198891f010401f8bd288af05347788dc8887f0f54439441b829a07ba208c71518360cb461542f385e634721ffcf9310110e9e7c2918a85e730dc1988cd684ff31e40d48c2883f731fc61c81a5177d045e0b7811682ff30945db81a518e9037e2ef90da8137026c13f83a700bd026e02f809b04fe106a04dc09b00be1044323827f01be0bcc73a87850f061e1c3a7870b0cf214b41ff8a130c6a145c6dc86570afa0d9c2e5843f0602370c253855303f60f640bf83b6887f191c21f805e87ff39d43c1870b0f0a1d3c2ea8647091e18d428b8db90a6e195c2be89b706ce1a8c4bc86cd13c20ffc6e0919f08ad123e29b89e285e7279c02f40df8136017c208864704fe0bcc73a87850f061d24385852d142618d428b8db90cae15f41b385411ece283c4b1857f1abe28441f4864d1f0e2a7c1a690690e42037a20dc52d13e90d2e1dd878922e90bce515805e84ff14e402f413f8cbe175c13f87548137017c09f805f0836104402f864701360ff429c852d09660d2c0678301103606f488f83f912ca284204dc09b00be19941fe85390a5a21c446485dd05e60e5c72990ef0966172c842884b092a123c747903b20ae3e248bc857105d612d21d2c5390a5a284a100c3a5123d026e20885dd00be0c2c30387a91c02221c2be84990136124c29682008137106c323809b0c6a36e43b38d590cd2175c425409b8c8e026c29589bf0d46261224cc8c91b29124e296899e840326e44bf820113e5026e04d89cc88cf34146658331184d10fe296834a883714e41d3c52d13490d2e4c386a31381089614b822513310a5e1d3839d0756256a04ec09d138101de14b834b0756255a032c0770cfa0d6c412826900ca0812208c3f500bd1006037867d0332051c27d43f58a7214b450a439387ca107a1b4c0b3230202d2195cf2306bd0c8e5d381b503722e3a181c02908350bde32691050af2104418142a78ba60ffc38b874f0902451c6e04297936a0e9c4b6427783ee07d40a390f2844b0e741d08954844318c432941bd8c9a06f2100c63f0d4506f63a1866e82ff0a1417d91611e8a08ec6e08a10824318fc76c40b99b2e107204ec9a50d46261a04dc9b10d46264203dc3a5132901b6097812080bf026c483805f00da01ec3d989df0c7a0ec47c88f85064a063c0f8406d813601b42a688b100be246448d88fd0c8e171c469891b0dda22fc18a8a07064606f4836406d8136017c48385cd0f660ed41858e8d13be0f1c76086f3045e04bc098821111ce01f422983f508dd017e04d8919123623f432387b3118e18e404e805f0d6235ec45885c7120e14bc471853100da22fa02fc09b00be026c48d88fd1232231c4698311052e18e43238907045612fc45f860711e21754503906d224e16444468914813b026c48c88c7123623f40be8907013a22c44518d6a813b026c05c818f013a01ec3d98696817305f404d8919118e18e44698297062202e444988b08173026c48d88fd1232231c4698311052e05f431c8647017222fc30388f1120e12fc22682010a4d02e648d882711f9027613b809b8ef61ea404d80b90c7a01ec1d88f851f220c940c7809d110a07c209cc4c51d3d0276299886903e1026e1c980b905ee1ea42e5809b051e04e42ef91bf0602100472f8dcf013a0b94064802b04763e2c1108b57082e216a04dc64705ee0cac3d4820702fe26a44c58a090bae09fc6e987850e921b5c50b8555044a170c6af8369054e0fa44f5809b1d8905fe2e38533134605fc4c1432b8656259a1c0d0e306c90cae299895e85ef3d9c05c42018cc6166a096c61b065502e62f880b913f608040968713224e0bdc503412d817227ec100812d140e096c17bca1b144227ec50b83010afe))) (q (q (ReplayFast.packedGroup 6 0x46c1e840ef812e0204077812d020a020404b808b0c7a160c08d8ebe825b04640c8412981022024094803509a60bac2a085dd0e46469a094c2f10a81041641b8abb035e2b8a06ecda70ce60d6c326911a816b06547888da8812f0204045809706161962059c1eb08ed001614e800481370dc43394097810225040454095940e21e42bf887e80cf019c533408d811a2b7c0ab8a9c811b05540b08aa6810302340408621012a13dc096408d8a8202042d585b30c42025c04a81ed011a04b204bc0810792022c04a90c9076a186c314862c812b020430d809a81030f3c040408d82da1c84824849e8103057c040808d0a76025c04a409ba0ee022a04bc6230c3216b42d2808b067218f41e680970e5e07b404d80b30bfe26f40458541072e1d5c8a240b388d212cc26c88730a81026e30c808b020a052204bc08b0c320ce42a28547072e140439740958a76026c842808b04e21502046c15303d2020404583b1067a026c29d871f0b96044c38e8199012e229a040c15f013602040468095016640cc0f7808b0c7a26f40a08597072e44343c984dc8167026c0af80810792023404a808b03d204a204ac0b501660084039808b07920c54375408d81160dc40af80812066026c04680dd0a8e42141cb85450ee2025206ec08b01020ec40c8811901b902360af80812066022c31e80b3216602342a2854722de13cc7504149937a12748a284730a8104a64de871f210a1502040c129103207ac0f483c9038a0c8c1e6808081bb03746d3412981160ec40ca881881bb193c2a2409b8116052419c833d02be026c2d885b90b52441c06e9033025216ec23784cf02fe07bc28185410d2a127a0bfc5a90b6216e406e85bb220e11bc2698e8f00c240ec045863d03d2044c10f81f0829316a42d885b9013640ec1e481490436214a0a4c3070115026e04585b904e2026c2a0408182922e4c3e082d30102098c0048b0082a7464c04541298b72022c138854481031f041318b930df6054c0a482f516021b7404086ab084e04a45cc415f876a022a08ec45b09b90286312811d22a1022e045815f0c5216d41c7815f02fe02842da86290116378c819861b0b5618a42ac855d13ae461c6e6817882ff0ecc045415f82fe057c6ae808a82ff022c1d9815f0142199400d8f49074a05fc2e585471bfe17748ac844f1042110403985450bc216320bfd1210165057e050808b1ece438483890d10cca006c7a4817f00e6151c2a285e102bd05fe1c690850a8d05ee18e864f0e5d05e61c0835e82bf35846b4864f0eee3c420aec35b1f0e09420a9c149172607440ec886c82930fd4435413d86c62d0a099cc4b039a2f5a095c331000904a60da8b86822f14840bd40f982260642063c4c320f902766cb84188117006c2a2808b0036031c5b080f90139041e3448f8a818f006c2a3808b07aa37a475380c70846140426480f322de113c29d40c7818e37ac19540c7803605bc109813300c2031a077c195052d031e013801f00c5022e04580a1803602762a3809ba1de14ea045c01b032a022c1e480a101160f241e984c3003606542a383ff05e220247398171004a007c08a809d015e02cc07e80df0c9e0d9404d911521c502762278887059212cc391827b01e2135c20a916e812b082c2968539128d022e04e83b7079a006c2a3808b09ea13cc27b854d0a3e14842ee83cd012a17dc15184b51ffa1b4c8b786d5089e469a04ac5dd057e0f3444380af0046007c47b81330f55022e00d8547076e0afc15784c3011601d403980f101fa02ac70b80951f26140426d83e122dd025600d854720fa13fc20a815e8117006c2a385dd011617dc04a8f9316623a843089085234d025600d8547012a0bc4261850d092a103c70b80c7015e0084017835a811717742618887011617fc0578f93004610f2063c0a900c5028629084f30036151c05080f101fa1b4c36a880909aa1312050c80909a604cc3918fca813b006c0ca854707fe0f642fc830d06023b1c253409b8bba221c84c8369101102562ee86190c3613fc7a48791234d022e17885dd110e02d405785cd2132008400f808b020e121c28d86190a19022626190310aea142a042c63f1ebe195a032c14d0c9e13448c5849280c7193c27d403783622f2200dc0370036026c1eb83d300ca018a037c6ef03310196268814880c7006c18583d7006e07d481984ac806f00dc00d85f30bfa17b41eb83cd052e1f8c6c7811300c614ec094874508ea3cc48a884a3071d00de00d83d7013614fc00d83cd06020c2c7f1909307fe07ba018c031036e06845cb4031973206ac624401b8136006c01880370c9e053410783d51b92209433e835b0c2e18ac18f83210d3640c427088590bea0f7c123841921de032c0954037829a03e4440864f041e0f546e4882508ae19f430b862b0d3640c4270905900ca031a018c01b01361344327814d006e43640f981f7233201bc8c580311b160b2c255817904da144421c8763091500de00d809b09a2193c0a681f300de0982017c57106c1006e00d83cf003607940ef802f07aa026c3278dc90c2e053438f8629022e02141ad84d1006e0802042c1a90f1e02140bf4037869a0b02017c01b0136193c07c83d51b92185c0a6871f0c52045c1ad81e5035a077c26884e5038a02241008f8b074a3a3c050848f04fe00bc2ed85e702ba) (ReplayFast.packedGroup 6 0x36e47778e0a81cf224465380e717590f0e2d885a901ee055a1cdc39b045507660ec841284ff076413f427183b209c2037c1d900dd0eb60ec87b8823b076408e43a583b217d21c7c1d9117500d60ec803487130764473438183b224ba105c1d904150bfe0ec82fe8633076418c437983b218121b6c1d90d3103fe0ec80fe86d3076428e41e983b207a21b2c1d908490d8e0ec84b086970764257434783b212aa19fc1d909050cf60ec845486730764229432b83b2116a015c1d9005501f60ec807c86471db4689423d847a34a2184cd430aa2350217ac66503dd076617a81d9110a14b443841d985ea14e4299886883a731345ec81d903a50c1604c8d9c806f330401b8c448607174489b42fb80be1f6217bc63f1d0d0956787825485eb1f143d9852b0f5d0bc62ed8efa816303f405841bf8a1206fc261915d1d0108a607989d8821f043c26888d2839308a40fa81c885cf017c44f42d98d3e1af40ad42cb82aa3bf2164c43b005e15c418142bf821a109a15ec1191db90586825816120650ade0a2864f0a42142a11ec5511a5502ee7168687047a02ea100c5e50bc636d2094c2010251043e29f89bd003623c44de82bf0c7e0df400d82bd056e46b43c086770de21e0c27282c90596385c05b82d90dc2043c46342d980362462087c311235a1e0433b86f10f0a1c5c3c185d50c7e198c7a78d5b0b2a16442c983890ec2120408783dd0a4a130439f853c8597198c4c5896f13063d3c188839f0b2a16448b4838885930df437091ad0f0219dc31f822b1352392c4d342b78baa006c1be82b70c7e24647b788b0857f26f415f42c58ba6155c22686630b8e0a0437a85250c190afe00d891a857b18c431a89bd13510136882804d05ed0abe1dc83bf11b90aae1b880dc854b3bec2c640fb81f62414321892684ff0a2c4724129825223320e4cc1517a207246044275977e31fc62d868d196109c622a8e8b005509868a7834484bf1b34485425384c636bc1b6423981ee3892005c00b0bd1028600580a0846f002c88740978016025a112c00b0931087e00589428437002c4a2421380164532105c00b0ef9081600586f883ff002c15e41fd80160aaa0fbc00b05cd07d6005858283e3002c8a841ef801609c20f6c00b054907ae0058dec8133002c04c41e98016146a0e8c00b2215073600590868377002c84141b980163d1a0dac00b0ded06be00590a68357002c26741a9801642120ccc00b0795065e005902c8323002c16c418f801614120bfc00b1ad905de0058f4882db002c79c416180163ad20afc00b1ae10566005846a82af002c3bf4153801636da0a4c00b0b7904f60e291a2825b171c2e288ac8253230c455839f115104961de83bf12ed046e2e6828505f61fac75c406f9f220ec40c7806e8213361400580f50d59040e4c983b9139d03ee31f8900817302e41d68c6f03ae2f8a05cc3ad196d018e33e8062813b175c1a540959aaa02e2023c047095102360be815880cf0bec445404b8096150a030c2630e6501263de8238803b19242774019905e2022006c25f0d05002e084800d001605dc70886290e3642f2006c17f1696002e2ac801d00960134033800b12e221fc1a38894801700742ac808d00161edc3df857f0f75002e00e804b00ce002c1f4808d0ab2025400c8125060a1164024800d029201340dd81ff010204f200cc061009a012c00c800b0ab2055c057853708c628e452285690f75023600e8049001a019c026804b00160fa455b8b6b02aa023422c8125060a0d8a046c01d00ce018400c800b015e293c0b684630f45007600583e90f521ff409280fd0212110c22c85b30b4615642ad801d02fe2bd421680fb02e62b9c03e84e5011a1c8c04e8ae907b60fac381870d080a25c4134876f02350236084800b07d21ea43fe8443024a03f407d817300fa094c00e8ae702fe2bd42168459006616cc2d185590ab604a47e383ef0e121c142c381030f6a1c8c04e8af115d225c427b83db08a200340468e7e8207002c1f480fb0f5204947ce8081107d007600583e90f521ff409280fd0212110c22c85b30b4615642ad80fb02e62b9c03e82530e46027400e84f71f260de40a9401d825a15643d485a30b66156c00583e90322049407d8f9d02121ff4573844302e603f403e8253032e057c391809d085a007422c8033020602341b18aad0ebe2b32081cfc10b6a3e7422180fd02e601f4129801d0ab20cfc08186ff0ed607f4043843f114104b62ac87a90b4616cc2ad800b07d2064409280fb1f3a04243fe8ae7088605cc07e807d04a6057c391809d0afa007422c8129025a1bfc0b0819909ee04448208b3a83330f2404641979fd2057e0af8fdc8323007400583e90f521ff409280fd0212110c22c80fb02e62b9c03e825302fe2dec3ce84f716d61e6455b417f80160fa43d485f70ff905b60dd81b9147e0204525415f81020c220abc55910aa21442bf884c82a700740058b670ff62cea0a4c067009a012430d86270ab246a44078fa310c6217c430857f16f5040e0818443032d046e2da85a30586002c1f4811a8253157415c8128825b002c1f480451f361ed2094c341046d046e56c896907861a72077c2750689025e04b80ef03d20204082811b012e03bc0a6809701de07a4094411b812e03bc0f48081052d03be04b8081011618f407786650b06)) (q (ReplayFast.packedGroup 6 0xbbc073808701da02ec82d8cb88177327c0708be305de039c05d80e3053240ca071ccc504aa42a205dcc9f059e32da055c849197a038c5f140a787a603b2044c4f107b501e60e88cbd1a82322c5b8807901121fbc0cf81f5178e31940bb8bfb079a0f246898d29081635cc15f408983a232f464581391a6901e60e88cbd1916310c0ce87ee80c70c8c653403f8f5200fc0f289bd00360f5401983d70422172c38f807901123d7444785df035a0e940d783f100c5022601983d5041e065c01f81e503be26f40fb801b079e0f5c1668089024a1c3c1698bed17ca2f5c0068bce81130f541588033011101e601983d5041e065c15884d1007e07944de801b00ce07dc1e789d10252385c7ae807907760494044c3dd0c7610341d2403f937a006c0fb83d5079e00cc1eb820f04221ea415881cd032e02ac38f803f040e15d47ae83dd024a172c4438151014d00fe0e680ab111e15d2019c1e107ae00fc17181e3006607e47ae801b01120f3c04d408983c20f5c01f82e30066076c0f181c503f23d7400d8f9106c602ec1a0808917e60dfc5ec40898112060c085408998e631dc63f82570111042e1bf8cf31a12095c7eb40bb807e07841eb82e303c600cc0fc8f5d0ffe006a053c0a705a6119a053cbef17a20cc45f3403f879e00cc0f081db03c60f5c0a3835906ae35741a9803f048a0e9405380bb1b3a042c0d585df0519042e2d6915681773e540fb8f93069a25f409482d6814f093c0a6805f06a60d6421b914b02d2107c1f2821b003607dc7c98015069a0b5c1bf86c4807f0f5c0f181db06a600cc0f0803f048e09341d280a70ce608d411940a7803607dc7c98f5d069a1c3c16b82d317de0cb45f3403f86a618ec339801b03ee3e4c7ae870f05a60b5c3628bef02162f42019c03f00360dc40ed803f00363e441e781e103c60f5c0e2803305a20b8c1b18bf51a1a348c6978cf50386022607080bb07421b640534033807e006c19383cf03c2078c1eb831504c236741d2842106b200ca01fc14d069609fc1ea83cf03c6348c697808906b200fa044c327065e3e4c61e403f83c62d6413f83d500ce0f3c0f083d703ee0c541828d9d1a861454019cb5917ea34346918089035600fc07082631a8634ec019816484ff07840f183d705c60b447ae41d190de32f20abc6651cca03dc0e88156820309fc0808e931d5a1cf432c427f86e23dda0fcc1f917d20b3c5f541e98cca07a4136c295005503be13d80ee84c309b4134834484b314b43ec422f8a721fba0fbc01b017d06be14881f7035e0ba2104c31f227107363278ef106bd070e131825919d505ce0e1846c822b362c7398115072102d67c2820880330c2c1eb83cd0bda17f400c8097039a02d401a817300363e4c3ec824b037e044c3ca417387ae0c3c18583cd012e02d401a84c300320f4c186863d02620da47408bab086a0a5c28383a7229e3d5205ac1cd07ae025c18583cd003205cc0c6805f05f643241258113016a363a0e6c3d7012e0c2c1e680190bfa17cc2f683d302d20cd410f8297039a05cc6c783a7106609820c6c5210a3e0cfa0bfc309196d04e60d087ee823b05347b1801a8157193c6e240958a5601be488890d012a24241cb83f900de10544858e0b0e9a15aa037c0950e460fcc72988af0a8a02ac1cc890f07460ea446880bf064a01ba055c0950966242445785c30e460fa42e5890f0c6e41b42be85d71b863d7204ac90f115e171c47789110baa025405f83a920da243204ac90d11de24442ea88af0b8e172c055906d07320e8c4688f850cca18f46ae91a302fe36fc0c681cd012a0de2055c5c712220bd41f788d0815318f409c85cf0c7a3a34054828b04fe04bc08e40a98b9e3a3416182c7045e02a4055832b06d10bb6295806682af035c2ee815685a333d468682d117e90a7e1da829e80ef01dc45c421f8be6087a109c43104250b9e18a83d0834f18cc6b1410b834e042a165c5b90785071e0e382ca85b3172c23742c59f0a35840ae42b7877a0efc1b1412588221a82081c1250205075662d8c7f03aa34ba154c3b500350a7e04d8371053d085e16d8d84840f111c15141979b4a3d820c8c1971fc5028e12c8217065a028c271412785b2049a09ec1cb0fdd04867e18f8a821f412c81985cf08ca0aa40cb81911fc500e614e803881ff0d5c044c3590131019e48d8067038a246404488d3140e03fc1df8f5d1ece468c17688b1040e0c0c48a40ff940e022446980ff118e3b4448c87810cee35ac83f40ff8112234c09e80668113019c1de8a071da2019c1de8919140e18c431f8089062a1e143c087490de219dc1c188b106160ed41e383731d82088c48981310ac60f042be89150bb61ea41c4909881130df448c88c70dc24312033c7d905ce019c0878a0680cf0b9c3ec84d10fb204847ae88d31236241c17389190c9e05340ec89bd01fe245446386e10c8a18e418882c51162458403384c3056e09140444121940e246c46983bb05ce1f6448c81210f020d244de88c681ff03fc47843d18dfa1b346ab83d1037a0f947c1434b869623f21f7c3a320d90d2e481852b11f505fe6b4864d069605fa1b1cf5d12e614b44ba4241897e09020e4c0a906c5048e2308845024607221f5c5510d9d0f861a3893887bb09a4309423d847a32aa1b9c373045e19ca1edc64f04350f460a68ecc8797) (ReplayFast.packedGroup 6 0xd640718145008e2f146928d3d02a2321c042856102b202641a384f1019a352c1b08d4d0ca2040c3eb4099808a00f41a98d2516d215841ac83570a0e0f6c04c8c41034a0034670863b0bca041a0b0c043008a235c2b7884282b3054470381590cca0df40a8803d008601140c1816119ea33e46398c9f02da059a0c1c0f303c2448406841718cca00f41d883b302d63e2c7c98bad193222d414e879682c305440ac81610cca05b40a88159052605841e6802f0f5a1f0c443852f0f4105b62488497034605ae112903282c305441be803d008a321c69e816b02da32ec0b3819d02c231047498f9282db03cc0f083951ba9059e02780510396059a0b5c04502a2321c1be803d009e014418e8de305120b2c0e281e1197605840b3cdab0d66080a0b0c19f20662f120accd5d02a300f40a7c1e70579052e047811903ce3e141388ecb00e23584895413990ae00f209ac87d11121c044414005809e014402a8bad194e304c0028c988267117c423410f937a028a085c37d014503ee1d982a9014503c616282ae81db045409440e98fb208bc07640e1830a1fba05ec711017a04ca054c4b72319028e007834a811b222440583bb1071021610b80f505b609ac2b0901680d3008404981fd0461003e00780e88093173c74681c90055003e323801500d23d741dd85d71ba21e0437887830092003c2e6830b010a02fc115875902961fc2042c3b51d1a0dc408582aa801f191c00a80691eba0eec2eb8dd10f0201242728085069202fc00783c6810b1fbc323801500d23d741dd85d71ba21e04378804909ca43c43f78283070e0e2c1cc80bf001e026a034c04905f201a404291271242458411d842f0eb623e42be888714d6243a042c0690092005403382f909ca043c05f83b5078e0dc41b98ec1001e0f640708e1701be083c0f283890146350a034c04905f2139404280bf076a037c0348ec101c202a2042c08500ce012400a83bd0fde181c893852b11de18e4295839f0bbe0a143238e7504ba1e142c982a7121502160249161047600541de87ef0c0e23e48938417124101a614282f9076a0a7c408404980d2243c00a806709ca03ec09a80691252249409c8517116e12fc1c280491eba0eec2eb839b1e0a03c4330808506261d9c3958e131b7213ac09b82672041012600a813500d224a41c287ef00ce249445b85df0602053c490825b049e023402483b7096a08fa0a7c92902a22472096c529121d01a6033814f026a139407d8067002a02ec28b86310a5601bc09680691eda199c7ae85d10ef21c2c110857d04bd04d60338015026a0e8c3a94135826a12fc487413582520e644ae813500290546319857f079504d603389250a2e026c27280fb02b21fbc32c8135006613ac01a87250e421d9c0a8415980ce249428b809b09ca03ec1de866d0f061c9c38584e907f2054648e8d9f034e0bc4490414f8a5624320a5c63f121e090448e41398c662472087c3490f020e7c2e48e0d1acd042e01983d881e30a0c1dd85d70cd503b63f78259128d025604a87a881d302ec033406d863601b2071c027003e052c3c640e1a17a0f5c269816f0e8e13b416c87a881771cc449440b187fa017a04ac09500cd021e0c487ee808f3ff412280f100fa092478390b1010e053c023833d07c209c2057c24b038a21dc0fa80af1d8235740948877017207140bb80b10b5216c4142828703760f647d382c0816304a443b80b9038a05dc4e240af9a5e31fc0e58cb0801f0ed4116800f06e203747608eb90c960a7a056c08f0226064a055cc8d188a06945e440a7852609b46f140a38a963502046c1bd03b2150202dc02b068e133202bc08d03a5003e8648ec08017002c055800f01da015c159903280af003c00580ab010e03b45798c99015a05dc658805719560cb433981f680af029c005c00b193e003c06d8af30bfa329c0708be3010e015c058805b11e9015e2fe8ca701c22f8c0058c9f001e2bcc8258465096605b47f1400b80162f8c07085fd194d002e007805715e6038c0058cab015e3f8c242810b194e02ec14c81ff044a32640518cb081773f8c242808700d61902057c0e3001e021c06d8af3015e038c0078af30b760582005c00f0476002c579810f194e02ec64c80e90eea04e413987648273002c05d8c988217003c579810e81d3021c6c98fe300d6064424282ad0c81038e0078af30b4216c42ef819080b310dc1aa400f81ce2eb407485fd1979002e02c800b0bf6039a005c0590bf6002c0078ca680b7021c17082df0409003e070903317c5002e02c800b17c603842fd8ca680170a6402c844500ae036c579805b01ce002c7f1848d090a07fc1128c991962042c00780e306da0702085ccb1194e09bc13d8c9f014632aa071caf300b6039c02c800b1fc612342428225196207fc64c808700d632ec7fe81c50532111406d87630216038c628800f04f20db466084e71829003e02d80e700b2002c7f1848d15e612140ff8225053211143b1847b1932021c0358cbb1962042c0078ca700ae3634655400b95e6016402d80e7050a04e4232800a8273016c07380db1f3102be0ac80ae80b717ec02cc5f901d9003e02d80590dca1b9c38686c7044e3bb410a800f193e100c2b3836082170ccc1968c1502e232aa071ccb100ae036c895816b02ce32dc637820d075e305205dc0e117c6)))) (q (q (ReplayFast.packedGroup 6 0x4c061801d05b60b3401e81e1009e01440228353028209140138cbb194e32ac352844b198200d46624027807a0074009824f029a030c064800d004e012c7418d5500b21fa2025c027007a00740098249028e03241bc904a804f00f400e801305b60d4c16681e7038a013c0288053008a009c6438bc51a4a343c0cf82030dbe1afc14c829d0dd204846704027838a00f40f38013018600741a98141048a0b6c127814d06b20b340068e830d4a112c02c8393009631ec0138bba8097071402780530096009c56a8c8f191a086c328801b0f3d012e027805117922f2c5dc80358ca238d2013c051033e36b435e8e2708ba04ea009c027001a3f8c01e81e7038a00740288045029a004c80c863b2016321c5e28ce11a1e067c6d6868b0d25004e01e814d028200741a98027001a3f8c0f381c5009e01440298045048e00d469e8c831782348c74182c9033e36b43cf8d3b1a8a1af43288e271a860d440098d40806b00f40a68027001a3f8c0f38045006a321c5e2819f009500d601e814d003a07840f382c9006a018407b803d029a0bac1948dd50205018601e81e1003a0034123814101aa1a9403e8de7086e040a01ac14d048e078407a86a5079a00d2013c00d1fc600f40f081e7003a013c0228cbb18de2eb4013826b01ea1a041a980d50d4a33146558023198205040a690af086a41743738cb9197a389c22f83cd0e3238ea013c03d03c2329c006801d008a32ec65b8fe3175a2bbc027805100aa014c1a9814d07b232ac7419019073203ec65c8573004e018440983631006200440a87df1cea191c2ea82a10f0a3db483684490c720dba030cca700c21fdc14e8d9f1931018665382d5077621043f382a120da20f2013c03d03c2079c00e8dd50b7605c200ec00d007a007401381e11dc9010e0f38e50804f010c64f800d003a3f8c5da804519f200f40138e511c3e1cd474a8c7319fa139427c819f19fe15440308dd510ce061c41c40278086003400e8fe3176a00f40278051038a079c639819f04061af4713814d004d0186027805507d5009e021800d003a3f8c5da804519f200047418cf720aa33f423e806a803b01140218cf91636003401e801d03c2327c013806105ce0dc415d80591e4a33bc67f8cfd1a02154406040618086009c01e801d19ea078464f81e718e6006c025c10b02cd009e01e814d003b003400e912501220f5c3ba401d803a010c64f8cf5001a3c1c5da813918e6067c09e401d8086327c67a800d1e0e2ed40228cf9007a0df4147801d05ca080467b802718e6046411c8f3f19fa11e467f85510265009e0cf8166803b0df40218cf5163600340848e4505ba169c6398df30096059a006c04302a205640068c73003a033c67a8027106a1f340c08014804f009c07087d2804f010c1bf8cf303960f3c64f401d808600340a88c7302b200f467a8027193e078400e804d0772061c4034027808600340138cf319ea011467c8491092e05446398159007a072c0258167009a0534051404d8f920eec3ee404b9636067c0b58bb4804f010c0068cf502a231cc0ac803d06fe007464f81a102cd00761b181e10f9a0efc421400d807a007406780c50196003431d8141028e009a006c159003a010401e81e102a200340a68673076a0774051404186a600f2006c03d06a600f47c9801d007a053400e801b01960314067803d03c207140a88007009e014402a80450282051c013803909120b246b7800d08721dbc0208c151842311c61f82030abe17641f640418006013c0288127194e32ac6098060801b000c027800d0d8a30246d88c6e801b0034001804f195630bc11e900c801b01040068ce519be339c64c8ce30aa219443964041809e014c60a8c45188e19443cf4039990e3494620800d19c1009e123824d009a01f419e8445009500760ac8151007a0d4c01c90c9004e0c1c00e824f02d9007601e90c9030a007443a882d019a210a00ec041008601140c888d7106220d42e884bf003906461de8c83119e061c40f41859cba010c02287cd0fb61f3c3e987dd0f961f541888639097e191c2e8874a819b061c3624099808601143ee856f0fa9009e10c826904660614066803d02a2056401c809921920d4c0c88f6b004e064c18c834c832700f40a8815906a600e404c83cf032300f486483d90572011a0c2c03d02a2056401c90c902db3ff402380f30da23daa04cd0c901ea0b6c3688ffd1ed6011e45a80a28073054401e8561010a026424b84fd00722b541ed8047020e18ea023c151007200f41a98c7b010a31dc04c84f9191a0d640718145008e2e8c204804f00a231c414e816d01e60a8c0c28c8e82db0544042803918ee00f41a9835901c605140238ba318e20a746418ad5013212240ac800100a60f640c182cd02da1b6a01cc03d013213e4244849706a60d640718145008e02142b08159007209c4066863b06c205840c4837f03220f3c0c14191809e014468f823f1a6e34240c28d388313013c0288d0d1a46350c5e08cdd1a8a0a740c2c65104a500e601e809909f212241a9835901c60514023808502b201447a182190412060c686817f196e337401c8bc0830700f427c8103866a023204cc03d06a60d640718145008e02140a88045190e34f46878bc5013200847a182190412034465d8ce101ee072c14e87a70f8d0266022803d06a6) (q (ReplayFast.packedGroup 6 0x32c4075878b029a316a00ec01b03ee028c29f801d13ca23e200ec005002a0c4400e8929121e175404e8f5d0f520f641b3837706ea172c1c48aab1b8618d4348401d8e6218e4188852b0baa14d404e88e11eba0f642e5836706ee0dd4486838911fe15f46e14019803a0e3a006c3b1062e3a240048019065203bc7c2800c80433d9c04a401f807e219200ec4c700d900661d881008003000425240178a5614cc033401390f61cea008c50f02e9002e08c811f0e3e0d6c4a78f5880130f34180830d0022005c206800907a6129a004c3d30616002c70180130022063400c830107ae3ddc05f8f5d00ce1fbc7c980090ea20efc03b82f2802f005c19f81450021005e1e980130022063400c8301061a0f5c7bb8f5d00ce1fbc07889368027004c0088301061e0f5c00b801d067e050c8d2901101aa024c1e984bb0bda1c7c0a4401d87a6004400e8301081a0c34253401d829a004200bc01300220f5c20d40138022063426183d70026007400b853f085202a419f40178022130c0c68013003a1774180830d061e0f5c00b801f067e008420783d30976045c0898213016a07a2010c3d7061e0c3418080110026130c0c6801d002e031a00fc011031a130c00983d7061e0c34180801d002e12dc20483951e4e187c02e4017802e102401140178232177401080170a023ddc25d83ad0daa007a011c5dd096e0cec36a83951ad2082a010c5dd0232005c7bb84bb09421e9419e801f9f0a082a00ec301061e44ac0598f16802700440c6800b061600641eb806707a63ddc00985470669004e03388d909a204a2008c01100160c2c00c80a31f0a42d405f83d700ce0f4c7bb820d0a9e1e6a008c0190016028c08a830d1f260b12005c30b00320c341e9800b01463e1418b800d84660d12005c00b07a60c2c1868f8506ca08cc7aa400b8032019c2fc85fd07a6005475f830100323d740c683d702620cfc2068741126e0eec4914009824a0d0c05f4007867207aa002c03f0145000e7fe80030cca16942dc8a4d16b22bcc5a68005000e215c0438ad521920dfc0048b2d058e0bf2004c6250c3202141e9835c800f19945a68ffd149a03940db86190b72169455a9077014a00ec56a9091058d00160018b590cca21dc42b80068007000c00480af1ca23ff48ce80f51ece03dc03983d91ad2468c6df86e30296001403b80ed036624f414d4009a33a03d47fe80f700e60f641b38f671ad2468c6df85a90dc608fc4958933126a24b449885d70c7223fc2be85fe8007000c00680af1ffa09d4004800b196e2eb4637871918a2020c1bf810d0b0a1adc35c86ab0d1e109c7fb8cab05320dc401d40099ffa09d4057800900621fba004cffd00122e8c5e081c706fe068408686a9014a1ad406d818b00fe0342004c155036e03946d686bb0d7a1a9c71381370012027c14c8659007500360018ffd1ca2066c089800d0366028a006c321004a193c2b08178800f001484883d906e20adc4cd400598b634bc0e78cb080073ff442b80af03ea021a000c03d001a00740098217006a00040218ee51d2a0d5c6f1800500060f62002cb5910ee01343e64003803a00f4009800d00020d5c74a80431bc61cd40228003000a13f40468d3c800b007401e8013001a000406c802101ae01cc1288e1f1dca010c1ab8e951bc60d6439a8035004e144c10b8f070dfa141c017857300d2060c0c44003803a00f4009800d0002387c772804300f20d5c74a8de30e6a009c28980450aa205fc0c18cba800300d40138513003a003400982171e0e00f416682df05c20d64127824900020514071800301a644941a3802b01ee141c1f18007002219946b0815f033205241cc8d8f0c5e041c2df8005026a08f428980630aa20ad45e3803719c5004609c80078002009c289803d003a0d641248003068e141c01a80e300560f7c009800d01a603dc89284e50082093c783800700a2381c03c8011013205841de818710e900465d18c8518de117c2a8842a800700d400e803d06b2000407184e50082093c1ab80270a260034009805500a6008c04780a71d46429404c8161077a21d40c38c7b0022323a000c01d049e091401e8359059a00d40068013042e3c1c001800100a6011486480470046007c047841f1ed622d46878c41178a34942d78f3d00720a64193821c808f00f400990c9001a3c1c069912500e23b2c7038046808300741278013001a011469e8041083a107c03a90d480830074127800d008a34f46da8b59007a0b8401a80270a26004c10b8f0709ca13f41ed8041004642940838188808334ec00680131e0e2f040228d3d004e144c0038051224a090c6a0817f08be10aa01ac0410039009e009801d001a00f4022802706ae0d4c01a804b009e13e415d836b0e69013e0228c411a4a013c022800d00263c1c5e281a50362321c83c8cba809f011400e800300a63cf4198834d19c1012e08880ff1e7e2da201ac03d004e3e4c00e803d06a634ac00680131e0e2f2410b8d15004e000c000804f00a602dc62280351e7a0cc46728f8b05321b6c04f82cd1c4e010c772918f0d7a32342b2815a806b00340098f07006900de027805100aa0a740954035806e41e405540278c7a004c00e800d007a01141ab835306b200d40138735049e0e4c15d8b77043500d631e8b691a96054c04490de804f13e45bb818e8027) (ReplayFast.packedGroup 5 0x3d742eb891d0aaa170c319859f11d643bc259801c802b00bc07480171252008445b8005002a028c0ca8925050243c4487863f006223e40338529070a23ac1cc90ef072e07bc76090330c961dc2018c3bd0aee237c3c0860b0eb900be017810f000900be00b84d1124a240c0178009002e24a48d68dd311f2175c6e78f5c805f005c4928021001a02fc31a84d112060c7403380090f061c2c6dc857d006223ac037888711f200bc48e4031802e04b4033402f802e008445b85c30aaa24a4323844d1cea04fc3c08f5d1bb23dd476940219ece00140518017137a065400780111d82243c00480670a8e14a4475812f07f6012200bc0170042028a013c17d001d007610f83c4801b0dc40064017802e009c268801d004f019c010802701d200240028015077a0654486800f1da2151c3c287810e9223a429a88af11c20f1c443822322e62422013c0171221009600280a103e2044c6ce4023832a003e0078025004e048c074400f801e009405181ef0009003e01380e90172009c007802503ea05dc45a80671baa381c01182cb0e420cd2013c027079e3572013c005001e00940fa87fe804b19943118005004e009443b80e8804f19940b486af15a9009631e8e11194204c426e400f804e003c012800501d20f5402b80f304522d846f58d9c804f0f3c00740258cca03a46ea8e070b5216c4007823700ad008e2d885bb1d2a0b2c24d401f803e058a008c3b50021007e19b88ca803b26f4002401187660012007c24b03e603a2002c005032a0014074801d001e004443b81770171003e00e800f034600460088081001d004600e8011001e001407480231f26007c05e4023803a2024007401f852e04140bb401d803a00441e78c7f169a003c00280e91a5e07540eb8f9317e605dc0fd401d8116003a008c6e1001e14b4008807b134900461d5839d1381003e00280e9002a02fc18880110c720e7c176890d001e2442008c005032a005405f80e921e2249449483bd19062b2403389290c7e03a48788311121e0dec7ae8529113a151c47581b9116d003e1de82f6800b001400d81f7076e028c0338015073217340a6864f001e0a142ef916104921cbc30b8625069e07b43d4400f86223d7404e80ba800b001400d80670012003a002c01b002a028c0fb839f1336007429f88f9121e11342ea8067000a002405189250c6a18fc8d683d90f0a1e0c1b387170e16130c32b851300220fe42a5847e803b006c0fb899b001200541cf8005002a0c4405183d906ce24940a6801f0c6a18fc8cc81f300ca05f428986570ed21d9c3788d5911b646b47ae80cf11f1003e00e801b001e028c0e280051a12))) (q (q (ReplayFast.packedGroup 4 0x14641ba802900060d1c01585bb0cca0f9c2038381006a03f400a40358b1a0ca2017c685006100260098d69000600a48478dbf001600bc004832907b209ec2208353054900c600483d8805f004c0058665097a0052014c1c523460082001c013003a071400591a3004207140014013863a002c00e86650762005c00380e9005e0e340408013003e394473b807500e601c46c783c902f61cbc0d4894f02ba148c30e84df00520fda009c665002e07d401780070102002c009402f802e001c1d8808b001d002e1e78f85003a002c01980070556006a005c3cf1ad235741ea801d1d4e002c78840178762005a013cfa107b100766b083cf003a3d9c7038007005e46fc0a78026805f3aa40454027800e03a400f9033015a1cea010c08b000d007675480178036001a00ac1c5000e007c0fa81b2800f005c492802f002e24a448780150cbe008445b863f003a23e42ea844d0a8e3d5c00787850f061e040be90c10e163764293802713be180c2e5891d1aee3d740f58007023206fc289851f0a42194c17f91bf0afa055c2764027802e243c47c844d005e240c2a480271ee5007600b80150cca24a401780e9003a0efc7ae828f0061007600b8929121e00543328ed10f0a0074018c1a90f5100763a485dd002a199400b8929004222dc13e85bb051e) (ReplayFast.packedGroup 3 0x61e780970002000c0114001879a0f241e780110036005c08e8327062a017c0058081002618640b4849d096600348248389097217dc59e8b2d149a2ddc07382650b1610745be802d086600040b240138102002c00b83c9023a017c1e78011001a172c39d81a308e2044c0f885eb06690036819827680170f2408e80b080130014001c009000603a2004cf67000e003400d4003801607148d180030012008400f4009838a004c6b482950b7635747c2831d0016007408c802f0c9e002402d801507a6009a004c0131f0a35a414a8d5d023200ac1ef8008802b002c0e280131aba00bc7c281191ad20a546df83d906a6)) (q (ReplayFast.packedGroup 2 0x241b88ec10136000c00289bd00660d6c1ee9077058a1c7c10c864d01ba177c32c85cd036a046c30380df1aaa009400c40058012000c0008ec102de468c3258e11032a003c2a284c307b616942db84750f51000e000800b0006001476080e9012e003c21880f90226066c0fa81728017000400d83710061) (ReplayFast.packedGroup 0 0x70002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25114 : (runProg 6 (evenMask 217) (s25114,get4 s25114 0) p25114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h64 h78 h91 h95 h96 h106 h109 h114 h120 h128
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have good : Claims4 f s25114 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4211,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z773,(R (R Z5814 u124 124) u126 126),Z773,Z773⟩,⟨Z1787,Z7043,Z1787,Z1787⟩,(R u57 Z2914 57)⟩,⟨⟨(R u1 Z176 1),(R (R Z4666 u112 112) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1032 53),Z6118,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2003 u47 47),Z7360,(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z3353⟩,⟨⟨(R u68 Z378 68),(R (R Z4873 u78 78) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z6370,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2233,(R Z7630 u47 47),Z2233,Z2233⟩,Z3620⟩,⟨⟨Z603,(R Z5283 u126 126),Z603,Z603⟩,⟨Z1459,Z6716,Z1459,Z1459⟩,Z2674,Z3882⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4286 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,(R (R (R Z5852 u112 112) u126 126) u127 127),Z859,Z859⟩,⟨Z1818,(R Z7092 u47 47),Z1818,Z1818⟩,(R u121 Z2939 121)⟩,⟨⟨Z250,(R (R Z4745 u78 78) u114 114),Z250,Z250⟩,⟨Z1092,Z6178,Z1092,Z1092⟩,⟨Z2027,Z7424,Z2027,Z2027⟩,Z3415⟩,⟨⟨Z436,(R (R Z4896 u78 78) u126 126),Z436,Z436⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6458 u95 95),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2272 106),Z7695,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3696⟩,⟨⟨Z655,(R Z5383 u112 112),Z655,Z655⟩,⟨Z1508,Z6769,Z1508,Z1508⟩,(R u117 Z2737 117),(R Z4003 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4415 u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z941 u27 27),(R Z5994 u95 95),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1860 68),(R Z7155 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z3001 57)⟩,⟨⟨Z310,(R (R Z4782 u78 78) u126 126),Z310,Z310⟩,⟨Z1123,Z6246,Z1123,Z1123⟩,⟨(R Z2105 u42 42),(R Z7480 u47 47),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3472⟩,⟨⟨(R u91 Z525 91),(R Z5023 u114 114),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1331,Z6538,Z1331,Z1331⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R Z7784 u47 47) u95 95),(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,Z3756⟩,⟨⟨(R u46 Z671 46),(R (R Z5564 u109 109) u126 126),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z6853 u47 47) u95 95),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,(R u53 Z2758 53),(R (R Z4042 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4604,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z986 4),Z6050,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u46 Z1939 46),(R Z7269 u47 47),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z340 4),(R (R Z4841 u78 78) u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1174,Z6310,Z1174,Z1174⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z7549 u47 47),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3550⟩,⟨⟨(R u4 Z563 4),(R (R Z5166 u109 109) u114 114),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1391 91),Z6622,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2581,Z3837⟩,⟨⟨Z736,(R Z5700 u126 126),Z736,Z736⟩,⟨(R u65 Z1692 65),Z6941,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2844 117),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4226 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z782 u32 32),(R (R (R Z5821 u109 109) u112 112) u126 126),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1796,(R Z7065 u47 47),Z1796,Z1796⟩,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z206 65),(R (R Z4671 u112 112) u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1058 117),(R Z6134 u95 95),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2010,Z7383,Z2010,Z2010⟩,Z3372⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4877 u78 78) u109 109) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1222 96),(R Z6390 u47 47),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2237,(R Z7649 u47 47),Z2237,Z2237⟩,Z3639⟩,⟨⟨Z619,(R Z5293 u112 112),Z619,Z619⟩,⟨Z1472,Z6732,Z1472,Z1472⟩,(R u120 Z2698 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4306 u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z887,(R (R Z5868 u126 126) u127 127),Z887,Z887⟩,⟨(R u4 Z1828 4),Z7118,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 Z2943 121)⟩,⟨⟨Z264,(R Z4752 u78 78),Z264,Z264⟩,⟨Z1105,Z6194,Z1105,Z1105⟩,⟨(R Z2051 u56 56),Z7434,(R Z2051 u56 56),(R Z2051 u56 56)⟩,Z3424⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4903 u78 78) u126 126) u127 127),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1293,Z6474,Z1293,Z1293⟩,⟨(R u46 Z2350 46),(R Z7720 u47 47),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3721⟩,⟨⟨(R u46 Z659 46),(R (R Z5401 u112 112) u126 126),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1518,Z6783,Z1518,Z1518⟩,(R u117 Z2741 117),(R (R Z4017 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4490 u114 114),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z954 91),Z6010,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1874 53),Z7173,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z3013 57)⟩,⟨⟨Z321,(R (R Z4793 u78 78) u114 114),Z321,Z321⟩,⟨Z1127,(R Z6260 u95 95),Z1127,Z1127⟩,⟨(R u121 Z2123 121),Z7502,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3491⟩,⟨⟨Z532,(R (R Z5040 u112 112) u126 126),Z532,Z532⟩,⟨Z1338,(R Z6557 u47 47),Z1338,Z1338⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7809 u47 47),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3780⟩,⟨⟨Z707,(R (R Z5571 u112 112) u127 127),Z707,Z707⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z6875 u47 47),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,(R u53 Z2763 53),Z4055⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4624 u109 109) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z999 68),(R Z6066 u95 95),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,Z7297,Z1963,Z1963⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u4 Z347 4),(R (R Z4846 u78 78) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1179 u95 95),Z6322,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2210 u47 47),Z7567,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3583⟩,⟨⟨(R u68 Z577 68),(R (R Z5177 u112 112) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z6644 u47 47),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,Z2623,Z3859⟩,⟨⟨Z744,(R Z5733 u112 112),Z744,Z744⟩,⟨Z1712,(R Z6968 u47 47),Z1712,Z1712⟩,(R u120 Z2891 120),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4246 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z792 96),(R (R Z5830 u109 109) u126 126),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1803,Z7072,Z1803,Z1803⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z213 65),(R (R Z4686 u114 114) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1065 117),Z6150,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2016,Z7400,Z2016,Z2016⟩,Z3378⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4882 u78 78) u109 109) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R Z6414 u95 95),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,Z7673,Z2241,Z2241⟩,Z3647⟩,⟨⟨(R Z646 u78 78),(R (R Z5310 u124 124) u126 126),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1496 u95 95),Z6738,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u53 Z2722 53),Z3954⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4387,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z911,Z5962,Z911,Z911⟩,⟨(R u4 Z1837 4),Z7126,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2947 57)⟩,⟨⟨Z277,(R (R Z4761 u78 78) u112 112),Z277,Z277⟩,⟨Z1113,Z6214,Z1113,Z1113⟩,⟨(R Z2056 u56 56),(R Z7450 u47 47),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3430⟩,⟨⟨(R u106 Z482 106),(R Z4918 u124 124),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1302,Z6494,Z1302,Z1302⟩,⟨(R u46 Z2357 46),(R Z7739 u95 95),(R u46 Z2357 46),(R u46 Z2357 46)⟩,Z3729⟩,⟨⟨Z663,(R (R Z5415 u124 124) u126 126),Z663,Z663⟩,⟨(R u96 Z1527 96),Z6801,(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u117 Z2745 117),(R (R Z4022 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4496,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z966,Z6030,Z966,Z966⟩,⟨(R u117 Z1903 117),(R Z7199 u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3072⟩,⟨⟨Z328,(R (R Z4818 u78 78) u109 109),Z328,Z328⟩,⟨Z1135,Z6274,Z1135,Z1135⟩,⟨(R u106 Z2176 106),Z7516,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3500⟩,⟨⟨Z546,Z5074,Z546,Z546⟩,⟨(R u91 Z1370 91),(R Z6570 u95 95),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2472,Z7835,Z2472,Z2472⟩,Z3799⟩,⟨⟨Z713,(R (R Z5586 u126 126) u127 127),Z713,Z713⟩,⟨(R u96 Z1649 96),(R Z6898 u47 47),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u53 Z2817 53),(R Z4090 u109 109)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4644 u109 109) u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1008 68),Z6082,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1972 u110 110),(R Z7317 u47 47),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u68 Z361 68),(R (R Z4852 u78 78) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),(R Z6338 u47 47),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2219,Z7586,Z2219,Z2219⟩,Z3591⟩,⟨⟨(R u68 Z586 68),(R Z5207 u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z6664 u47 47),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,Z2649,Z3868⟩,⟨⟨Z753,(R (R Z5789 u109 109) u112 112),Z753,Z753⟩,⟨Z1739,Z6995,Z1739,Z1739⟩,(R u120 Z2898 120),(R Z4166 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4266,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5842 u112 112) u114 114) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z7085,Z1814,Z1814⟩,(R u121 Z2935 121)⟩,⟨⟨Z225,(R (R Z4730 u126 126) u127 127),Z225,Z225⟩,⟨Z1076,Z6170,Z1076,Z1076⟩,⟨Z2023,(R Z7408 u47 47),Z2023,Z2023⟩,Z3388⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R Z6438 u47 47),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2264 u42 42),(R Z7688 u95 95),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3689⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5338 u126 126),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1500,Z6749,Z1500,Z1500⟩,(R u53 Z2729 53),(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4395 u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z916 u114 114),Z5978,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u68 Z1853 68),(R Z7134 u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2953 57)⟩,⟨⟨Z291,(R (R Z4767 u78 78) u127 127),Z291,Z291⟩,⟨Z1119,Z6234,Z1119,Z1119⟩,⟨(R u120 Z2068 120),(R Z7465 u47 47),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3446⟩,⟨⟨Z515,(R Z4950 u126 126),Z515,Z515⟩,⟨Z1320,Z6514,Z1320,Z1320⟩,⟨(R u46 Z2364 46),(R Z7766 u47 47),(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3735⟩,⟨⟨(R u46 Z667 46),(R Z5551 u109 109),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1567,(R Z6826 u47 47),Z1567,Z1567⟩,(R u117 Z2750 117),(R Z4031 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4522 u109 109),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z978 4),Z6040,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1924,(R Z7235 u47 47),Z1924,Z1924⟩,(R Z3077 u64 64)⟩,⟨⟨Z333,(R (R Z4823 u78 78) u124 124),Z333,Z333⟩,⟨Z1158,Z6294,Z1158,Z1158⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z7528 u47 47),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3545⟩,⟨⟨(R u4 Z555 4),(R Z5108 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1387 91),(R (R Z6592 u47 47) u95 95),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 (R u117 Z2544 117) 121),Z3823⟩,⟨⟨Z722,(R Z5661 u126 126),Z722,Z722⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z6929 u47 47),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,(R u53 Z2822 53),(R Z4114 u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4652 u112 112) u114 114),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1015 68),Z6102,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1976 u110 110),Z7343,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3337⟩,⟨⟨(R u68 Z371 68),(R (R Z4857 u78 78) u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1210 96),Z6354,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2224,(R Z7615 u47 47),Z2224,Z2224⟩,Z3603⟩,⟨⟨(R u68 Z592 68),(R Z5256 u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1431 96),Z6682,(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2661,Z3876⟩,⟨⟨(R Z757 u95 95),(R Z5797 u112 112),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z1765,Z7022,Z1765,Z1765⟩,(R u128 (R u120 Z2903 120) 128),Z4190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4219,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z779 u32 32),(R (R (R Z5817 u109 109) u112 112) u114 114),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1788,Z7053,Z1788,Z1788⟩,(R u57 Z2917 57)⟩,⟨⟨(R u1 Z180 1),(R (R Z4667 u112 112) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1038 53),Z6122,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2004,(R (R Z7367 u47 47) u95 95),Z2004,Z2004⟩,Z3355⟩,⟨⟨(R u68 Z379 68),(R (R Z4874 u78 78) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u120 Z1218 120),Z6374,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2234,Z7633,Z2234,Z2234⟩,Z3632⟩,⟨⟨Z607,(R (R Z5285 u109 109) u112 112),Z607,Z607⟩,⟨Z1469,Z6719,Z1469,Z1469⟩,Z2675,Z3883⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4290 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R (R Z5854 u114 114) u124 124),Z864,Z864⟩,⟨(R u4 Z1822 4),Z7107,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 Z2940 121)⟩,⟨⟨Z251,(R Z4746 u78 78),Z251,Z251⟩,⟨Z1093,Z6182,Z1093,Z1093⟩,⟨Z2028,Z7428,Z2028,Z2028⟩,Z3417⟩,⟨⟨Z440,(R (R Z4897 u78 78) u127 127),Z440,Z440⟩,⟨(R u121 Z1279 121),Z6462,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z7702 u47 47) u95 95),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3697⟩,⟨⟨(R u46 Z656 46),(R (R Z5390 u109 109) u112 112),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1509,(R Z6776 u47 47),Z1509,Z1509⟩,(R u117 Z2738 117),(R Z4004 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4419 u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z942 u27 27),Z5998,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1862 68),(R Z7160 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z3002 57)⟩,⟨⟨Z315,(R Z4785 u78 78),Z315,Z315⟩,⟨Z1124,Z6250,Z1124,Z1124⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7481,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3475⟩,⟨⟨Z526,(R (R Z5029 u109 109) u112 112),Z526,Z526⟩,⟨Z1335,Z6542,Z1335,Z1335⟩,⟨(R (R Z2449 u109 109) u112 112),(R (R Z7788 u47 47) u95 95),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3762⟩,⟨⟨(R u46 Z672 46),(R (R Z5566 u112 112) u114 114),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R (R Z1578 u27 27) u32 32),(R Z6860 u47 47),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,(R u53 Z2760 53),(R (R Z4043 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4612 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z987 4),Z6054,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u46 Z1942 46),(R Z7275 u47 47),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z341 4),(R (R Z4842 u78 78) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1176 u95 95),Z6312,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z7554 u47 47),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3566⟩,⟨⟨(R u4 Z564 4),(R (R Z5170 u109 109) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u91 Z1392 91) u95 95),Z6630,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,Z2582,Z3839⟩,⟨⟨Z738,(R (R Z5705 u124 124) u126 126),Z738,Z738⟩,⟨(R u65 Z1698 65),(R Z6943 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2845 117),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4227 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z783 u32 32),(R (R (R Z5822 u109 109) u112 112) u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1797,Z7068,Z1797,Z1797⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z207 65),(R Z4674 u114 114),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1059 117),Z6138,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2012,(R Z7385 u47 47),Z2012,Z2012⟩,Z3373⟩,⟨⟨(R u1 Z392 1),(R (R Z4878 u78 78) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z6394,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2238,Z7650,Z2238,Z2238⟩,Z3641⟩,⟨⟨Z620,(R (R Z5296 u112 112) u126 126),Z620,Z620⟩,⟨Z1473,Z6733,Z1473,Z1473⟩,(R u120 Z2699 120),Z3907⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4310 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z888,(R (R (R Z5872 u124 124) u126 126) u127 127),Z888,Z888⟩,⟨(R u4 Z1833 4),(R Z7119 u95 95),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2944 121)⟩,⟨⟨Z270,(R Z4754 u78 78),Z270,Z270⟩,⟨Z1107,Z6202,Z1107,Z1107⟩,⟨Z2052,(R Z7441 u47 47),Z2052,Z2052⟩,Z3425⟩,⟨⟨(R Z466 u42 42),Z4904,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1296,(R Z6482 u47 47),Z1296,Z1296⟩,⟨(R u46 Z2351 46),(R Z7724 u47 47),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3722⟩,⟨⟨Z660,(R (R Z5402 u112 112) u127 127),Z660,Z660⟩,⟨Z1519,(R Z6784 u95 95),Z1519,Z1519⟩,(R u117 Z2742 117),(R (R Z4018 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4491 u114 114),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z956,(R Z6018 u47 47),Z956,Z956⟩,⟨(R u53 Z1879 53),Z7178,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z3039 121)⟩,⟨⟨Z322,(R (R Z4796 u78 78) u124 124),Z322,Z322⟩,⟨Z1128,Z6262,Z1128,Z1128⟩,⟨(R u121 Z2125 121),(R Z7509 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3493⟩,⟨⟨(R u91 Z535 91),(R Z5042 u114 114),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1339,(R Z6558 u47 47),Z1339,Z1339⟩,⟨(R u46 Z2465 46),(R Z7824 u47 47),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3786⟩,⟨⟨Z708,(R Z5572 u114 114),Z708,Z708⟩,⟨(R u96 Z1646 96),(R Z6881 u47 47),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u120 (R u117 Z2782 117) 120),Z4059⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4626 u109 109) u114 114),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1002 68),Z6070,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1966,Z7301,Z1966,Z1966⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z351 4),(R (R Z4847 u78 78) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1180 u95 95),Z6326,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2212 u47 47),(R Z7575 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3585⟩,⟨⟨(R u68 Z580 68),(R (R Z5181 u114 114) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1418 u27 27),Z6646,(R Z1418 u27 27),(R Z1418 u27 27)⟩,Z2634,Z3860⟩,⟨⟨Z746,(R (R Z5736 u112 112) u126 126),Z746,Z746⟩,⟨(R Z1734 u42 42),(R Z6979 u47 47),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u128 (R u120 Z2893 120) 128),Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4247 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z806 u78 78) u112 112),(R (R (R Z5835 u109 109) u124 124) u126 126),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1805,(R Z7073 u95 95),Z1805,Z1805⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z214 65),(R Z4702 u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1067 117),(R Z6158 u47 47),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2018,Z7401,Z2018,Z2018⟩,Z3382⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4883 u78 78) u112 112) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1254 57),Z6422,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2242,(R Z7675 u47 47),Z2242,Z2242⟩,Z3649⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5311 u124 124) u127 127),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1497 u95 95),(R Z6739 u95 95),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u53 Z2724 53),(R Z3971 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4390 u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z913 u114 114),Z5966,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u4 Z1838 4),(R Z7128 u95 95),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z279 u78 78),(R (R Z4762 u78 78) u114 114),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1114,(R Z6222 u47 47),Z1114,Z1114⟩,⟨(R u120 Z2059 120),(R Z7455 u95 95),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3441⟩,⟨⟨(R Z487 u78 78),(R Z4919 u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1305,Z6502,Z1305,Z1305⟩,⟨(R u46 Z2358 46),Z7754,(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3730⟩,⟨⟨Z664,(R (R Z5416 u124 124) u127 127),Z664,Z664⟩,⟨(R u96 Z1528 96),(R Z6803 u47 47),(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u117 Z2747 117),(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4502 u124 124),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z970,Z6034,Z970,Z970⟩,⟨(R u117 Z1907 117),(R Z7212 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R Z3073 u64 64)⟩,⟨⟨Z329,(R (R Z4819 u78 78) u112 112),Z329,Z329⟩,⟨Z1137,(R Z6282 u47 47),Z1137,Z1137⟩,⟨(R u106 Z2177 106),(R Z7522 u95 95),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3501⟩,⟨⟨(R u4 Z548 4),(R Z5081 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1375 91),(R Z6578 u95 95),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7846 u47 47),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3801⟩,⟨⟨Z716,(R Z5655 u109 109),Z716,Z716⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6907,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u53 Z2818 53),(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4646 u109 109) u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1010 68),(R Z6090 u47 47),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1973,(R Z7329 u47 47),Z1973,Z1973⟩,Z3319⟩,⟨⟨(R u68 Z365 68),(R (R Z4853 u78 78) u114 114),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z6340 u47 47),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2220,(R Z7594 u47 47),Z2220,Z2220⟩,Z3593⟩,⟨⟨(R u68 Z587 68),(R Z5227 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1422 91),Z6666,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2658,Z3873⟩,⟨⟨(R Z754 u95 95),(R (R Z5793 u109 109) u124 124),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u106 Z1743 106),(R Z6998 u47 47),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u128 (R u120 Z2900 120) 128),(R Z4167 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4272,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R (R Z5845 u112 112) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,(R Z7086 u95 95),Z1815,Z1815⟩,(R u121 Z2936 121)⟩,⟨⟨Z228,(R Z4737 u78 78),Z228,Z228⟩,⟨Z1087,Z6172,Z1087,Z1087⟩,⟨Z2024,Z7417,Z2024,Z2024⟩,Z3390⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z6440 u47 47),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2266 u42 42),Z7691,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3691⟩,⟨⟨(R Z651 u109 109),(R Z5339 u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1505,(R Z6761 u47 47),Z1505,Z1505⟩,(R u53 Z2732 53),(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4398 u114 114),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z917,Z5982,Z917,Z917⟩,⟨(R u68 Z1854 68),Z7135,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2955 57)⟩,⟨⟨Z302,(R Z4773 u78 78),Z302,Z302⟩,⟨Z1120,Z6236,Z1120,Z1120⟩,⟨(R u120 Z2072 120),(R Z7471 u47 47),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3469⟩,⟨⟨(R Z517 u27 27),(R Z4972 u112 112),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1325,(R Z6522 u47 47),Z1325,Z1325⟩,⟨(R u46 Z2368 46),(R (R Z7773 u47 47) u95 95),(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3737⟩,⟨⟨(R u46 Z668 46),(R (R Z5559 u109 109) u112 112),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1568,(R Z6836 u47 47),Z1568,Z1568⟩,(R u117 Z2751 117),(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4526 u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z980 4),Z6042,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1931,(R Z7254 u47 47),Z1931,Z1931⟩,(R Z3078 u64 64)⟩,⟨⟨Z334,(R (R Z4824 u78 78) u126 126),Z334,Z334⟩,⟨Z1161,Z6298,Z1161,Z1161⟩,⟨(R (R u106 Z2184 106) u110 110),Z7529,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,Z3546⟩,⟨⟨(R u4 Z557 4),(R Z5113 u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z6594 u95 95),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,(R u121 (R u117 Z2550 117) 121),Z3830⟩,⟨⟨Z732,(R (R Z5680 u109 109) u112 112),Z732,Z732⟩,⟨(R u1 Z1663 1),Z6934,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 (R u117 Z2833 117) 120),(R Z4115 u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4654 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1016 68),Z6106,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1977,(R Z7350 u47 47),Z1977,Z1977⟩,Z3341⟩,⟨⟨(R u68 Z372 68),(R (R Z4868 u78 78) u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u120 Z1212 120),Z6358,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2228,Z7618,Z2228,Z2228⟩,Z3606⟩,⟨⟨Z595,(R Z5260 u109 109),Z595,Z595⟩,⟨(R u96 Z1432 96),(R Z6702 u47 47),(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2665,Z3877⟩,⟨⟨Z758,(R (R Z5800 u112 112) u126 126),Z758,Z758⟩,⟨Z1771,(R Z7024 u47 47),Z1771,Z1771⟩,(R u120 Z2904 120),Z4198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4222 u109 109),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z780,(R (R Z5818 u109 109) u112 112),Z780,Z780⟩,⟨Z1789,Z7057,Z1789,Z1789⟩,(R u57 Z2918 57)⟩,⟨⟨(R u1 Z186 1),(R (R Z4668 u112 112) u126 126),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1053 117),Z6126,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2007,(R Z7374 u47 47),Z2007,Z2007⟩,Z3357⟩,⟨⟨Z384,(R (R Z4875 u78 78) u127 127),Z384,Z384⟩,⟨(R u96 Z1219 96),Z6378,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2235,(R Z7640 u47 47),Z2235,Z2235⟩,Z3633⟩,⟨⟨Z609,(R (R Z5289 u109 109) u124 124),Z609,Z609⟩,⟨Z1470,Z6721,Z1470,Z1470⟩,Z2681,Z3884⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4296,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R (R (R Z5862 u114 114) u126 126) u127 127),Z882,Z882⟩,⟨(R u4 Z1825 4),Z7108,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2941 121)⟩,⟨⟨Z253,(R (R Z4748 u78 78) u124 124),Z253,Z253⟩,⟨Z1098,Z6186,Z1098,Z1098⟩,⟨Z2029,Z7429,Z2029,Z2029⟩,Z3418⟩,⟨⟨Z461,(R (R (R Z4901 u78 78) u124 124) u126 126),Z461,Z461⟩,⟨(R u121 Z1280 121),Z6466,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2302 46),(R Z7715 u47 47),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3716⟩,⟨⟨Z657,(R (R Z5395 u109 109) u126 126),Z657,Z657⟩,⟨Z1510,Z6781,Z1510,Z1510⟩,(R u117 Z2739 117),(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4470,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z948 91),Z6002,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1863 68),(R Z7164 u47 47),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z3010 57)⟩,⟨⟨Z316,(R (R Z4791 u78 78) u109 109),Z316,Z316⟩,⟨Z1125,Z6254,Z1125,Z1125⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7486 u47 47),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3488⟩,⟨⟨(R u91 Z529 91),(R (R Z5030 u109 109) u114 114),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1336,Z6546,Z1336,Z1336⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R Z7794 u47 47) u95 95),(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,Z3763⟩,⟨⟨Z705,(R Z5567 u112 112),Z705,Z705⟩,⟨(R u96 Z1643 96),(R Z6866 u47 47),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u53 Z2761 53),(R (R Z4044 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4614 u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z989 4),Z6058,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1954,(R Z7280 u47 47),Z1954,Z1954⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z345 4),(R (R Z4843 u78 78) u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1177 u95 95),(R Z6314 u95 95),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2189,(R Z7558 u47 47),Z2189,Z2189⟩,Z3581⟩,⟨⟨(R u4 Z566 4),(R (R Z5171 u109 109) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u91 Z1393 91) u95 95),Z6634,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,Z2585,Z3854⟩,⟨⟨Z740,(R (R Z5725 u109 109) u112 112),Z740,Z740⟩,⟨(R u65 Z1700 65),Z6949,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2848 117),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4230 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z784 u32 32),(R (R Z5823 u109 109) u114 114),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1799,Z7070,Z1799,Z1799⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z208 65),(R Z4676 u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1062 117),Z6142,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2013,(R Z7389 u47 47),Z2013,Z2013⟩,Z3375⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z6402,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2239,(R (R Z7657 u47 47) u95 95),Z2239,Z2239⟩,Z3642⟩,⟨⟨Z637,(R Z5298 u114 114),Z637,Z637⟩,⟨Z1481,Z6736,Z1481,Z1481⟩,(R (R Z2716 u114 114) u124 124),Z3919⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4311 u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z895,Z5954,Z895,Z895⟩,⟨(R u4 Z1834 4),Z7122,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z275 u78 78),(R Z4756 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1108,Z6206,Z1108,Z1108⟩,⟨(R Z2053 u56 56),Z7447,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3427⟩,⟨⟨(R u106 Z470 106),Z4905,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1299,(R Z6484 u47 47),Z1299,Z1299⟩,⟨(R u46 Z2352 46),(R Z7730 u47 47),(R u46 Z2352 46),(R u46 Z2352 46)⟩,Z3726⟩,⟨⟨(R u46 Z661 46),(R (R Z5407 u114 114) u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1520,(R Z6790 u47 47),Z1520,Z1520⟩,(R u117 Z2743 117),(R (R Z4019 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4492 u114 114),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z958 91),(R Z6020 u47 47),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1885 53),(R Z7185 u47 47),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z323,(R (R Z4797 u78 78) u126 126),Z323,Z323⟩,⟨Z1129,Z6266,Z1129,Z1129⟩,⟨(R u106 Z2166 106),Z7510,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3495⟩,⟨⟨(R u91 Z538 91),(R (R Z5044 u114 114) u124 124),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1340,(R Z6560 u47 47),Z1340,Z1340⟩,⟨(R u46 Z2467 46),(R Z7830 u47 47),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3787⟩,⟨⟨Z710,(R (R Z5584 u124 124) u126 126),Z710,Z710⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6886,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,(R u120 (R u117 Z2783 117) 120),Z4067⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4630 u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1004 68),Z6074,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1969,Z7302,Z1969,Z1969⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u4 Z352 4),(R Z4850 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1181 u95 95),Z6330,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2214 u47 47),Z7576,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3586⟩,⟨⟨(R u68 Z581 68),(R (R Z5192 u126 126) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6654,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,Z2635,Z3861⟩,⟨⟨Z749,(R (R Z5740 u114 114) u124 124),Z749,Z749⟩,⟨(R Z1736 u42 42),Z6982,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u128 (R u120 Z2894 120) 128),(R Z4158 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4251 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,(R (R (R Z5837 u109 109) u126 126) u127 127),Z811,Z811⟩,⟨Z1808,(R Z7079 u47 47),Z1808,Z1808⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z218 65),(R Z4704 u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1069 117),(R Z6160 u47 47),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2021,(R Z7402 u95 95),Z2021,Z2021⟩,Z3384⟩,⟨⟨(R u65 Z421 65),(R (R Z4884 u78 78) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6426,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2247,(R Z7679 u47 47),Z2247,Z2247⟩,Z3651⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z5332 u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1498,(R Z6745 u47 47),Z1498,Z1498⟩,(R u53 Z2725 53),(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4391 u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z914 u114 114),Z5970,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u68 Z1848 68),Z7131,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z280 u78 78),(R Z4763 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1116,(R Z6224 u47 47),Z1116,Z1116⟩,⟨Z2060,(R Z7456 u95 95),Z2060,Z2060⟩,Z3443⟩,⟨⟨Z493,(R Z4920 u127 127),Z493,Z493⟩,⟨Z1310,Z6506,Z1310,Z1310⟩,⟨(R u46 Z2362 46),(R Z7756 u47 47),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3732⟩,⟨⟨(R u46 Z665 46),(R (R Z5417 u126 126) u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u96 Z1537 96),(R Z6815 u47 47),(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R u117 Z2748 117),(R (R Z4027 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4504 u124 124),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z973 4),Z6036,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1909 117),(R Z7224 u47 47),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R Z3074 u64 64)⟩,⟨⟨Z330,(R (R Z4820 u78 78) u114 114),Z330,Z330⟩,⟨Z1138,(R Z6284 u47 47),Z1138,Z1138⟩,⟨(R u106 Z2178 106),Z7525,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3505⟩,⟨⟨(R u4 Z551 4),(R Z5086 u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1377 91),(R Z6582 u95 95),(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R u57 (R u53 Z2512 53) 57),Z3803⟩,⟨⟨Z717,(R Z5656 u112 112),Z717,Z717⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z6914 u47 47),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R u53 Z2820 53),Z4103⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4647 u109 109) u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1012 68),(R Z6092 u47 47),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1974 u110 110),Z7333,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3327⟩,⟨⟨(R u68 Z366 68),(R Z4854 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6342,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2221,(R (R Z7602 u47 47) u95 95),Z2221,Z2221⟩,Z3594⟩,⟨⟨(R u68 Z589 68),(R Z5228 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z6678 u47 47),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,Z2659,Z3874⟩,⟨⟨(R Z755 u95 95),(R (R Z5794 u109 109) u126 126),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u106 Z1749 106),(R (R Z7006 u47 47) u95 95),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u120 Z2901 120),(R Z4182 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4282 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R (R Z5846 u112 112) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,Z7089,Z1816,Z1816⟩,(R u121 Z2937 121)⟩,⟨⟨Z248,(R (R Z4743 u78 78) u109 109),Z248,Z248⟩,⟨Z1088,Z6174,Z1088,Z1088⟩,⟨Z2025,Z7418,Z2025,Z2025⟩,Z3412⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4892 u78 78) u114 114) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6442,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2268 u42 42),Z7692,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3692⟩,⟨⟨Z653,Z5368,Z653,Z653⟩,⟨Z1506,Z6764,Z1506,Z1506⟩,(R u53 Z2735 53),(R Z3988 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4411 u124 124),Z88,Z88⟩,⟨(R Z938 u27 27),Z5986,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1857 68),(R (R Z7142 u47 47) u95 95),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z303,(R (R Z4776 u78 78) u109 109),Z303,Z303⟩,⟨Z1121,Z6238,Z1121,Z1121⟩,⟨(R Z2078 u112 112),(R Z7476 u47 47),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3470⟩,⟨⟨(R Z518 u27 27),(R Z4973 u114 114),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1326,(R Z6524 u47 47),Z1326,Z1326⟩,⟨(R u46 (R Z2370 u42 42) 46),(R (R Z7779 u47 47) u95 95),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3741⟩,⟨⟨Z669,(R Z5561 u109 109),Z669,Z669⟩,⟨Z1569,(R Z6839 u95 95),Z1569,Z1569⟩,(R u117 Z2752 117),(R (R Z4039 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4546 u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z982 4),Z6044,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u46 Z1935 46),Z7255,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z335 4),(R (R Z4825 u78 78) u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1165,Z6302,Z1165,Z1165⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z7536 u47 47) u95 95),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z3547⟩,⟨⟨(R u4 Z560 4),(R Z5114 u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u91 Z1389 91) u95 95),Z6602,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,(R u121 (R u117 Z2551 117) 121),Z3833⟩,⟨⟨Z733,(R (R Z5685 u109 109) u126 126),Z733,Z733⟩,⟨(R u1 Z1674 1),Z6936,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u120 (R u117 Z2835 117) 120),(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4655 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1023,Z6110,Z1023,Z1023⟩,⟨Z1984,(R Z7353 u95 95),Z1984,Z1984⟩,Z3351⟩,⟨⟨(R u68 Z373 68),(R (R Z4869 u78 78) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1213 96),Z6362,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2230,(R Z7620 u47 47),Z2230,Z2230⟩,Z3611⟩,⟨⟨Z599,(R Z5266 u126 126),Z599,Z599⟩,⟨Z1447,(R Z6704 u47 47),Z1447,Z1447⟩,Z2666,Z3880⟩,⟨⟨Z765,(R (R Z5801 u112 112) u127 127),Z765,Z765⟩,⟨Z1773,(R Z7028 u47 47),Z1773,Z1773⟩,(R u128 (R u120 Z2905 120) 128),Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4223 u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z781 u32 32),(R (R (R Z5820 u109 109) u112 112) u124 124),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1793,Z7058,Z1793,Z1793⟩,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z202 65),(R (R Z4670 u112 112) u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1056 117),Z6130,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2008,(R Z7380 u47 47),Z2008,Z2008⟩,Z3359⟩,⟨⟨Z387,(R (R (R Z4876 u78 78) u109 109) u112 112),Z387,Z387⟩,⟨(R u120 Z1221 120),Z6382,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2236,Z7641,Z2236,Z2236⟩,Z3637⟩,⟨⟨Z615,(R (R Z5290 u109 109) u126 126),Z615,Z615⟩,⟨Z1471,Z6731,Z1471,Z1471⟩,(R Z2689 u56 56),Z3885⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4302 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z885,(R (R Z5866 u124 124) u126 126),Z885,Z885⟩,⟨(R u4 Z1827 4),(R Z7115 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2942 121)⟩,⟨⟨Z254,(R (R Z4749 u78 78) u126 126),Z254,Z254⟩,⟨Z1101,Z6190,Z1101,Z1101⟩,⟨Z2030,(R Z7431 u47 47),Z2030,Z2030⟩,Z3422⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4902 u78 78) u124 124) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1288,Z6470,Z1288,Z1288⟩,⟨(R Z2321 u47 47),Z7718,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3719⟩,⟨⟨Z658,(R (R Z5397 u112 112) u114 114),Z658,Z658⟩,⟨Z1517,Z6782,Z1517,Z1517⟩,(R u117 Z2740 117),(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4487 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z952 91),Z6006,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1864 68),(R Z7170 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z3011 57)⟩,⟨⟨Z317,(R (R Z4792 u78 78) u112 112),Z317,Z317⟩,⟨Z1126,Z6256,Z1126,Z1126⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7501,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3489⟩,⟨⟨(R u91 Z531 91),(R (R Z5034 u109 109) u126 126),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1337,Z6550,Z1337,Z1337⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R Z7805 u47 47),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,Z3778⟩,⟨⟨Z706,(R (R Z5570 u112 112) u126 126),Z706,Z706⟩,⟨(R u96 Z1644 96),(R Z6871 u47 47),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u53 Z2762 53),Z4051⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4623 u109 109) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z990 4),Z6062,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1957,(R Z7290 u47 47),Z1957,Z1957⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z346 4),(R Z4844 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1178,Z6318,Z1178,Z1178⟩,⟨Z2198,(R Z7564 u47 47),Z2198,Z2198⟩,Z3582⟩,⟨⟨(R u68 Z574 68),(R (R Z5176 u112 112) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,(R Z6642 u47 47),Z1394,Z1394⟩,Z2613,Z3858⟩,⟨⟨Z742,(R (R Z5730 u109 109) u126 126),Z742,Z742⟩,⟨Z1706,(R Z6956 u47 47),Z1706,Z1706⟩,(R u128 (R u120 Z2890 120) 128),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4236,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z790 96),(R (R (R Z5826 u109 109) u114 114) u126 126),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1802,Z7071,Z1802,Z1802⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z212 65),(R (R Z4682 u114 114) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1064 117),Z6146,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2014,(R Z7395 u47 47),Z2014,Z2014⟩,Z3376⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4881 u78 78) u109 109) u126 126),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z6410,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2240,(R Z7670 u47 47),Z2240,Z2240⟩,Z3644⟩,⟨⟨Z639,(R Z5305 u126 126),Z639,Z639⟩,⟨(R Z1495 u95 95),Z6737,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u53 Z2721 53),(R Z3950 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4374,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z901,Z5958,Z901,Z901⟩,⟨(R u4 Z1836 4),(R Z7125 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2946⟩,⟨⟨(R Z276 u78 78),(R (R Z4760 u78 78) u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1110,Z6210,Z1110,Z1110⟩,⟨(R Z2054 u56 56),Z7448,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3428⟩,⟨⟨(R u106 Z476 106),Z4907,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1300,Z6486,Z1300,Z1300⟩,⟨(R u46 Z2356 46),(R (R Z7738 u47 47) u95 95),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3727⟩,⟨⟨(R u46 Z662 46),(R Z5411 u127 127),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R Z1521 u32 32),(R Z6797 u95 95),(R Z1521 u32 32),(R Z1521 u32 32)⟩,(R u117 Z2744 117),(R (R Z4020 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4494,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u91 Z961 91),Z6022,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1900 117),Z7192,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z327,(R (R Z4798 u78 78) u127 127),Z327,Z327⟩,⟨Z1134,Z6270,Z1134,Z1134⟩,⟨(R u106 Z2171 106),(R Z7513 u95 95),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3498⟩,⟨⟨Z541,(R (R Z5045 u114 114) u126 126),Z541,Z541⟩,⟨(R u91 Z1369 91),Z6562,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u46 Z2469 46),(R Z7834 u47 47),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3789⟩,⟨⟨Z711,(R (R Z5585 u124 124) u127 127),Z711,Z711⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6891,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,(R u117 Z2789 117),Z4087⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4638 u109 109) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1006 68),Z6078,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1971 u110 110),(R Z7304 u47 47),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u4 Z353 4),(R (R Z4851 u78 78) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1182,(R Z6337 u47 47),Z1182,Z1182⟩,⟨(R Z2215 u47 47),(R Z7585 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3589⟩,⟨⟨(R u68 Z583 68),(R Z5201 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1420 u32 32),(R Z6662 u47 47),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2639,Z3866⟩,⟨⟨(R Z752 u95 95),(R (R Z5750 u124 124) u126 126),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R Z1738 u42 42),(R Z6989 u47 47),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u120 Z2897 120),(R Z4162 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4258,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5841 u112 112) u114 114) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,Z7083,Z1813,Z1813⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z219 65),(R (R Z4722 u124 124) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1070,Z6162,Z1070,Z1070⟩,⟨Z2022,Z7406,Z2022,Z2022⟩,Z3385⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z6430,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2248,(R Z7685 u47 47),Z2248,Z2248⟩,Z3684⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5333 u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1499 u95 95),Z6748,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u53 Z2728 53),(R Z3979 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4394 u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z915 u114 114),Z5974,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u68 Z1851 68),Z7132,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2951 57)⟩,⟨⟨Z281,(R (R Z4766 u78 78) u126 126),Z281,Z281⟩,⟨Z1118,Z6226,Z1118,Z1118⟩,⟨(R u120 Z2062 120),(R (R Z7458 u47 47) u95 95),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3445⟩,⟨⟨(R Z514 u27 27),Z4938,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1313,Z6510,Z1313,Z1313⟩,⟨(R u46 Z2363 46),(R Z7760 u47 47),(R u46 Z2363 46),(R u46 Z2363 46)⟩,Z3733⟩,⟨⟨Z666,(R Z5530 u126 126),Z666,Z666⟩,⟨(R (R Z1551 u78 78) u126 126),Z6819,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,(R u117 Z2749 117),(R (R Z4028 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4520,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z976 4),Z6038,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1913 117),Z7228,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R Z3075 u64 64)⟩,⟨⟨Z332,(R Z4821 u78 78),Z332,Z332⟩,⟨Z1146,Z6286,Z1146,Z1146⟩,⟨(R u106 Z2182 106),Z7526,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3531⟩,⟨⟨(R u4 Z554 4),(R Z5087 u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1381 91),(R (R Z6590 u47 47) u95 95),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u57 (R u53 Z2518 53) 57),Z3806⟩,⟨⟨Z719,(R Z5660 u124 124),Z719,Z719⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6922,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u53 Z2821 53),(R Z4111 u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4650 u112 112) u114 114),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1013 68),Z6094,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1975 u110 110),(R Z7340 u47 47),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3331⟩,⟨⟨(R u68 Z367 68),(R (R Z4856 u78 78) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1208 u32 32) u56 56),Z6350,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2222,(R Z7609 u47 47),Z2222,Z2222⟩,Z3596⟩,⟨⟨(R u68 Z590 68),(R Z5232 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z6680 u47 47),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,Z2660,Z3875⟩,⟨⟨(R Z756 u95 95),(R (R Z5796 u112 112) u114 114),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R Z1761 u114 114),(R Z7019 u47 47),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u128 (R u120 Z2902 120) 128),(R Z4187 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4283 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5850 u112 112) u124 124) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,Z7090,Z1817,Z1817⟩,(R u121 Z2938 121)⟩,⟨⟨Z249,(R (R Z4744 u78 78) u112 112),Z249,Z249⟩,⟨Z1090,Z6176,Z1090,Z1090⟩,⟨Z2026,(R Z7420 u47 47),Z2026,Z2026⟩,Z3413⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4893 u78 78) u114 114) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6450,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2270 106),(R Z7694 u47 47),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3694⟩,⟨⟨Z654,(R Z5382 u109 109),Z654,Z654⟩,⟨Z1507,Z6768,Z1507,Z1507⟩,(R u53 Z2736 53),(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4414 u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z940,Z5990,Z940,Z940⟩,⟨(R u68 Z1859 68),(R Z7149 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z3000 57)⟩,⟨⟨Z304,(R (R Z4777 u78 78) u112 112),Z304,Z304⟩,⟨Z1122,Z6242,Z1122,Z1122⟩,⟨(R u57 Z2095 57),Z7477,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3471⟩,⟨⟨Z523,(R Z4977 u126 126),Z523,Z523⟩,⟨Z1328,Z6526,Z1328,Z1328⟩,⟨Z2445,(R Z7782 u95 95),Z2445,Z2445⟩,Z3742⟩,⟨⟨(R u46 Z670 46),(R (R Z5563 u109 109) u124 124),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1573,(R Z6845 u47 47),Z1573,Z1573⟩,Z2753,(R (R Z4040 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4600 u114 114),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z984 4),Z6046,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1937,(R (R Z7262 u47 47) u95 95),Z1937,Z1937⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z339 4),(R Z4838 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1167,Z6306,Z1167,Z1167⟩,⟨(R u106 Z2186 106),(R Z7543 u47 47),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3548⟩,⟨⟨(R u4 Z561 4),(R (R Z5165 u109 109) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z6618 u47 47),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,Z2576,Z3835⟩,⟨⟨Z735,(R (R Z5691 u112 112) u126 126),Z735,Z735⟩,⟨(R u65 Z1689 65),Z6940,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 (R u117 Z2836 117) 120),Z4123⟩⟩,⟨⟨⟨Z175,(R Z4656 u112 112),Z175,Z175⟩,⟨(R u53 Z1027 53),Z6114,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1998 u47 47),(R Z7359 u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z3352⟩,⟨⟨(R u68 Z377 68),(R (R Z4870 u78 78) u114 114),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u120 Z1215 120),(R Z6366 u95 95),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2232,(R Z7624 u47 47),Z2232,Z2232⟩,Z3613⟩,⟨⟨Z602,(R Z5277 u109 109),Z602,Z602⟩,⟨Z1450,Z6713,Z1450,Z1450⟩,Z2668,Z3881⟩,⟨⟨Z771,(R (R Z5804 u114 114) u124 124),Z771,Z771⟩,⟨Z1782,Z7038,Z1782,Z1782⟩,(R u120 Z2908 120),Z4210⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25114 ok25114)
