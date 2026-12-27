import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s24555 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 125353251864604) (lf 155659) (lf 155659)) (node (lf 11745468587) (lf 112161863598126) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 124807723745348) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 720976) (lf 2023669) (lf 2023669))) (node (node (lf 24740957921293) (lf 16107233392) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959783715618958) (lf 8855401027962940342330) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974708232082422267924) (lf 6936669404126758780942) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1007675)) (node (node (lf 83572884127876) (lf 1144013269854748700) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819308711) (lf 7896134317226884448332) (lf 12819308711) (lf 12819308711)) (node (lf 9003056068993060733092) (lf 127553281785876) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244321)) (node (node (lf 10551816850382935736334) (lf 1135002771930857502) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 138551150149804) (lf 1022401787740766228) (lf 138551150149804) (lf 138551150149804)) (node (lf 7584194661) (lf 1044931877552914464) (lf 7584194661) (lf 7584194661)) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 981879285692973100) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238057828838834188) (lf 9371873826633658515502) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 666609712812425228) (lf 1679437) (lf 1679437)) (lf 8389599349)) (node (node (lf 81605370651179753903570950) (lf 1035940073407561804) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 797232803100295312) (lf 136353133035596) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106603545) (lf 792711605111881742) (lf 48934106603545) (lf 48934106603545)) (lf 14093884496544902529086)) (node (node (lf 5972893719) (lf 17046683676) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 8412679181188222074958) (lf 1515577) (lf 1515577)) (node (lf 62129454243941) (lf 7010555464011580047382) (lf 62129454243941) (lf 62129454243941)) (lf 3260721)) (node (node (lf 55528894308389) (lf 17046683678) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 15234940950) (lf 13624729795) (lf 13624729795)) (node (lf 16980484301) (lf 5906235424) (lf 16980484301) (lf 16980484301)) (lf 3309929))) (node (node (node (lf 1630343) (lf 1035926879268028468) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 125356405981236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 103363488743436) (lf 1695823) (lf 1695823)) (lf 1135043461982748852)) (node (node (lf 5435957261) (lf 1135024762768031830) (lf 5435957261) (lf 5435957261)) (node (lf 1466515) (lf 16107044948) (lf 1466515) (lf 1466515)) (node (lf 1794263) (lf 127552879132686) (lf 1794263) (lf 1794263)) (lf 139654890193136)) (node (node (lf 120409073868947) (lf 126450682986524) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550600218) (lf 1135033558256894036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136904835899561) (lf 10067050518) (lf 136904835899561) (lf 136904835899561)) (lf 3350935)) (node (node (lf 15503515811) (lf 1144046255204073502) (lf 15503515811) (lf 15503515811)) (node (lf 8412634141899923931268) (lf 124807186710560) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175194319) (lf 101166210285606) (lf 16175194319) (lf 16175194319)) (lf 3252619))) (node (node (node (lf 7379454317793767374980) (lf 1089620) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155307) (lf 113262180548666) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396716465226540187664) (lf 666610816082149390) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2039929)) (node (node (lf 12013707411) (lf 125351036698652) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 139652607492186) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1876069) (lf 1044916484389994516) (lf 1876069) (lf 1876069)) (lf 3211535)) (node (node (lf 33537319477261) (lf 1117018059967332380) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504349) (lf 124803965255692) (lf 33539064504349) (lf 33539064504349)) (node (lf 811083) (lf 8560181047596826542106) (lf 811083) (lf 811083)) (lf 3244369)) (node (node (lf 12416524455) (lf 138550008840236) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489772093574) (lf 91266109538342) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175194289) (lf 104466221613116) (lf 16175194289) (lf 16175194289)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 138547391594524) (lf 1138821) (lf 1138821)) (node (lf 11745452195) (lf 119858445107246) (lf 11745452195) (lf 11745452195)) (node (lf 5167996939) (lf 1044959921408114758) (lf 5167996939) (lf 5167996939)) (lf 2007219)) (node (node (lf 81000833945388945089052676) (lf 16644104312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695688749) (lf 9371927876426256826426) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106488855) (lf 792711602964267022) (lf 48934106488855) (lf 48934106488855)) (lf 2056379)) (node (node (lf 1237015) (lf 1080966172666970140) (lf 1237015) (lf 1237015)) (node (lf 16577405079) (lf 1135019264605585484) (lf 16577405079) (lf 16577405079)) (node (lf 108203214782563847118798918) (lf 6936669408524805292054) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195173)) (node (node (lf 10625473221738958618640) (lf 12482723870) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823216705567) (lf 1022413882368851988) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389501029) (lf 101160975794208) (lf 8389501029) (lf 8389501029)) (lf 3318163))) (node (node (node (lf 565253) (lf 1135001673023848492) (lf 565253) (lf 565253)) (node (lf 103915460059301) (lf 9298140893534214635566) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162573) (lf 82472767504396) (lf 59928820162573) (lf 59928820162573)) (lf 8389566565)) (node (node (lf 783705509597364358) (lf 1135020364721520718) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1080961228892078224) (lf 117661569302606) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12691900403601495359512) (lf 101164599672846) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2089207)) (node (node (lf 3825475609) (lf 1026932871938015260) (lf 3825475609) (lf 3825475609)) (node (lf 1405189058262794264) (lf 9372026966613175435342) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66528037642341) (lf 828744800177422358) (lf 66528037642341) (lf 66528037642341)) (lf 3309875)) (node (node (lf 125905692565667) (lf 1026933971449659422) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 1022408385213284378) (lf 1613893) (lf 1613893)) (node (lf 7584211047) (lf 127550328864800) (lf 7584211047) (lf 7584211047)) (lf 3285391))) (node (node (node (lf 79791760605869320014184452) (lf 1144013269854748679) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709974640019669132) (lf 138550545711156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920481182758551566) (lf 9395896332) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 8121147479)) (node (node (lf 9731956877) (lf 1117012563281772634) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286643) (lf 119861129461846) (lf 33538930286643) (lf 33538930286643)) (node (lf 2089175) (lf 7010438369321756573716) (lf 2089175) (lf 2089175)) (lf 3449251)) (node (node (lf 119859250946194) (lf 1026938369496236060) (lf 119859250946194) (lf 119859250946194)) (node (lf 105016045559979) (lf 1144050653250650196) (lf 105016045559979) (lf 105016045559979)) (node (lf 9150666052579048063144) (lf 855768595756744730) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211591)) (node (node (lf 2751782949) (lf 9371756731943835041836) (lf 2751782949) (lf 2751782949)) (node (lf 47834058006599) (lf 1859616) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911023) (lf 7010591507102250238000) (lf 16040911023) (lf 16040911023)) (lf 3449251))) (node (node (node (lf 1812062219) (lf 14362386518) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221927) (lf 125356808634426) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107603027) (lf 6124994650483552600078) (lf 6107603027) (lf 6107603027)) (lf 13872496543863466164312)) (node (node (lf 14161207443) (lf 1144008871808172060) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 138553766936676) (lf 103916265447589) (lf 103916265447589)) (node (lf 107598678076773038304280612) (lf 96766955749396) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293461)) (node (node (lf 18144022454295) (lf 1117019159478976540) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570860061) (lf 16845471756) (lf 68723570860061) (lf 68723570860061)) (node (lf 1958125) (lf 127553684439066) (lf 1958125) (lf 1958125)) (lf 3424597)) (node (node (lf 15637749925) (lf 8412679162496524402732) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 1044959919931719728) (lf 5436416071) (lf 5436416071)) (node (lf 1085498367919587504) (lf 127555966140476) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 1089566) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 136351119769646) (lf 12550758539) (lf 12550758539)) (node (lf 14698520779) (lf 1859672) (lf 14698520779) (lf 14698520779)) (lf 2023603)) (node (node (lf 774698310208405636) (lf 16912539772) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695672337) (lf 9372026955618059157562) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104419007622332438) (lf 78070694543374) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1711436586065756220)) (node (node (lf 10256777027746147745798) (lf 688156) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577454231) (lf 9371927886321861476428) (lf 16577454231) (lf 16577454231)) (node (lf 135805324288199) (lf 792716001010778134) (lf 135805324288199) (lf 135805324288199)) (lf 3195179)) (node (node (lf 2885984291) (lf 688158) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866543) (lf 81370504888340) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389500973) (lf 103359999082528) (lf 8389500973) (lf 8389500973)) (lf 3424613))) (node (node (node (lf 1613957) (lf 95666437783598) (lf 1613957) (lf 1613957)) (node (lf 97318390243469) (lf 102266661453876) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124496039062568972) (lf 76971182915596) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7852564533)) (node (node (lf 927837190347636870) (lf 138546787287045) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3959840787) (lf 131955220676686) (lf 3959840787) (lf 3959840787)) (node (lf 1558312547387064346) (lf 103363622961166) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 2089151)) (node (node (lf 12416393367) (lf 113255335444508) (lf 12416393367) (lf 12416393367)) (node (lf 16711622825) (lf 1080981565829988436) (lf 16711622825) (lf 16711622825)) (node (lf 66527500738601) (lf 846759199223808022) (lf 66527500738601) (lf 66527500738601)) (lf 3277113)) (node (node (lf 8412490009117514285188) (lf 139646433132574) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55530505183301) (lf 10335576090) (lf 55530505183301) (lf 55530505183301)) (node (lf 8523735143) (lf 96768029491236) (lf 8523735143) (lf 8523735143)) (lf 3457393))) (node (node (node (lf 1384581) (lf 102263507550266) (lf 1384581) (lf 1384581)) (node (lf 26941189349391) (lf 8043708256622689763380) (lf 26941189349391) (lf 26941189349391)) (node (lf 16040714439) (lf 5682263785514463297550) (lf 16040714439) (lf 16040714439)) (lf 16712130791)) (node (node (lf 1543675923) (lf 1135032459349426276) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 136353804124246) (lf 29140480991253) (lf 29140480991253)) (node (lf 17114521807) (lf 693635708623208468) (lf 17114521807) (lf 17114521807)) (lf 3211529)) (node (node (lf 18143888236565) (lf 1135024762163740700) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 8855473100950141190230) (lf 105015911276699) (lf 105015911276699)) (node (lf 9150666052578913616040) (lf 7010591495007622332442) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375437)) (node (node (lf 3288670245) (lf 112161729380396) (lf 3288670245) (lf 3288670245)) (node (lf 98531217785703672605851654) (lf 1022418281489170468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 104465416306736) (lf 1974385) (lf 1974385)) (lf 3375485))) (node (node (node (lf 13624254603) (lf 15301640197) (lf 13624254603) (lf 13624254603)) (node (lf 105015105904783) (lf 138550948364346) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134419) (lf 7010438366023221690382) (lf 14430134419) (lf 14430134419)) (lf 16712130745)) (node (node (lf 1220629) (lf 837768490630152220) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 138553901154406) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705812644037) (lf 7305766418486741418004) (lf 134705812644037) (lf 134705812644037)) (lf 3293463)) (node (node (lf 34636831121431) (lf 1144046255204073500) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723570745373) (lf 1022401787338113038) (lf 68723570745373) (lf 68723570745373)) (node (lf 1958115) (lf 11140382752) (lf 1958115) (lf 1958115)) (lf 3408215)) (node (node (lf 1400875) (lf 9372080991117006307372) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 15235219512) (lf 5973286981) (lf 5973286981)) (node (lf 958515) (lf 1044942872669454404) (lf 958515) (lf 958515)) (lf 98964972404764)))) (node (node (node (node (lf 1597579) (lf 810742499852582956) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 9371864819434403758126) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 6493893502061884063756) (lf 13893197963) (lf 13893197963)) (lf 1859763)) (node (node (lf 918828891648401540) (lf 17046757502) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11216124826914660876304) (lf 117661435084876) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430036119) (lf 7305658328797149446158) (lf 14430036119) (lf 14430036119)) (lf 16980484285)) (node (node (lf 1253401) (lf 15435874332) (lf 1253401) (lf 1253401)) (node (lf 1107989974287270038) (lf 8855473095452583051340) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076870068535266394278) (lf 82468741054486) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522861)) (node (node (lf 11476983971) (lf 15435874334) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 1044959918052671508) (lf 5033746499) (lf 5033746499)) (node (lf 16175177901) (lf 12751192096) (lf 16175177901) (lf 16175177901)) (lf 3408231))) (node (node (node (lf 581639) (lf 927840488210939956) (lf 581639) (lf 581639)) (node (lf 103915460010125) (lf 113261777895476) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062962225558880396) (lf 91268860657676) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16712114357)) (node (node (lf 3288473615) (lf 1026938371710943318) (lf 3288473615) (lf 3288473615)) (node (lf 12148170915) (lf 14362001492) (lf 12148170915) (lf 12148170915)) (node (lf 14698569931) (lf 108861181181966) (lf 14698569931) (lf 14698569931)) (lf 2089201)) (node (node (lf 50029859676187) (lf 1135020364117164060) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064487963) (lf 1080989262411497556) (lf 33539064487963) (lf 33539064487963)) (node (lf 108807751488355205353373736) (lf 8560145016600784257046) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440955)) (node (node (lf 10847144904496058220550) (lf 1135024762163740702) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681115941660810297348) (lf 124805575901216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523735087) (lf 127554355527716) (lf 8523735087) (lf 8523735087)) (lf 3391859))) (node (node (node (lf 1646737) (lf 13825064965) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 9298239976024551850036) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434573) (lf 7010429358823966933006) (lf 62127843434573) (lf 62127843434573)) (lf 2089207)) (node (node (lf 3422740499) (lf 1144040757645852679) (lf 3422740499) (lf 3422740499)) (node (lf 33538661720085) (lf 126458467762266) (lf 33538661720085) (lf 33538661720085)) (node (lf 1876195) (lf 891794094777696276) (lf 1876195) (lf 1876195)) (lf 3326217)) (node (node (lf 33537051025429) (lf 1135026961187029020) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224218816401005428890) (lf 9150621008329054142554) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 892971) (lf 104463939911706) (lf 892971) (lf 892971)) (lf 3440975)) (node (node (lf 7046832169) (lf 125355869110316) (lf 7046832169) (lf 7046832169)) (node (lf 127008023109831) (lf 124805576261668) (lf 127008023109831) (lf 127008023109831)) (node (lf 13577312605488510992464) (lf 104465953177656) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3473789))) (node (node (node (lf 11476885643) (lf 15436144742) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 8412643141396086767674) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972369477) (lf 8559964868217642598414) (lf 48933972369477) (lf 48933972369477)) (lf 1121531563521933496)) (node (node (lf 46732801187861) (lf 963869282075574300) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 139654083887216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705543946405) (lf 108861583835156) (lf 134705543946405) (lf 134705543946405)) (lf 3522845)) (node (node (lf 34636696870927) (lf 11543085086) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100905971885) (lf 78071970005006) (lf 139100905971885) (lf 139100905971885)) (node (lf 1859755) (lf 855780690384781344) (lf 1859755) (lf 1859755)) (lf 3227993)) (node (node (lf 3154468875) (lf 9297969756748374245422) (lf 3154468875) (lf 3154468875)) (node (lf 7047159881) (lf 12617277500) (lf 7047159881) (lf 7047159881)) (node (lf 811091) (lf 13288210502) (lf 811091) (lf 811091)) (lf 229383))))) (node (node (node (node (node (lf 548883) (lf 136347495137285) (lf 548883) (lf 548883)) (node (lf 11611234467) (lf 113261375242286) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 15235317828) (lf 5302231115) (lf 5302231115)) (node (lf 2056437) (lf 127550328864848) (lf 2056437) (lf 2056437))) (node (node (lf 42333143965709) (lf 16643981317) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959233624260750) (lf 9298122885732774887482) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308434414017740820) (lf 7010456380421731205134) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2072827)) (node (node (lf 810731505810817156) (lf 12482723868) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819308695) (lf 9371873843126332932172) (lf 12819308695) (lf 12819308695)) (node (lf 9003074083391570215076) (lf 693636808134836246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277089)) (node (node (lf 18144022470681) (lf 12080021534) (lf 18144022470681) (lf 18144022470681)) (node (lf 1564735) (lf 124804502126612) (lf 1564735) (lf 1564735)) (node (lf 8389533805) (lf 846777889042399264) (lf 8389533805) (lf 8389533805)) (lf 3473755))) (node (node (node (lf 106501) (lf 1026915281966759980) (lf 106501) (lf 106501)) (node (lf 90673421238059478307602444) (lf 1135002771931168814) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388921869) (lf 7231790286609372577804) (lf 44535388921869) (lf 44535388921869)) (lf 8121131109)) (node (node (lf 81605370723237347941498886) (lf 963883578881130574) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1080961229026328744) (lf 138552156323916) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 66526426865737) (lf 96766553096206) (lf 66526426865737) (lf 66526426865737)) (lf 1720444884832141374)) (node (node (lf 2214797333) (lf 927853678659469340) (lf 2214797333) (lf 2214797333)) (node (lf 66524279119913) (lf 9298140911126400680014) (lf 66524279119913) (lf 66524279119913)) (node (lf 66527500755045) (lf 96767089967126) (lf 66527500755045) (lf 66527500755045)) (lf 3309873)) (node (node (lf 55528894341157) (lf 927853678659469342) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 1044959918186889238) (lf 14161600707) (lf 14161600707)) (node (lf 16980484269) (lf 655392) (lf 16980484269) (lf 16980484269)) (lf 3359083))) (node (node (node (lf 335889) (lf 1080962875541815348) (lf 335889) (lf 335889)) (node (lf 8707709976289488486564) (lf 126455917625396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 104463000387596) (lf 44535523106831) (lf 44535523106831)) (lf 2023543)) (node (node (lf 3288604689) (lf 1026940570734198874) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 16643981396) (lf 12550824099) (lf 12550824099)) (node (lf 1794255) (lf 5682272796012252938260) (lf 1794255) (lf 1794255)) (lf 3162371)) (node (node (lf 120409073868939) (lf 131948912214044) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178115550791936065562) (lf 1144040757645852756) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136905372803273) (lf 792718200034033690) (lf 136905372803273) (lf 136905372803273)) (lf 3547567)) (node (node (lf 15503581351) (lf 1144052852273938462) (lf 15503581351) (lf 15503581351)) (node (lf 1026930679425286276) (lf 124807723647008) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194287) (lf 8560118003799113007142) (lf 16175194287) (lf 16175194287)) (lf 3375481))) (node (node (node (lf 1138699) (lf 688135) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 12482936890) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716465226405969936) (lf 81373390077966) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 66528440295513)) (node (node (lf 14161191059) (lf 139646432690204) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 126459138850916) (lf 101716973740197) (lf 101716973740197)) (node (lf 59930430971941) (lf 6789140490831622602772) (lf 59930430971941) (lf 59930430971941)) (lf 3244303)) (node (node (lf 33537050976269) (lf 1135032458745249820) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860085) (lf 1022420478901846028) (lf 68723570860085) (lf 68723570860085)) (node (lf 811051) (lf 10335420442) (lf 811051) (lf 811051)) (lf 3293521)) (node (node (lf 15637749927) (lf 139649520484396) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489704943750) (lf 15235072038) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177961) (lf 107764756545596) (lf 16175177961) (lf 16175177961)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 139646432673799) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 125356003328046) (lf 12550791339) (lf 12550791339)) (node (lf 6107553867) (lf 15234433104) (lf 6107553867) (lf 6107553867)) (lf 2056439)) (node (node (lf 81000834017446539126980612) (lf 16912449541) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688745) (lf 8486529196882861523002) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104419557713788998) (lf 828740400520101902) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2072701)) (node (node (lf 47830836371475) (lf 1144016568389681180) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819259543) (lf 1144026463994544204) (lf 12819259543) (lf 12819259543)) (node (lf 108203214782563847118798886) (lf 7010456384819777716246) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309861)) (node (node (lf 1297054836638023696) (lf 1144016568389681182) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 69823216607263) (lf 1022418280415428628) (lf 69823216607263) (lf 69823216607263)) (node (lf 7315693645) (lf 12348489760) (lf 7315693645) (lf 7315693645)) (lf 3514795))) (node (node (node (lf 1155205) (lf 11677319173) (lf 1155205) (lf 1155205)) (node (lf 95119232770189) (lf 9371927869829187059758) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386436) (lf 84671790792716) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8389566549)) (node (node (lf 927820697673220230) (lf 117656804573268) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466419) (lf 119860592590926) (lf 1466419) (lf 1466419)) (node (lf 12691900403601361141784) (lf 7010609502809062080526) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 17114783935)) (node (node (lf 5972959257) (lf 1080976068271767580) (lf 5972959257) (lf 5972959257)) (node (lf 12416622761) (lf 9372081009808703979598) (lf 12416622761) (lf 12416622761)) (node (lf 62129454227529) (lf 828744800714293270) (lf 62129454227529) (lf 62129454227529)) (lf 3375413)) (node (node (lf 125905692598437) (lf 1144027563506122782) (lf 125905692598437) (lf 125905692598437)) (node (lf 55530505150531) (lf 1022418280818081818) (lf 55530505150531) (lf 55530505150531)) (node (lf 8523751535) (lf 15570108448) (lf 8523751535) (lf 8523751535)) (lf 3375473))) (node (node (node (lf 1187975) (lf 12482723845) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488437388) (lf 139650057355316) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920480632667160590) (lf 9395961868) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8523800679)) (node (node (lf 11879456911) (lf 1135026961791287386) (lf 11879456911) (lf 11879456911)) (node (lf 31339638579237) (lf 125358687682646) (lf 31339638579237) (lf 31339638579237)) (node (lf 2089167) (lf 675621313334919188) (lf 2089167) (lf 2089167)) (lf 3514795)) (node (node (lf 119859250946186) (lf 1035945568885194780) (lf 119859250946186) (lf 119859250946186)) (node (lf 105016045559963) (lf 8412697199984778100822) (lf 105016045559963) (lf 105016045559963)) (node (lf 8855486620552901755048) (lf 10335027226) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227975)) (node (node (lf 3288670247) (lf 102266124582956) (lf 3288670247) (lf 3288670247)) (node (lf 47834057990211) (lf 2056224) (lf 47834057990211) (lf 47834057990211)) (node (lf 17114718383) (lf 101166881374256) (lf 17114718383) (lf 17114718383)) (lf 3473785))) (node (node (node (lf 9597722763) (lf 14362402902) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155279) (lf 126456320278586) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 6493929531958414721038) (lf 6107619411) (lf 6107619411)) (lf 13872496543863466164280)) (node (node (lf 12013756563) (lf 11677319196) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447573) (lf 139653278580836) (lf 103916265447573) (lf 103916265447573)) (node (lf 107598678076771388835266596) (lf 828743701202665492) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162391)) (node (node (lf 18144022454287) (lf 1135033558256893980) (lf 18144022454287) (lf 18144022454287)) (node (lf 33538661785629) (lf 1044959917515800588) (lf 33538661785629) (lf 33538661785629)) (node (lf 1941731) (lf 11006148640) (lf 1941731) (lf 1941731)) (lf 3490133)) (node (node (lf 12416589993) (lf 8855401020266358947884) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 1022420481854636088) (lf 5973286983) (lf 5973286983)) (node (lf 974965) (lf 12751339582) (lf 974965) (lf 974965)) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 245767) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 138550143057966) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 127558583386200) (lf 13758980235) (lf 13758980235)) (lf 2056419)) (node (node (lf 918813498284261508) (lf 17046683653) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215841098488869093392) (lf 9372080998813587701818) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134471) (lf 78071231414286) (lf 14430134471) (lf 14430134471)) (lf 1711436586065690684)) (node (node (lf 14429659287) (lf 14362001436) (lf 14429659287) (lf 14429659287)) (node (lf 16577257623) (lf 8486529206778466173004) (lf 16577257623) (lf 16577257623)) (node (lf 128108608413863) (lf 828744798566613014) (lf 128108608413863) (lf 128108608413863)) (lf 3375405)) (node (node (lf 3422855203) (lf 14362001438) (lf 3422855203) (lf 3422855203)) (node (lf 17114325167) (lf 124804502519828) (lf 17114325167) (lf 17114325167)) (node (lf 7315497005) (lf 12616957984) (lf 7315497005) (lf 7315497005)) (lf 3457381))) (node (node (node (lf 122887) (lf 837768495663366196) (lf 122887) (lf 122887)) (node (lf 103915728511117) (lf 8855274923874838855732) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531337228) (lf 9395503116) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 7852433461)) (node (node (lf 1187857) (lf 138547391594580) (lf 1187857) (lf 1187857)) (node (lf 11289668610479358230546) (lf 136353267253326) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1558312547386998810) (lf 855761999895183374) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 2089213)) (node (node (lf 12416393365) (lf 981897974504865820) (lf 12416393365) (lf 12416393365)) (node (lf 16711622809) (lf 1135024762163740756) (lf 16711622809) (lf 16711622809)) (node (lf 66528037642313) (lf 103364159832086) (lf 66528037642313) (lf 66528037642313)) (lf 3309881)) (node (node (lf 8412526037914533249156) (lf 981902372551442462) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042054213) (lf 15234973722) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449927759) (lf 101166076067876) (lf 7449927759) (lf 7449927759)) (lf 3482023))) (node (node (node (lf 1646725) (lf 1026922978548154426) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 1116991671688134708) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893165199) (lf 666610812324053006) (lf 13893165199) (lf 13893165199)) (lf 16712130775)) (node (node (lf 1812111379) (lf 1080990363332509798) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286629) (lf 138552827412566) (lf 33538930286629) (lf 33538930286629)) (node (lf 139652608213198) (lf 84672327663636) (lf 139652608213198) (lf 139652608213198)) (lf 3227913)) (node (node (lf 18143888236557) (lf 1144031961552699420) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 9150621006130030886998) (lf 105015911211163) (lf 105015911211163)) (node (lf 909421) (lf 101165404979226) (lf 909421) (lf 909421)) (lf 3440973)) (node (node (lf 3825541157) (lf 11543412780) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821735768226848774) (lf 1022420480512458788) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856913489) (lf 107763951239216) (lf 62129856913489) (lf 62129856913489)) (lf 3391869))) (node (node (node (lf 10403045515) (lf 15301910628) (lf 10403045515) (lf 10403045515)) (node (lf 105015105872015) (lf 139650460008506) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569923) (lf 7305586271203111387150) (lf 14698569923) (lf 14698569923)) (lf 16712114409)) (node (node (lf 29139004465171) (lf 12080021532) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996881045) (lf 139653412798566) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705812644005) (lf 104463537258516) (lf 134705812644005) (lf 134705812644005)) (lf 3326231)) (node (node (lf 34636831121423) (lf 1135043453861691420) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399665325) (lf 124804099473422) (lf 103916399665325) (lf 103916399665325)) (node (lf 1958091) (lf 1044926379994693664) (lf 1958091) (lf 1958091)) (lf 3424599)) (node (node (lf 3154485291) (lf 98967723868206) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 1044959920468590648) (lf 7047028805) (lf 7047028805)) (node (lf 974947) (lf 13154058308) (lf 974947) (lf 974947)) (lf 98965106622492)))) (node (node (node (node (lf 1335443) (lf 11543085061) (lf 1335443) (lf 1335443)) (node (lf 90671650296583557193433100) (lf 8043708253324154880046) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698504387) (lf 7010402336126691033100) (lf 14698504387) (lf 14698504387)) (lf 1728691)) (node (node (lf 1171471) (lf 963882479503720524) (lf 1171471) (lf 1171471)) (node (lf 132503030849709) (lf 119860458373196) (lf 132503030849709) (lf 132503030849709)) (node (lf 16577650839) (lf 747675608838094862) (lf 16577650839) (lf 16577650839)) (lf 1139548161054703804)) (node (node (lf 1677910037) (lf 16107044892) (lf 1677910037) (lf 1677910037)) (node (lf 1107986675349635222) (lf 9150621000632472748108) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076843046387410583718) (lf 82469277925398) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408175)) (node (node (lf 8338730055520019054755) (lf 16107044894) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5570617411) (lf 1022401787874983958) (lf 5570617411) (lf 5570617411)) (node (lf 16980484325) (lf 1044939574134423584) (lf 16980484325) (lf 16980484325)) (lf 3424615))) (node (node (node (lf 1171591) (lf 98964972666932) (lf 1171591) (lf 1171591)) (node (lf 130304812884133) (lf 12080283700) (lf 130304812884133) (lf 130304812884133)) (node (lf 129756131049612) (lf 792710505600253964) (lf 129756131049612) (lf 129756131049612)) (lf 16980549861)) (node (node (lf 5435957263) (lf 1026938371845161046) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 14630469716) (lf 12148170899) (lf 12148170899)) (node (lf 14698569883) (lf 78071231807502) (lf 14698569883) (lf 14698569883)) (lf 2072825)) (node (node (lf 50031738724379) (lf 1144027563506122780) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576115755) (lf 1117018059967332436) (lf 34638576115755) (lf 34638576115755)) (node (lf 132506789404901) (lf 108861718052886) (lf 132506789404901) (lf 132506789404901)) (lf 3473723)) (node (node (lf 11342766243) (lf 1144031961552699422) (lf 11342766243) (lf 11342766243)) (node (lf 125907840311491) (lf 124805710135328) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449731119) (lf 6789194543922755797030) (lf 7449731119) (lf 7449731119)) (lf 3424627))) (node (node (node (lf 1384601) (lf 13825515598) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 9372062981116543303732) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434513) (lf 7231790287708884205582) (lf 62127843434513) (lf 62127843434513)) (lf 16577781975)) (node (node (lf 3422773267) (lf 1135039056419192944) (lf 3422773267) (lf 3422773267)) (node (lf 93091568025198314593337380) (lf 131956025983066) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1892579) (lf 81369229426708) (lf 1892579) (lf 1892579)) (lf 3195149)) (node (node (lf 33537051025421) (lf 1144034160575987740) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227823600260169882) (lf 9298194960918998990938) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 909411) (lf 8560145018799807512602) (lf 909411) (lf 909411)) (lf 3457359)) (node (node (lf 7046897705) (lf 126455380754476) (lf 7046897705) (lf 7046897705)) (node (lf 7896134315035445444742) (lf 124805576327204) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13577312605488510992432) (lf 107764488110136) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3506557))) (node (node (node (lf 13624369291) (lf 16107044869) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 9371873833230728282170) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 693632410088325134) (lf 48933972254741) (lf 48933972254741)) (lf 1024123)) (node (node (lf 83417800140907063963435012) (lf 981883680853491740) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 138555109113976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003074085041039229124) (lf 8560181044298291658772) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490079)) (node (node (lf 34636696838159) (lf 1144008871808172062) (lf 34636696838159) (lf 34636696838159)) (node (lf 103916332548268) (lf 15234875406) (lf 103916332548268) (lf 103916332548268)) (node (lf 1663147) (lf 96762392346656) (lf 1663147) (lf 1663147)) (lf 3277145)) (node (node (lf 3959775267) (lf 9371756733043346669614) (lf 3959775267) (lf 3959775267)) (node (lf 13490512069) (lf 15235252284) (lf 13490512069) (lf 13490512069)) (node (lf 811059) (lf 1044943972181082182) (lf 811059) (lf 811059)) (lf 8926167068))))) (node (node (node (node (node (lf 548899) (lf 136348368306204) (lf 548899) (lf 548899)) (node (lf 12550774955) (lf 11677630510) (lf 12550774955) (lf 12550774955)) (node (lf 5167996995) (lf 1044959921273897028) (lf 5167996995) (lf 5167996995)) (lf 2007267)) (node (node (lf 42334217805837) (lf 16644087928) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 8412697184591615311930) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486509076) (lf 84671925010446) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2089211)) (node (node (lf 98966046916740) (lf 102260219002908) (lf 98966046916740) (lf 98966046916740)) (node (lf 16577454265) (lf 963882476215369804) (lf 16577454265) (lf 16577454265)) (node (lf 1892455) (lf 6493947550754970746902) (lf 1892455) (lf 1892455)) (lf 3326241)) (node (node (lf 18144022470673) (lf 927840484519739422) (lf 18144022470673) (lf 18144022470673)) (node (lf 34638576082975) (lf 1022407285298987028) (lf 34638576082975) (lf 34638576082975)) (node (lf 7584194637) (lf 855785088431357984) (lf 7584194637) (lf 7584194637)) (lf 3490139))) (node (node (node (lf 172037) (lf 1035922481221517356) (lf 172037) (lf 172037)) (node (lf 103915728511147) (lf 9150548926545760272430) (lf 103915728511147) (lf 103915728511147)) (node (lf 42336231399437) (lf 81373255860236) (lf 42336231399437) (lf 42336231399437)) (lf 8121131093)) (node (node (lf 113811198713999) (lf 1026933973664432206) (lf 113811198713999) (lf 113811198713999)) (node (lf 1080961229026328720) (lf 139651667968076) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426865689) (lf 6936804512115580141582) (lf 66526426865689) (lf 66526426865689)) (lf 1720444884832075838)) (node (node (lf 3825410069) (lf 112155823800348) (lf 3825410069) (lf 3825410069)) (node (lf 66524279119897) (lf 9371927887421373104206) (lf 66524279119897) (lf 66524279119897)) (node (lf 57731273498665) (lf 6936804516513626652694) (lf 57731273498665) (lf 57731273498665)) (lf 3195187)) (node (node (lf 88253503491431971867082756) (lf 963882476215304222) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 124804904779802) (lf 14161633475) (lf 14161633475)) (node (lf 15906480301) (lf 127550328799264) (lf 15906480301) (lf 15906480301)) (lf 3391851))) (node (node (node (lf 335897) (lf 1116991672560844852) (lf 335897) (lf 335897)) (node (lf 8707655931444491223180) (lf 131953475846196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920481182758551622) (lf 107761535320076) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 8523817079)) (node (node (lf 5436088337) (lf 1035947769988956250) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 16912449620) (lf 12550824083) (lf 12550824083)) (node (lf 2089179) (lf 675621310113693716) (lf 2089179) (lf 2089179)) (lf 3293443)) (node (node (lf 102264984453258) (lf 138546787287068) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124557991190806554) (lf 1117024657037197396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136905372803241) (lf 828746997589868570) (lf 136905372803241) (lf 136905372803241)) (lf 3195205)) (node (node (lf 8486285992611741450374) (lf 95669054717996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026932878448541828) (lf 15234367520) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17114718439) (lf 103365233573926) (lf 17114718439) (lf 17114718439)) (lf 3408249))) (node (node (node (lf 1812045835) (lf 1106004) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155303) (lf 117660227125306) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 5682272792713718054926) (lf 1728595) (lf 1728595)) (lf 66528440164409)) (node (node (lf 10403111059) (lf 11543085084) (lf 10403111059) (lf 10403111059)) (node (lf 103915996995733) (lf 131956697071716) (lf 103915996995733) (lf 103915996995733)) (node (lf 57731139018789) (lf 7231862348601457147924) (lf 57731139018789) (lf 57731139018789)) (lf 3326223)) (node (node (lf 10478020867438799962124) (lf 1144039658134208540) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 33539064438813) (lf 855760901658624012) (lf 33539064438813) (lf 33539064438813)) (node (lf 614443) (lf 1044919782925271066) (lf 614443) (lf 614443)) (lf 3342673)) (node (node (lf 11879653541) (lf 9371873825534146887724) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 1044959919260631078) (lf 1646665) (lf 1646665)) (node (lf 16175177905) (lf 12617121852) (lf 16175177905) (lf 16175177905)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 98964972404766) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 126455514972206) (lf 11745452171) (lf 11745452171)) (node (lf 13893214411) (lf 1859664) (lf 13893214411) (lf 13893214411)) (lf 2023651)) (node (node (lf 112711552835723) (lf 16912523388) (lf 112711552835723) (lf 112711552835723)) (node (lf 62125695688721) (lf 8855464078357723643962) (lf 62125695688721) (lf 62125695688721)) (node (lf 12618104419557713788950) (lf 846754799298019342) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1711436586065756268)) (node (node (lf 10256524826167014998022) (lf 13690830876) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819161239) (lf 9371909871923351961676) (lf 12819161239) (lf 12819161239)) (node (lf 108203214782563297027211302) (lf 84672461881366) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162407)) (node (node (lf 1297054836503805968) (lf 13690830878) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12819325103) (lf 1022420479438716948) (lf 12819325103) (lf 12819325103)) (node (lf 7315693613) (lf 855787287454646304) (lf 7315693613) (lf 7315693613)) (lf 3375461))) (node (node (node (lf 1220741) (lf 11678031918) (lf 1220741) (lf 1220741)) (node (lf 103915460059277) (lf 9372062977818008420398) (lf 103915460059277) (lf 103915460059277)) (node (lf 12248998395249496195084) (lf 792710503452639244) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 8389566517)) (node (node (lf 7600842263877932630150) (lf 125353251864660) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959857203) (lf 125358150811726) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 846754800640425998) (lf 1794139) (lf 1794139)) (lf 2089199)) (node (node (lf 5973155865) (lf 1135019264605519900) (lf 5973155865) (lf 5973155865)) (node (lf 12416622745) (lf 981902372551442516) (lf 12416622745) (lf 12416622745)) (node (lf 62129454227497) (lf 7010609507207108591638) (lf 62129454227497) (lf 62129454227497)) (lf 3424565)) (node (node (lf 125906229502117) (lf 126450682986526) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042021443) (lf 1022420479841370138) (lf 55531042021443) (lf 55531042021443)) (node (lf 7584211023) (lf 6936768495413189017636) (lf 7584211023) (lf 7584211023)) (lf 3408241))) (node (node (node (lf 1187973) (lf 12483338298) (lf 1187973) (lf 1187973)) (node (lf 1433647) (lf 8486421107193269551156) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 127552744914956) (lf 13893198023) (lf 13893198023)) (lf 8523800663)) (node (node (lf 11879456909) (lf 1035953267547095140) (lf 11879456909) (lf 11879456909)) (node (lf 31339638579221) (lf 126458199326806) (lf 31339638579221) (lf 31339638579221)) (node (lf 17114554583) (lf 675621313871790100) (lf 17114554583) (lf 17114554583)) (lf 3383707)) (node (node (lf 981886983751221386) (lf 1080981565829988380) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399648923) (lf 8486529212276024311894) (lf 103916399648923) (lf 103916399648923)) (node (lf 9150634525732254580904) (lf 90170288537626) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260743)) (node (node (lf 3825541159) (lf 8412553061706957799468) (lf 3825541159) (lf 3825541159)) (node (lf 56630687948871) (lf 127558583386144) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040714415) (lf 8560118009296671146032) (lf 16040714415) (lf 16040714415)) (lf 3187075))) (node (node (node (lf 10403029131) (lf 14630469637) (lf 10403029131) (lf 10403029131)) (node (lf 131404458762415) (lf 131953878499386) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698602707) (lf 6789077437138304417806) (lf 14698602707) (lf 14698602707)) (lf 13872496543863466033208)) (node (node (lf 14161240211) (lf 1026916379263352860) (lf 14161240211) (lf 14161240211)) (node (lf 134702859493557) (lf 131956831289446) (lf 134702859493557) (lf 134702859493557)) (node (lf 130307766132933) (lf 101165002326036) (lf 130307766132933) (lf 130307766132933)) (lf 3227927)) (node (node (lf 34636831121435) (lf 1117024657037197340) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570810925) (lf 666610816820346894) (lf 68723570810925) (lf 68723570810925)) (node (lf 1941707) (lf 828753594659684384) (lf 1941707) (lf 1941707)) (lf 3539285)) (node (node (lf 15637815465) (lf 8412697176895033917484) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 101161714188344) (lf 7047028807) (lf 7047028807)) (node (lf 958563) (lf 127556100358206) (lf 958563) (lf 958563)) (lf 1105925)))) (node (node (node (node (lf 1204363) (lf 1105950) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 139649654702126) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198019) (lf 15571116136) (lf 13893198019) (lf 13893198019)) (lf 2056371)) (node (node (lf 7527046280383705464964) (lf 17046741118) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795126824) (lf 113263388508236) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430134423) (lf 9529720846) (lf 14430134423) (lf 14430134423)) (lf 14020088513050675347516)) (node (node (lf 14429642899) (lf 14630469660) (lf 14429642899) (lf 14429642899)) (node (lf 855785096216887446) (lf 8855464088253328293964) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 131407143297191) (lf 846759197344530454) (lf 131407143297191) (lf 131407143297191)) (lf 3440941)) (node (node (lf 11208532131) (lf 14630469662) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044462) (lf 124804502585364) (lf 139650796044462) (lf 139650796044462)) (node (lf 16175177957) (lf 1044938474622779424) (lf 16175177957) (lf 16175177957)) (lf 3506533))) (node (node (node (lf 188423) (lf 12080021509) (lf 188423) (lf 188423)) (node (lf 130304812916909) (lf 9371783757939645825076) (lf 130304812916909) (lf 130304812916909)) (node (lf 129756131049668) (lf 6493992581253686394892) (lf 129756131049668) (lf 129756131049668)) (lf 16980582645)) (node (node (lf 1140973581) (lf 138546787287047) (lf 1140973581) (lf 1140973581)) (node (lf 1482931) (lf 138552290541646) (lf 1482931) (lf 1482931)) (node (lf 12765696388194831515674) (lf 104463134605326) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 17114800369)) (node (node (lf 1269787) (lf 1026933971449659420) (lf 1269787) (lf 1269787)) (node (lf 1116994424494424216) (lf 1135026961187029076) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 108807751456828358694338600) (lf 855766397941694486) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359035)) (node (node (lf 1368103) (lf 1026938369496236062) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 16845586458) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927727) (lf 104464611000356) (lf 7449927727) (lf 7449927727)) (lf 3539313))) (node (node (node (lf 1253521) (lf 13690830853) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 1144013269855010868) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040714383) (lf 6493920524759159963662) (lf 16040714383) (lf 16040714383)) (lf 2040055)) (node (node (lf 3422724115) (lf 1135033558861054054) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286613) (lf 139652339056726) (lf 33538930286613) (lf 33538930286613)) (node (lf 827491) (lf 747678904554356756) (lf 827491) (lf 827491)) (lf 3260681)) (node (node (lf 33537319477275) (lf 1026940568519524380) (lf 33537319477275) (lf 33537319477275)) (node (lf 9224227824150620029098) (lf 9298194958719975735382) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 893027) (lf 7010609509406131847194) (lf 893027) (lf 893027)) (lf 3457357)) (node (node (lf 7046766629) (lf 117659287601196) (lf 7046766629) (lf 7046766629)) (node (lf 118211393167559) (lf 1022425978070679588) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129722499121) (lf 11811815472) (lf 62129722499121) (lf 62129722499121)) (lf 3416479))) (node (node (node (lf 11476787339) (lf 15435874309) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746023) (lf 8412634134196832010298) (lf 131404458746023) (lf 131404458746023)) (node (lf 14698569875) (lf 675618014800035854) (lf 14698569875) (lf 14698569875)) (lf 16712114361)) (node (node (lf 29139004497941) (lf 918833285130780700) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 136355548954736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 128108474179749) (lf 107762072190996) (lf 128108474179749) (lf 128108474179749)) (lf 3375389)) (node (node (lf 17044242358287) (lf 1144050653250650140) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021045) (lf 1022407284896333838) (lf 139100906021045) (lf 139100906021045)) (node (lf 1958059) (lf 828759092217905184) (lf 1958059) (lf 1958059)) (lf 3178841)) (node (node (lf 3959791659) (lf 7600869301964008489006) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 124807186874428) (lf 5973352521) (lf 5973352521)) (node (lf 974931) (lf 1044942872669519940) (lf 974931) (lf 974931)) (lf 229381)))) (node (node (node (node (lf 1597587) (lf 11543814188) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 8486430111093989425198) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 639588118269378572) (lf 14698504331) (lf 14698504331)) (lf 9224480056518695862450)) (node (node (lf 43433863667727) (lf 1026932874152804428) (lf 43433863667727) (lf 43433863667727)) (node (lf 132503030833321) (lf 125358016593996) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108003719927611542) (lf 91268994875406) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2089087)) (node (node (lf 2214797335) (lf 16643981340) (lf 2214797335) (lf 2214797335)) (node (lf 1107989974287171734) (lf 9371981929517390020684) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076870067985174806694) (lf 10066591766) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457327)) (node (node (lf 1351717) (lf 16643981342) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 124804636344342) (lf 13356277955) (lf 13356277955)) (node (lf 15906676941) (lf 13153894432) (lf 15906676941) (lf 15906676941)) (lf 3457383))) (node (node (node (lf 1237127) (lf 981883683739484212) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 117659824472116) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 96766418878476) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16980549813)) (node (node (lf 2214731789) (lf 1035945570965700694) (lf 2214731789) (lf 2214731789)) (node (lf 1532083) (lf 15301640276) (lf 1532083) (lf 1532083)) (node (lf 14698504347) (lf 9530114062) (lf 14698504347) (lf 14698504347)) (lf 2072817)) (node (node (lf 50029859659787) (lf 117653516222492) (lf 50029859659787) (lf 50029859659787)) (node (lf 94905178124558541550665770) (lf 1080990361923141716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904835916005) (lf 82469278318614) (lf 136904835916005) (lf 136904835916005)) (lf 3506491)) (node (node (lf 15503532199) (lf 1144034160575987742) (lf 15503532199) (lf 15503532199)) (node (lf 125907840344261) (lf 124806381305888) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175194343) (lf 96768163708966) (lf 16175194343) (lf 16175194343)) (lf 3473779))) (node (node (node (lf 1646745) (lf 13825531982) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 9372080995515052818484) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418129) (lf 7305577264003856629774) (lf 62127843418129) (lf 62127843418129)) (lf 2023655)) (node (node (lf 10134659219) (lf 1135043454465704056) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 136354072559706) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1859779) (lf 81369766297620) (lf 1859779) (lf 1859779)) (lf 3326221)) (node (node (lf 18143888187405) (lf 1035953265466703900) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548349) (lf 9372081016405773746266) (lf 1548349) (lf 1548349)) (node (lf 909387) (lf 107762474844186) (lf 909387) (lf 909387)) (lf 3490127)) (node (node (lf 11342766245) (lf 131952938975276) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 15235055652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13577312605488510795824) (lf 12348751928) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3539325))) (node (node (node (lf 7453250302387237781643) (lf 16107217008) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 1135009369000935482) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308436063486623812) (lf 6493947546356924235790) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1040507)) (node (node (lf 83418980732527781374738436) (lf 1026919677798285340) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819308723) (lf 139654620758136) (lf 12819308723) (lf 12819308723)) (node (lf 9003074085041039229092) (lf 9932767252) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178785)) (node (node (lf 10551816850933027127318) (lf 11677319198) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 138551150198964) (lf 16845488142) (lf 138551150198964) (lf 138551150198964)) (node (lf 9224444023323630321834) (lf 96762929217568) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359067)) (node (node (lf 3959775243) (lf 102266258800686) (lf 3959775243) (lf 3959775243)) (node (lf 15638012103) (lf 16845865020) (lf 15638012103) (lf 15638012103)) (node (lf 679987) (lf 13288276038) (lf 679987) (lf 679987)) (lf 119855693643804))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138546786828293) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 117659421818926) (lf 11611234443) (lf 11611234443)) (node (lf 6107537483) (lf 15235334214) (lf 6107537483) (lf 6107537483)) (lf 2007251)) (node (node (lf 80999653353768227677749252) (lf 16643981319) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189365777) (lf 9298140900131284402234) (lf 26941189365777) (lf 26941189365777)) (node (lf 1761367) (lf 8559982882616152113166) (lf 1761367) (lf 1761367)) (lf 2056411)) (node (node (lf 98966248267908) (lf 1026922976333217820) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416508055) (lf 1117004865827668044) (lf 12416508055) (lf 12416508055)) (node (lf 57731273252903) (lf 6789095455934860443670) (lf 57731273252903) (lf 57731273252903)) (lf 3178789)) (node (node (lf 10625473221738958618640) (lf 1144013269854748702) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823216705583) (lf 1022408384810631188) (lf 69823216705583) (lf 69823216705583)) (node (lf 7584194605) (lf 101160438923296) (lf 7584194605) (lf 7584194605)) (lf 3539291))) (node (node (node (lf 303109) (lf 1116987274514333740) (lf 303109) (lf 303109)) (node (lf 97318390292621) (lf 9371909855430677545006) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 7010438364923710062604) (lf 44535388872717) (lf 44535388872717)) (lf 8121131061)) (node (node (lf 113811198697611) (lf 1035941172919189582) (lf 113811198697611) (lf 113811198697611)) (node (lf 1080961229026295952) (lf 13825114190) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12691760790363645214744) (lf 828740402130911246) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 14093884496544902529086)) (node (node (lf 5972893717) (lf 963882476215304220) (lf 5972893717) (lf 5972893717)) (node (lf 1405154423310975000) (lf 9371981930616901648462) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 66528037642343) (lf 7010591492808599076886) (lf 66528037642343) (lf 66528037642343)) (lf 3227955)) (node (node (lf 99517413499043) (lf 981896874993221662) (lf 99517413499043) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 1022407285701640218) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1957999) (lf 720928) (lf 1957999) (lf 1957999)) (lf 3457387))) (node (node (node (lf 598057) (lf 1144013269854748677) (lf 598057) (lf 598057)) (node (lf 8707709976289488486540) (lf 136351522422836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364581849158054887438) (lf 108861046964236) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 8121147495)) (node (node (lf 5436219409) (lf 1080983766262743130) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 17046683732) (lf 1482805) (lf 1482805)) (node (lf 1761487) (lf 6789077440436839301140) (lf 1761487) (lf 1761487)) (lf 3416479)) (node (node (lf 119857170497674) (lf 139646433132572) (lf 119857170497674) (lf 119857170497674)) (node (lf 105016045559987) (lf 1135039055815114836) (lf 105016045559987) (lf 105016045559987)) (node (lf 9150666052579048063176) (lf 846761396367786010) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342661)) (node (node (lf 1384489) (lf 98967589650476) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 811040) (lf 1630279) (lf 1630279)) (node (lf 16040911055) (lf 104464745218086) (lf 16040911055) (lf 16040911055)) (lf 3424633))) (node (node (node (lf 2885787659) (lf 14362001413) (lf 2885787659) (lf 2885787659)) (node (lf 97318524477583) (lf 119859250413626) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 675618011578810382) (lf 5839167571) (lf 5839167571)) (lf 66527500640313)) (node (node (lf 12013723795) (lf 1026915279751708700) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 136354743648356) (lf 99517816152213) (lf 99517816152213)) (node (lf 107598678076773038304280644) (lf 91269397528596) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195157)) (node (node (lf 10478020865789331144716) (lf 1080990361923141660) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 68723570860077) (lf 15234859020) (lf 68723570860077) (lf 68723570860077)) (node (lf 109412288176133264657432618) (lf 10335485978) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375445)) (node (node (lf 12416524453) (lf 1135001672419541036) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 15235153968) (lf 4899528773) (lf 4899528773)) (node (lf 16175145137) (lf 12617187388) (lf 16175145137) (lf 16175145137)) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 245765) (lf 1597573) (lf 1597573)) (node (lf 12550758563) (lf 131953073193006) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 127558583386192) (lf 13758980291) (lf 13758980291)) (lf 2023635)) (node (node (lf 112711552868493) (lf 16912449543) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695672361) (lf 9298239979323086733370) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511405016791359471638) (lf 855761998686978062) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 14020088513050675347516)) (node (node (lf 84023517438318590189256710) (lf 13825064988) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16577454247) (lf 8486484170782192386124) (lf 16577454247) (lf 16577454247)) (node (lf 131407277777063) (lf 747680004065984534) (lf 131407277777063) (lf 131407277777063)) (lf 3309863)) (node (node (lf 2617548835) (lf 13825064990) (lf 2617548835) (lf 2617548835)) (node (lf 17114325179) (lf 855765299705135124) (lf 17114325179) (lf 17114325179)) (node (lf 8389501005) (lf 103359462211616) (lf 8389501005) (lf 8389501005)) (lf 3391845))) (node (node (node (lf 1351813) (lf 11677319175) (lf 1351813) (lf 1351813)) (node (lf 103915728511141) (lf 9372080992216517935150) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827885064449117683724) (lf 855760899175350284) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7852564565)) (node (node (lf 927837190414786694) (lf 136348368306260) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3959840803) (lf 126457662455886) (lf 3959840803) (lf 3959840803)) (node (lf 1558312547387064394) (lf 846754801177296910) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 17114718399)) (node (node (lf 10268893333) (lf 1144026463994478620) (lf 10268893333) (lf 10268893333)) (node (lf 16711622837) (lf 1026938369496236116) (lf 16711622837) (lf 16711622837)) (node (lf 66527500738633) (lf 846759198686937110) (lf 66527500738633) (lf 66527500738633)) (lf 3227961)) (node (node (lf 6641602578041397330052) (lf 138546787287070) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 124804905238554) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584210991) (lf 7231916400593078714404) (lf 7584210991) (lf 7584210991)) (lf 3441009))) (node (node (node (lf 1253509) (lf 12482723847) (lf 1253509) (lf 1253509)) (node (lf 26941189349415) (lf 9371864822732938641460) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893197967) (lf 5534689832924518449166) (lf 13893197967) (lf 13893197967)) (lf 7986798679)) (node (node (lf 1204243) (lf 1117018060839911524) (lf 1204243) (lf 1204243)) (node (lf 33538661834773) (lf 131955757547606) (lf 33538661834773) (lf 33538661834773)) (node (lf 17114554575) (lf 82473304375316) (lf 17114554575) (lf 17114554575)) (lf 3178761)) (node (node (lf 981886983751221386) (lf 1117010363385823260) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399583387) (lf 8855464093750886432854) (lf 103916399583387) (lf 103916399583387)) (node (lf 9150666052579047833768) (lf 96767358402586) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342663)) (node (node (lf 7046766631) (lf 9371783753541599313964) (lf 7046766631) (lf 7046766631)) (node (lf 98530627489893313900199942) (lf 1022408385884373028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9372026984762097385646) (lf 103365904662576) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3219847))) (node (node (node (lf 11476770955) (lf 14630821978) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221903) (lf 136351925076026) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134467) (lf 6936651389728249266190) (lf 14430134467) (lf 14430134467)) (lf 16712130793)) (node (node (lf 7748434236364146507923) (lf 1135002771930857500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 136354877866086) (lf 101716973625493) (lf 101716973625493)) (node (lf 130307766132901) (lf 103364025614356) (lf 130307766132901) (lf 130307766132901)) (lf 3277079)) (node (node (lf 18144022421519) (lf 1135039055815114780) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810909) (lf 1022399588314824718) (lf 68723570810909) (lf 68723570810909)) (node (lf 1941675) (lf 91264834125856) (lf 1941675) (lf 1941675)) (lf 3359063)) (node (node (lf 15637881001) (lf 8855464070661142249516) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 124806918504504) (lf 5436416069) (lf 5436416069)) (node (lf 958547) (lf 107758045757508) (lf 958547) (lf 958547)) (lf 94566925828124)))) (node (node (node (node (lf 1335435) (lf 125353251864606) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 8412634127599762243630) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698537163) (lf 639588115048153100) (lf 14698537163) (lf 14698537163)) (lf 1859795)) (node (node (lf 918828891447050372) (lf 17046683655) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91882494582086001678942224) (lf 13690896460) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16577650887) (lf 1044913185855111182) (lf 16577650887) (lf 16577650887)) (lf 16980549821)) (node (node (lf 963853893275631750) (lf 15301640220) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1107989974287270054) (lf 9150611993433217990732) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076870068535266394310) (lf 855766396733489174) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457325)) (node (node (lf 12013838499) (lf 15301640222) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 15234924564) (lf 4765294659) (lf 4765294659)) (node (lf 16175177933) (lf 104458973855776) (lf 16175177933) (lf 16175177933)) (lf 3359079))) (node (node (node (lf 319495) (lf 12080685108) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 112162266251316) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713499443340) (lf 90169349013516) (lf 112713499443340) (lf 112713499443340)) (lf 16712114405)) (node (node (lf 2214731791) (lf 139646433132551) (lf 2214731791) (lf 2214731791)) (node (lf 12550840499) (lf 139651802185806) (lf 12550840499) (lf 12550840499)) (node (lf 12765696388194831515674) (lf 8560145012202737745934) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2089209)) (node (node (lf 32437673631771) (lf 1080977167783411740) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 1035953265466703956) (lf 1531963) (lf 1531963)) (node (lf 108807751488355205487591464) (lf 104463671476246) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3391803)) (node (node (lf 10846892702916925472774) (lf 1117010363385823262) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 97926090784102505085681668) (lf 1044959918455324698) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523735119) (lf 107763145932836) (lf 8523735119) (lf 8523735119)) (lf 3359091))) (node (node (node (lf 1384593) (lf 13691297868) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 8855401024664405458996) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071970524325265550) (lf 6789068429939049660430) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 17114783975)) (node (node (lf 1812127763) (lf 1144040757645852677) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 125358956118106) (lf 31339638464533) (lf 31339638464533)) (node (lf 843875) (lf 828743699054985236) (lf 843875) (lf 843875)) (lf 3293449)) (node (node (lf 15944730714125) (lf 1117012562409111580) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 8855473103149164445786) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 893003) (lf 103364428267546) (lf 893003) (lf 893003)) (lf 3490125)) (node (node (lf 3825606697) (lf 119858310889516) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 90166597910564) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454063665) (lf 11811881008) (lf 62129454063665) (lf 62129454063665)) (lf 3441021))) (node (node (node (lf 13624270987) (lf 15436128358) (lf 13624270987) (lf 13624270987)) (node (lf 131404458745999) (lf 8043708259921224646714) (lf 131404458745999) (lf 131404458745999)) (node (lf 981902380672499858) (lf 82472901722126) (lf 981902380672499858) (lf 981902380672499858)) (lf 16712016057)) (node (node (lf 46731190542357) (lf 927840484519739420) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 138554572243056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 130307497435301) (lf 8560172037099036901396) (lf 130307497435301) (lf 130307497435301)) (lf 3490077)) (node (node (lf 34636696870935) (lf 1144052852273938460) (lf 34636696870935) (lf 34636696870935)) (node (lf 139100906021037) (lf 1022408384407977998) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859787) (lf 846773490995822624) (lf 1859787) (lf 1859787)) (lf 3211609)) (node (node (lf 3959808043) (lf 8043591159733843034158) (lf 3959808043) (lf 3959808043)) (node (lf 7047094345) (lf 124807186939964) (lf 7047094345) (lf 7047094345)) (node (lf 974899) (lf 108857557385286) (lf 974899) (lf 974899)) (lf 1089564)))) (node (node (node (node (lf 1597603) (lf 918828890909671468) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651596) (lf 9298086850338686091310) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8043708269824413548682) (lf 78074720927756) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007157)) (node (node (lf 81604190059559036492267526) (lf 1026932874287022156) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 132503030833297) (lf 131955086458956) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882133) (lf 7010555459613533536270) (lf 66526426882133) (lf 66526426882133)) (lf 1720444884832141422)) (node (node (lf 3825410071) (lf 16912449564) (lf 3825410071) (lf 3825410071)) (node (lf 1107989973884518550) (lf 1135020364117213262) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1908841) (lf 1044917583901622294) (lf 1908841) (lf 1908841)) (lf 3244337)) (node (node (lf 29140078338083) (lf 16912449566) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161584323) (lf 124804636803094) (lf 14161584323) (lf 14161584323)) (node (lf 15906676909) (lf 13288128544) (lf 15906676909) (lf 15906676909)) (lf 3211625))) (node (node (node (lf 1368199) (lf 1026919680013271092) (lf 1368199) (lf 1368199)) (node (lf 130304812884109) (lf 119858847760436) (lf 130304812884109) (lf 130304812884109)) (node (lf 129756131000460) (lf 101164465455116) (lf 129756131000460) (lf 129756131000460)) (lf 16443547829)) (node (node (lf 3288473613) (lf 1080981567239487574) (lf 3288473613) (lf 3288473613)) (node (lf 1466531) (lf 15435874388) (lf 1466531) (lf 1466531)) (node (lf 1126020317460381850) (lf 9530179598) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2040049)) (node (node (lf 50031738740763) (lf 119852807913500) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665754) (lf 1117019159478976596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136905372803301) (lf 10066984982) (lf 136905372803301) (lf 136905372803301)) (lf 3522875)) (node (node (lf 11745419427) (lf 1135033558256893982) (lf 11745419427) (lf 11745419427)) (node (lf 918844288368394372) (lf 124806918242336) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17114734831) (lf 8560081975002093977638) (lf 17114734831) (lf 17114734831)) (lf 3506547))) (node (node (node (lf 1646761) (lf 688133) (lf 1646761) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 112162668904506) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396576851988690042896) (lf 666610815545278478) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2023639)) (node (node (lf 10403094675) (lf 245788) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 138553095848026) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1859747) (lf 9932374036) (lf 1859747) (lf 1859747)) (lf 3162383)) (node (node (lf 33537319477269) (lf 1080989262411497500) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064504365) (lf 9372063008604333998182) (lf 33539064504365) (lf 33539064504365)) (node (lf 909355) (lf 108861986488346) (lf 909355) (lf 909355)) (lf 3211601)) (node (node (lf 11879653543) (lf 136350985551916) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 1044959919126413348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194345) (lf 127555697705016) (lf 16175194345) (lf 16175194345)) (lf 3359103))) (node (node (node (lf 1155085) (lf 16107044871) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 8412679170193105797178) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308436063486623764) (lf 6789095451536813932558) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1007707)) (node (node (lf 810731505810817156) (lf 1080962874132037660) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416606359) (lf 139654889193596) (lf 12416606359) (lf 12416606359)) (node (lf 8707908163813707907236) (lf 9932832788) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211553)) (node (node (lf 10551816850933027127310) (lf 95663149137950) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 138551150198956) (lf 1044959917650018318) (lf 138551150198956) (lf 138551150198956)) (node (lf 1941613) (lf 11811553312) (lf 1941613) (lf 1941613)) (lf 3391835)) (node (node (lf 90067113590792198824411146) (lf 837765193840148526) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638012101) (lf 104460249071678) (lf 15638012101) (lf 15638012101)) (node (lf 111830139851395718072385586) (lf 1044943972181147718) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 125351036682245))))))
set_option maxRecDepth 524288 in
private def p24555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35740ab8c448d2b19ec34a4f3f9c1a1e3279ec1f7070e16e473cc67b1cf13cee31485890d1f19ec3474f39840a091238bc7b30e2d3cde2058e108d2319ec3484e1f83ee387a112c2250af93cd60da828504b53cce1c588109e6311ac2584e798d1e1f7e73c87de8eb71ecc3ad4735887a215a07ec47b01f91a5634a87349e5f00ac017829b04020912796c7910f921c52794c6391e513cae38e873a9c87390c2ff4f29805a00bc15a832f05f13c9e0d18bd29e4b07245f24f23809a0144150479b8b7a146227dc4d909f51d663cd87c90eb13c8615e831689f718dc29f84fa8f271ecc3c94f1f8b621422369c7c10da60122382c76503121d043824f0988c23c240244f1d92fa0e1c4c44f138c52162426a82f905ee06741ae84e90d1e1ee63c887c90fad1dde13281c48eeb1dd4375c7cd0dd51bb63ea87b90bfd12ae0c48f130dd903f625580fd0eee1b9e3e786e69e2b3c540c644ab87e212aa78dc70103191bfe397871e8db71bfc36d4f19807a00fc18f47bb8f921eec2ff47798f821de278bc6fd0dbf1f3436f4f158ef23c4e3e087008ebf1d7c788c7cf0db53c3e01e803f06353c3625586d580921b543bd4f099e121b4a785c7791e131f043b0414b853e01820a4c14b002a0522783cae90b222762782c29b1e07170c13f4f01823e04b42464eff9c2218ac2ab868c896f0d0477b84b69dfb11b41d183da9df70c7c18b80e50262045a77ccee7097e15f423a8473040e080c0104ef78e7e1d0c3c347738f921dca3aec78b0eb93bd63a1873e8f3b1ecc3ce47df8fbe1cd4350c67d0d4217dc19e4deb82e637aa779ce3d0fa13bc62ed828504f53bbe340813f09653bb6750857c9dd7192c2d8869e9dd3032c0554ee78aee185c25f4ee5879a1422751c2a51d453b8e2a48ee183d60cd276fc499063d3b76679815f1b313b6e20684349d670ffc0304e0b8d1238241ac8e0b05860b147594ed98daa0122704c6890af6083c1088e088e5f1f0439747338f121cca76bc46b09193b56289854c8d9b16ac36647a78b561a7a2b3c7a70acd3b4e2cc84171d911f4e23980208d8f1b1c3e94ed188b21772749c67f080e163c749477d841615f2366c67f054a3a8c3be869f0d9a17ac3e8868c9d9f1f843be4ea38cfe12cc258855d1d451a9633e86a49d9b1a24108814306b13b2e1ec8da49c3b16dc35242a58cf61f7c3f186cd0d8e1f443bf82a48bdf1a2470e42a5896612c42ab85ef0d190a8e152805705453b262e0857c9d8f106420a80209d8b19f43468e871d8719f432585b10d41143626b850c9d83103474b4a538c56294a75fc1e303ba13f23d1c4db09be07123c2c6cd0f46159a365c6cb0f093af62c78ebb8cfa3ae43468e318fa21b343be87df1c613ae620585b70cfa17ac2f7869f1c7612ba75bc7d50efd3ace20e8eb29d6b01ec0a08eb388360082207c413081e0082758c69f1c7738ec3bf4eaf803a051a756c61d1d5701ec1d280ed00413aa61bb85a304853a9e13282a69d4b3a143f24ea38bea1a7a750c4dd09be008274fc64d0d3d3a763ec87558f661d5274dc5db1d331f4c3ea87ac8f5738343d54e978b4a397a74ac4070cfa3a4e3f186c70efe1f7c36687d10d1a17bc2574e918b563a3e33e86a09d1b136431d859b09f93a2e105827e9d1313642cf8e5e9d0f39e43ef4e858f921e6a741c1f30512096a740c2491ceb033415346a78d4e39d412d4e7f8ace1e0c3d987a69cfb119c245469f8cfa1a7a73dc77d1cf31f843e8471d8f661c7273bc67d03ee0e1c12f86a71ceb1c743d987e69ce702c4057801500aa045a398c32900921cc436ac7a90da939c6160861d01d20c62737c39d07b939b601781dd032a06ca048c02b0466024237fc7cf0dfd39ae07180e10c3939a615b83549ccf197c08b4e07856a0c626d4c02d0c72041a6d2c65d1c0d36866d28da907ee36826d2c3f907ea369228ac4db0a2a15f2732c1950361398e02083a1081a0f6a730c44d07420f6a702c44d1c09397e34482050af939762e38e5b881a15f207fc0df01fd39660eb83269caf05140a383531cab12f42be4e5381be04cc07f4e518402169424bc4110af9124e24b84930c39393e11982a89c9b03b401581009c97037c17780fe9c93391c04985a50485391e01580908e131f3c38446958d9a1f4434a4e458cf61cd439e86cd0d961f443c284b1096617bc2ab86948d93068c1b586c89c871eec3e487389c83037408247538cfa0e247168e210d4d1b261da862f010a135427587910d921c543a98e3f844215942184e3d8fc21cd271dc6c70fc508862c982209c371354318858d1c3538e615b82fa9c6f136427d4e358cbe1872719c687082212fa718c67d0b6e102c34f85f5095d38be34185a108221a6c30384be9c5b19f41c4813706ca07d41a04e2b827e0d12714c2bd0c39389e316859106da1a3a712c689057a0d52711c67d0d461a942f585530d1d38863f187378faa1cda110c0850441387e156833c9c3b0af410583549c37068c2754e1987fe153a70bc67d0efa1dfc36686c70fa21f8c34685530d3d385609f81f7096217f41a247a58ace1f8c3ea87a49c2718842c7868e9c2319fc23484ae9c1f0e741fd8637078538363f087de9c1712fc30d83589c1312fc23984750041381e26d85c903861472702c3a107c5152602a805b0551151e2a3805f0a91) (q (ReplayFast.packedGroup 6 0x8ec2be4fad88ce3eb27fdc1ad1ff3167c2814ff78b3a0f0a7fac62b1ee639ec7274ff38aae1a327f8c3750d353fbe15683429fdb17342be4feb88ce11f27f4c2b70c390b363b287690f7611fc166866c9fcf1b2c3f486a29fcb19143108fd29fc71f8c7f0c6c70d193f7e2c48fdd8c521a327edc07501613f661028e689faf01bc7234fd5834e090a7e4c4691f913f4e70b84af0aae15743468fd19d0e1a7a7e4c62b0f9a385c25787e31f913f3e71086a29f9b1d0c3b04fcb8d1a154c34f4fc98aba1a7a7e3c51f078e145a7e2ce870d1d3f0e0cb81ae9f8303e41b784831f7f1a3c7d3c76b0fb53e761ce83da9eb704dc7ad4e118c4219247ce849f1c220f1c3c08fa70a2d3ef62e286570a3a145c0f185509f77162475d4fb98fb61a327dbc0e51ccd3ed636587e91dd53ece75b84ae9f630dbc3474faf8c563dca7d6c49f09153eae3e386691f531dbc3e14fa78ed2147c3344fa586420bd27bdc59b1ef53bee1da8efa9f4701cc0544fa18d8e1f127cfc6230a4619aa7cec46b093e38447cdc48b0ee61e027ccc7230da13e5e09981029f2b082c1aa4f939f0a12ca39fc3890e7e3db27c8c2ad067d3e3e03980b09f1b39ac0814f8b8a463b962c58ee49df73bec7274f89835a0bd27c3c7e31d6e393a7c2ce7b0d1d3e0e2c8868e8f9b3adc36387cc9f0318e417b4f7f82223df637586c49ef718ec71b4f7980e63ba27bbc07301553dd623e876b0f293dce2c7868c9ee339ec3484f5b83ee3d6a7b4c6210b1e3cc47b2ce7b0d193d6e1b4868f1ea33bcc1a04f4b8eb61e0a798c46b1e3f101c2574f1983ae1cc2789c1ed0a953bfe20584ae9df711f43b287809df31b4439182989dcb0ed42734e95819602ba741c1f30acd39de1ce83de9ce7127c3344e4f880e3842725c0391ed1392601c8f649c5719ec7894e1f8d0e3be225bc681096d1a9e33e86a69c2b0e1470a4077807601da3f0c4d91ea11f561608f4a8f9f3c6477d47cd8cf63bfa3e4c02b1c911f1e3278ee48f83160c74a47bf8b7239da3dec6811c551ede26b8f5a8f671a0470f47b189ae3c7a3bbc03f0eed1ea633e8f308f4316bc7414797807a39ca3c8c1331c951e3e0668e4e86831a041a044e789aa139a07dc02501f5142626b8508834b009c0d243b780520eda1dcc0290771022e011808a810f008c043408980460222088c0350221043e01a810e821b00d4086409f8066027a051c0330145028601980a0837300dc0dc41b7806e06da1e8c03907a10f3e01c83ce87a700e41e946a38cfa1a8a285c4d70a151e2e3ea878e8e231f84388476f8fc21e5a3a6c7e10edd1c863d487208e971ea43a646d98f821b623a1c7c10e951c663a187188df31d0c37c476b8f161daa3abc78b0ead1bee3c586fa8def1e2c37b45678f66159a3c4c7b30f611da63e487c68e5b1f2439647658f921da23a3c7c90f211d063a087468e9f1d043b247458e821d3a159c78905651ca63c487a08e471e24391470f8f121c3a385c7890e151b5e3e786d683ff1f3c0ff47278f9e1d12361c7cd0d851c363e6870c8bff1efc2ff47258f7a17fa388c7b70bfd0ace39482b28db31c9c15946d78e4a0aca0ffc71103fd012636c80488da31b5c02446cf8da20122362c6cf0091001e36280069edf0ed42c5862f086201fc124819d09d51cfe39f87430fd63a3a7b6c389027e0cfc2fe867d068215942fb855f1d1e1f8c3bfc7d50efe12d270ec67d1c390cf6340833c868b1a041a2433f8d020cfa1a1c68106851a3633d868c8d2719ec3494e138cf6384a259c67f096512be33f84ae896319fc25844b58cfe12d2274c4d509d113ae26a84ea8d93164c3644f5980763d62774c03b1dd11e6e26d879a9dfb010477e4f0584023c12733c03d1ccd024606680909d7f136475f4e6f808239ba754c2051d513dae2db8e9e9cd31a247344e0580823812730c0411cc139960ee8e649ca700b472940ff805a03fa0e2c03f03890f7e02083de87c701041f143dd80820f721edc04107b50f8602083e0836300bc0d8435b8d120d6a25fc687097d025e0158096812700ac049419b89be066a1d3c4dd074d04160168104820300b408040ad807602b2058c03b0161147626d851c9c8300b47204117807a045a057c03b015d02a601d80a8815700ec05540958056025204cc02b0131040e0168102820f00b408344fd89b213f2280c4d90a01146e26d851a8a33136c28c451789b6145a0d7c02f035d06ce01781b2878300c41e043bf80620efa1e2c03107890f0e01883c286ab1a241aa43578d120d5a1acc68906b1389e33d8e2689ff136427f450389b2140a34dc6830d352d7633d8b5c89f7165427d4f2f8b323cba773c6871dcd1e8e01f87a29c1f00c470746c38d86001a7b4c0c71ec93d9e06387309ecb0fa47844077815201d403b857c9ec7012407d86e70da13d8657b8a13051227821d1c3df09ba0e8c30e4f5f8af20844107861d08df11bc238802081fb049c01480fc9ebb007400a841e9eb716c42854f5980ee02aa7abc20b071a09fa7aac03b007e09f27a9c58d034608725aec67f0cfa2d727a8c4df0af206cc1224f4f8c9619345aa4c43988633cc0ae8d989e9b05440ae8c2a9e973c6400d80e5038a0c7a7a4caf1079a2b4a7a3ccdb18a6110c66c4f41876a3d027a2cd4b1a3a05d464a4f438022004c0a34f4199ea) (ReplayFast.packedGroup 6 0x1fcc0304f0f8c1a18647874bf3805a44b24b6cbdf17320b5c5f9496189b2136c4b0896d0a4225a27ccc4db09b2151c5778ae71f322bd289bc133020d44d63f18737067d44ce5b3815d172d44c689486789f33148460a47018da61c02149cf9905252efe0f381b297072efc5dc82d7170544be2218e4aa25b037c895c06d1d4144a626c84db00ba016c2a55127881612ca892c63b0d35448e2d586451d1d404e31f90129dab0ff476a46d58daa129a7e6cfcd08bd448636887331cb13b560f18ed4a23f0e741e146e78dce03ea380c701031544760ca81aea2370334723511983be07b428d51178a0607a471b51158b4a092286ec62321b9444e0668438a22319c433a861ca21f11ac25a50d3a1a61f0a7e8c5b71fa1443632a83189fa719342358fd2a2173f1434f510988d644123e3c4d70f8d441e30d84bb1c120d6a882c68d1cf63bfa881c68d1f4219a2880c6591c513ee636585831f7143fe7508e289f5716b426b85271f5543f63ec87890bb143ee0d38760a1f312ec7054f1b8da63c6a87bc6551c5143d629486689cbb136c72e4e298d1238a2879ce0d1dd5436e86d84e8a1e3079415050efa1b619a2876c6691f521422875c2bb1cd60bea874c66b0ed21eba392c5670e49439e3c987828eaf10c43ab8794a1cb14f433c50e3879a3dac3f3875b0889438636587db0d254336342865921653f760fa833c9f4b16ac3228529219a3a3a0d6c5831fba06b24ffc7e70fca1e4c3b484e90cd606747d241ad8b0606b4349868d06d218ac4ff50d7a1ae1f9a0d6c583035a0d743494761856e38e417a8133020106b62c186930d1a40341b8861f0bd627cc4e285830b56081473483831d1e1f9c3c487610a3e176c1428a0b035a167c12147618ec206b450547618ec2282a3d6c78b0f59426684c87e4a1bf14a427490db0cd5437629484e6a1b71e2c3e250478f26411a86cce0d1d1d1ed638c87b4a1af1e242ed50d58caa0cbc70350d39c1a1a7a868c62d06c61a3a867c7ab0d3d404e2cf9012a19b1eac2ec50cb85ae0692073c0e901ce187278ac06b0192391c04990a7015210fe20685cd218910de21f856d086d1c16062870508bd396e161820f06b11ba607d83270e661ba23b0c59f09f91d16062876108be1104853474187860efc2ce8e5a8e1b1c340db824d01511c8e01180c10d89011e2b7857b08750116023804500863c5425346f38c7e140a36ec7450de50a5e3688723052d0ede1db87410db9418e02d9062a1930ff41f050c78ad215cc21d50c58b4a40c2861c0dd02013a6e2c18e9aa1830fb436950bf856a426a85ec65d0b92070c28c50bb8ada15ec12150b98b4618f434d431d83a6009c01a811f1db10c5618e8611062942de075861ca16b171c32e8518a1670ad430e44f389e606ca858c4f50aa10c2606f810085ff0c2417f861ca15f13d41e150ad80da024a855c079028d1c2e38586e8a1530b0401050a780d6032405550a58c32183418d46a18d0242942b3873b0fce1a82852c5f30bf6428e74790a19c420cf284fc1e503653a6e74d868ca0e33b1c838509d83ce06c284dc655062d3ace0188eb28373072c0dc50998ed219aa59ac46b08ce2cd284bc5531d1d425672187b2a1271c443e150918f72139a847c5f70679423605c80b71af5422e09982eb0669422603480a0a10f031405d8c8899cb0094014802719c91d8e1fa8c0e8e531ca43b14b498da21ca429c4a5ba10e296c3198b48a10f18943138a549f8318b47e047b18c963b0c75287b09cef0fec73b50859f3e420e3b487e4a1030a6c1ca507f831e069283ec231036141ee31d83c3086927a62c4859113d141e61b788e489230f1c24850778d120af471a50758c120d62830c2bd20c10b161628358a0e70fa477c50718b8e15f2837c06d028d41b60398146a0d716e47474c8f82ea323a834c2bd06312cc64a68b3101f2295a833c6210d2141961b88f838c563e0a814c58b2051418e02a82a6a0c30e3482fc20b06b51b5e36b86cea0bb101c218505b81f2120a82ccecf0de9415e32286a2a0ab03b423b8019028d1d7e0e1831e81170304231875f0115414e2c78692a0a3039408b47d58faa071400b8146a09f07cc12e4f81865e3e02826c19d0752140a825c645204141063c386cb1dea1fa4820504980aa0402353c5b90d4d411e0ce84e887b3171c32d83d90a2d41160d1863109d1410e1c586a2a0830e2435286a30abe17dc1a2503d871640f281fc3630f6540f62dc86a49f030ad47c0503b8c561a4281cc38503ee1ef281bc5590d1d40d615a832f05e940ce100824684ff080413f5031840215f2817c13f068527be2c4859113dd40b609c902b88d212c2814c3b509d5409e0d682fa8897102c2dd844aa04b0d3430e50239d8e15f27c4c63f1f1140863468e870d453d7e7af8358a03f01ac010501d8b221a327d8c62d1f61406e1b48e451ed9406624f848ca02f127c23e50158c5a385c7515013835a13f2808c2a50d453a0e2dd8e82a01f147c28c500d86de18b4348425d813a16ec12e500b8aaa1a32804c7110fa1401e36986e29ddb15ec1234a59881602742dd8448946728cc52c8361151d28ce1b7836914653ab628f84fc8d5f050c0a083531dd91aae35786ab1d5a397a802c55b0d3d400e73d84b28dff1bfc14c5001826e0cfa7ffc2b705ed3ff61a581488477))) (q (ReplayFast.packedGroup 6 0x471e8dd8e5aa38b14a484c9122a1af16ac2c091230a52435a8e1c1f31ea53bc62e490bd0386147c77851b58fa2157c8da51c1840a38922aec2010b3215f225bc13f0d4a1a8c2af855d0bea12da8dfcda5217a46f61fe83daa30f16e404e91871d1d445615e8358a13f169488a909f048d46ee00b801b028d3e4e2038f92a35f17f425a50e9a1d2176a3eec36d03e60a247138f530e331c643ee4fc59f8a3a3a779d0d11de640fa800c2ad06c240027eec2ad06be3f7259bc529166d41c626d90709ebf1a247af46af8d121aba861c56b21851ba609286e8a0f7168483d43a380820e8a70ac6811c2946b602a83088da70fe43694feb8c563faa255c0d7095545f6322917ca1c716dc8714efb8c5e3bea3f0c56b0fc10446090811081a704940694069817601a2287c1e30a1d44761fd911c81f7048407d518588364612178c13305e1432e0e990caa0f30db483c4f9f8c8e3e7a8cac0cd235d45de0f4917689eb07a427a516b86ea4652279c1e909e50b8e0f382e2a16304bc8b5507f83d242c20e4c1c920fd43762c090dca17f0cbc85f47c78b661f1a83ec1e520f9423605d908ca10f031c84349ef8b0627ba3dbc64b0f6d1dde0ef87768f2300b43c8478f83d61e3a064c0c9235909be035826ea23f0fec88f5085819242127fdc63f1ff53e761fd8f9ca3730fec7374e65805e39928cec38f1c490aee15d919ca0670a6c81951b79dea1f7434851b59c7a0cf28d9cef7068546c62a9855921453b7e6d281c31dbd46be0f282310551456e099915a84570efc11583c28f3f168434d47278e4e1e7a8bbc3ff22ed456e8ad91648223122406b8110a35b01ac85385cd015146ae02f8059054d46a631b84fca34f017c02c85cd0b820a9a27ac4f503651b4e0ed812d0da546962cc85e8a34703348c0409f82d6027a8d0c5690aea090a390c7210e05467e03d80790af9467615c8020a337170420685970af946662c7840708553fa63448fe88503100c2154279850215d413c51978a7a42f2892c59b22494656734863d232715bc34d51918fd61a928c7c62d221545ee8bd8434a31b06a40cd4ff79fee10ea8c5c7d90f2613aa8c3d18702fd46268b09051097d461e37d87e8a30b006400e8473028a12fa8c1c609063146060368e469f57193c24f8faaa2ff160c868517d8c42442a8bdc5a51c8e10da733ce6722c218728bcc499022d1dee76c877b095142de2ca84fc8db703b485b422b8b3a13f2050c22b0af9022636d808880d301a4050424b9db21bbc0864241848215bc125450f8a1e07142e1854ea2ef13d42a6517587fe0f0a3a4c3fd07bd1b9e3738748a2e703042138088a2e30fa41e744ab823a05a4255810ea2df039c08b430b86160c4430e516d80d60324049516b81ba045a8b4c30505fa18728b3c06d0f91430601c90c0a2cb39ac0804da9820636a473542e385c606ca88ec39d1cee0f6c038c5c70a3101be03780710af942be1ff90aea173077488e40a1888602824b1c90711fa0d8c4b1426f8192391a131c3792171088e131826f0af903ee244810e81a7034c16b80fa8437086c2ac8222a1630ffc85847338da20c9e3998326a2c70f0c00f81b2830f04740c35161892a03a408b515f88a60f6a8aec1ef03ce13f2178c2f10cea0cd204fc069013d456e178913697d7090c12480cd01251e662448ba28f171e2c3cc42ef820a0bbc33c4bd180e63a825c5c38913052e165c28bd117d60b645c54f25865e2efa59bc527166d301608d80d102192c6e2908b1a9803300460283ef181d2f3e5e78f2517bd45462f38546972b04ac0918b94a28303248a8418781ae05a48a08186a2b300bc0158248a18715e430c84d909be1814123824317e6430a8abc065010d455626c84df213d454e08082f6a1870bdc0d94bd3825e430a5c2cbd3171a0b4c5c24bd385aa0b5c5e949678b4618144b3869aa2a301ac0544bcf83aa073c5e74c0187ee0fcc600514f82660c228a6c4d909ba0f128a5c0150201012e008804b012545264b08bb6a28f0bbc5df513d806e00cc5bb508580d602b25c9d0a704f92d4e0a880d301f92d4602b805506692cc612a8b7e92cf259c1bc84db09ba1aec5988b4d07be0f7626383dc969b017402f833496630de44b386bb0d7a1acc3068617166212740848b5117912cc65e48c110642136426d8b51180e1224598894f129625244a98647210a3baa598d13d18222d4424480351662422c60a81e1169a141c5f14b3198220fac0958bbf042644cc1198c15169a141c5a98b31171330345c3c5d717cd2d4e26d84df17262e245c28b87018a07642eb802703c20714126829696a344f45a8896118292d465a88e53226600ac0368ba1007a03947504b5197662e840a88e41172d2d3626c84db169a2d4c2948b508e03030c38051458a4e2b8a7d2c5811f492cfe2908af496772cec2908b3e8eeb043c3ba84a6a27f14845774967a27e1aec35e89669f33037c0824967a2763e624b0c96712c1450e4868911076a245a89fd13f18291b6e36d8188a2831bf4375810ca27f136426d86bb0d7a151a89ec4d909b607bc2a6805d06692efe26c84df177d2eae71e872a97032eac5d382d717012f0e2728bc292cf136c4b38527123144ee608866717e1259e26c84db12ce148c4af513989b2137c0f481b2a25b11ac25847f389b213741e147f18fe2) (q (ReplayFast.packedGroup 6 0x160432286250fce1f9472187930ed213a4165866aa46b16e47584e438a521354322867d0c4a1f9c3f287930ed249c43dd4739827e1a0481c8345246a1ce2374c5bb08061e122b0c40b24e50b7623480f90c4a0ab409d836105ba12d42b285611c860d0a085c48103b6042c37452d58aea091a969c5b922f94b462ca8e36837f06fc18b52cf8fae1d9423f5097a12e1a32966c5ef087e0e02965c5b70d3d4b2629187b6a58f076c37451218b32091a286c5b10a193fce75b86c71fe647b2332c38720d517fe96187808ac7075c89042dd855a18943c087870d961d943968ef508fe0b741a186650ac617fa962c3690d214b0e324849f08ce1dcc3b4848b1f8e39ca960c3671f054afe767902aa36f0d8c8db52bd855a4024868522b9cf640aa8f4c40b1c2142a671e902e8a9f06bc8f4854e9f0f0afc8544d79805e00b417d4d219f0e1a8a64fcd791a4205bc64f4f6f8eaa1e4c26a858b24563dba758ceb11c9d0abe15882af0d861c1c0d252bb827e4104258500f876a403a95cc5c10bd108267738209097d4a2694492a4a56f07740e252b58b56160c7e250d9a1b21f42959c6870b863942958ce3b20554abe09f904124cd46de8db87b28efb170c3be455d8b861572150c1df05414ab60a181411d414aae7b28f36a50f4a1c1ad52a9869e15f2953c53b0bd108262398475041215f2952c59724454a8e77b902aa54332d469b816f1b314a7e20684389c0f0424703529d86ee4702703c3211c0d3df67be810ea5370bd48ad82faa533171428b50938c92424c73950318b46259c81852978c76166c2815295806200bc2814f758c4a0ed47ba924a9df711a477d5293833a0b7a916c4672459406623390189eab082c2e1829b1eaa3cbc343838d20c209ec0a18141037e3a8475a855ca523165c947c4110875045608a847101dd4a3629d90bca517127c739927b08f9198e3b2862b0cf6135477283b50f76198c23e528984de115a807c7d11d9e484423487d70eca1f643aa900f20b94a1e1028380a50b04ec25a528385761872940c51f24f9256e09f813712b549fe5e990d4a4fb195431c832f0cf101960b4806482af055c61950ff828212ec87f527b8a3e0ea471b52798ca2145a308c6090c2219e293bc59d235149d62018566a4e716ec2b352718cd211e486e526f826a4182936c19503893c5e1c78fd881133c5c0c4406580ca02f40a98088a4d700940148482a4d3167427f519d840a4672933c13f20bd49967358104a3ab0afc8ea4209841a0824010526388b20a02930c6db028948163178585240a3b922e9c3b50c5e135420385850f261d542b38ee50ba610aa81ac63920693cd632e8f34a4bf1634273525d8c8e142292dc4d70b66159a92ccef70681495e236861ca4ab3b3c9084e738c4a39ca929c38323b9494632e851aa3e718948f9501788ce405a91dc5ad2475493e2b28342a49b173420b857ca4970ed486e524983860c5a923c65d03860c6a8f2d0bd23ca3692922c42719f9490e70084271895490620884349ce7192473947b58f6a177291fc0c5095548f602e805b0aa14166908905902cd48ee22c85d8a47316b42948581076a116486e87ad8f5a17628d9d1b3242148de0a88d52a46b12d42b087ba937b04ec4de500f82ae120a12dc71d0f12096c2ed81b5201d48ce0da923186420c5a917c51f202548b624f847ea45707c42b343458d021e043c387bb1dea158c1a24e7f880e39fa913c39f244d48a6017802b0481012625280488847108c2ee52258de6489427e50198c924062913cffb202648961ff83bea447103421d414f803a053a813c63f204d125e2cb84968cb7196c3cd52219afe328c0b78d22a43f02142c9821ea43b100c2184e7f9cfe484290dccef188205746c9521984ba417c75b871aa42f164c2b3521582c6364a909c205056e0dcc1ac4fd986e63f62693c1691a4d417e234840b09693b462d68ed087230e4482f521188d2482a907cd531b16054c61f520d8f261d547b750df8b02437a905c407096948260378092a40f081488a4beb97d601b412452058f5a176a901c7110f1948060668098a3ff168476d51fd8c5e16042948469076a101c27390e70969464e8c98358a3f716bc2ed51f99962364c0b78d328bdf0e342f751f7a22e47a41df4eaf80323aba024c0490e9e117a8fac1391a9d47ce324849f0cd947c66bf8ce902a2353a1ebc04107ae00828f7c1e1038937765e982f88ebf19743af4ddb9bba33b423d8ddaa3db11a425a43a5874a11da8f5c26f218d1f4e344835b0c3a1b6c0a187d29dd309ec77482828a9f153c27e51e9a22e017c1ff81af09f93ea632385a90a4e142c7d4866a9c3313f470c85029f5718947d551178a06445c0d751e7857a4184236814308e61f3c0df80209baf375c674847b1ba53ece7d987e2a2a701b404b50478a52188c2c090d722460a143f390470485427615b915301be38e484e82f6a2a70adc3b081b100b6079c8a951e583de0ff42a84f358b7a17a479a879a9fab080c7ea51e3856a069c8ea51e1838646fc18f8317003a477e0988116a3bb070c32e90bd062e147c190866aa3b7147c2ed51d9841639a203acf8f016201d41ac51d78822165c35751d5841206fc0cd51d38b1218a427451d18382066a8e7c4111d2d400e20390031fbd473609c8ea2a39716648e4c2050485) (ReplayFast.packedGroup 6 0x25542dc83870672436244fcb450c7e187c7ec9213070604d434685531d1e1f8c7f98ad6913b2d147d788e70c7e187c4708fd9242624a444f889d0d1a15fc2c186af0b7a2c52494c63f168a2384473861f0c0a473c2de868d0b062b92470cb4513523ebc4f6863f1252169431f8b4511ce26a44f68faf1252130430384c313d238cc208843b00da051407288e093d3187c3008a7914fe27a42de8a8c91c319143048601258a2384476893512920e2c04e8b210f7e47cc0da8b3c925329d449487df142d27b64d48645168a18fc4f68faf0c3e18145a582130d1a160c7e48e069697245c83289d896431f0c70686a2950b0e342f782ed85da2b8a4f6c9ed13521914473861f0c121f5c3b4838d23b927b647389a90c8a187c30489ed0fae1f443b48e0d24a61a8a4f6c9a90c8a2d147e488e70b9218fc30089ed150a13042618a7f13d229e24f6cb45258a4d1a4f4cf6b25861f924d4c9a91ca21314264860111ce17145a2863f0c3e27a45a58a8525861f5c4f649e99352394426584c911ce17145a2863f0c3e11a47e88a7f1642441478b89e89fa3187c3008e112586155c4dac7d70d1926a672884cb098a132447385c5168a18fc3008fd1203a26a48f489b4a03b18047e8813f20561e0436592c30fb640727e8c60116964b0c3eb8fd0a03b4b144a449eda03a27b2357c3530d5e2fac0d38eb49e0f484473dce7b1f5d2b8e304860124912a2e8eb8e3291cf4d1c4738a8b0b7219145a2863f0c7a187c302860315c61f7c53490f31f5e1a443468a9d0b063c1c57292131fb2081409a838323363a3c55687e51f921d9456b84c1132e2b2c97c9186a1e743cc3e847df8b7207dc1c383690fbe4b12545ca8b1ca12a36346858315193f46962895486733a3c19c87e2951718fc5454ec59f423eba4f6cf1713d9239e31f88e71517132c35c84c9155a2b8c5728fab1595239e4738e50939b165c3be48e7a132239c1c18b450c7e0e3448b89cd14d64b143e88e0d20ad273676187e30d8e257e9628a6891cf42645a2863f0c3e18247e8934511ce257c7ca835d0d221f447068ec315c5257e30f860515163b142c1858f0b222a3453a85c31399239e5a2863f268a415c3f186c725824b147d786050c064d2c494895511ce1304959843f1292257c7d58934a69718fc4ae53478c7e245a7e8d099168a18249a3934b1f2a0d74322861f1fa21a429a5c63f2693265c1c48a68a68f18fc556863f268a130c56b53458c8a3f245a250998c7e282a728c63f15d527365428e511399381e4ec8ae515ae4acc54e448d8c3e18043b98769091a381c3364b458c7a18fc5744b3d86420c6a59dc64521324b9a2b1c0c70ac52ce659c8b450a462cf259bcb371675085e10b8430a6870b2c97353419c9e439c8144f658ca619e278fc58f0bea17ac7b28f1ea67f1b1c7ef533d8c8a1a7a99dc6a50f9a1f8a99cce871f5d4a4e07c92929d3f39cc8418e9ea66f08cc8d150b9845e42e299ac0cd05514cce2cb85e8a663147c27f4fed812e454c10883589c7f005402a81029c6f082c7f6453b810a165431f853b1c6e13f41d4819d1c7d3bfe2358efea65f474c996c7b91fbd4cae14d8244a653101c2b344b7871212da3bec6890ef94b1631592c49ca31a1c728521582ba4852926c6872499125e3438496a54f165495353278c9a4c02814c62f20511436325850ca3a3165c94f50318d0640c2772c62f1dc9411615f91d085c716348224197832e0b8a355c6890d5527fe31189fe859b189c166532586c20d944e4475d8eba1cf294cc65725314c8e56a86b315a54c8635986b915ed123e01c8035091d4a2e3b2876925154c7e31d931d8b364a2a98dc59b25294c6629d84fea62f2bac2948af89da31614768531586d223921e0c29b23490e761ce83c0a627170422b53118b56176290bc5b7242d2c269868b08a61f1a1c26d85c91ca14a9e2de92a6a0471704811477582421dd293ac58f24e94c3626a858b261510f62b9843ca6171a042dc81f70acd41368268220a1eb188c87a455b8d06156a25bcf6d1c4212da984c5c304f94c1e100837aa60b149c3e34345868a12d2905c13b24154c0e19b837aa60316dc74752ff840209f2827c289209d4bf62ce840f00420eec21a528b8c4a4a2a97dc1f30512487a7a8c369258a04dc7a843398d8e3fcc19c86908897027422552f982be48b296ed1b11f8943662348554a12f103496e455b8b9a40c22aad0970aaa156c86c868ca5ef18941da90eea5eb16f496152b182724ac434f522ba0ca04e4915522d8c4a48b2979c5830d191d8615b82fb01be1d82804c4d520123f7a978c61b097d390e7219122a5df1f947474fc7880617647e384449fc33f843e252eda1b23dca975d0a7087543be29490ef21b9485e20192169f1718947c550978cf61bb43dd87e30fae425a7dacfb50f514ba62938508a5cf19143d352e59c763a7a971c5ab1d3d434e2d586450a52434c73952e18706448a849c62508ce424a796c581051241147968f52a517119c94552df8e2a088296ec5c125124b6e88f8434975716dc89a4343855a07d40d1834317560b7a7eec3891fb94b662de865d258549ee24f84670c4a1d943b4927b0901428e1c385b903ee428a93dd27b1ce53f3e1c48fcf1c594b5e2369076a4e716e434f5271a33e051289ac137071244d474742cb8a52)))) (q (q (ReplayFast.packedGroup 6 0x45f43eb87d10b621da470686a307060e244be91dd13310bb631e81f101360abc1768773066e191434e84a3072a12346d283c71f5a1efc4cf8ad315be3b2c39f85b715691efe0f88645013618f417687730d3a0cdc2518395091a36941e38fad0ac71304569448d8c7a07c404d82af05da1da4246864506721a8c3f187370ac6148c739899f15a63db43df45638c7a2bc2251c63d03e2026c15782ed0c8a128c2b1888f080a1d5c2608b54911f07c4322863d0eae26fc39f8b5a8eaf1da474281f10672182430092c924663e7a2b1c1f10c8a18f425182af05da1da42b1848d1d1e1f8c39b899f142607dc1a08137123d158e0f886450c3e18248ee44a38c7a07c404d82af05da1da424686450c1218042af85b10b72415c20287e30e6e0d0425189b913023b7c4df44a38b6207c4322863d0c3e182409b84a323ba25aa251c5b911dd0bb624687e520ad0abe15782ed06ce4c52246c389133d0bb631e82af13c20d9448f42af83e2026c19c863d058e187c17682af0c8a267c445888f15ee0e244a790d7238a3e9425184a50ac510160f8849f08ce1232157c63d05da267c447888b06ba07c404d864506720b1c30f891f080a2a8c3ab8a13055e48d445acad30f7f130456f4757876a162c2cc86050c06157414d8201080242ec123819d00fe1d5c8144405933e16643028603080a4acc21f8adf255e2ad2202c99f07120cdc34e8a13072a07dc2028adf0822130c9758cb5013a2ad2176c1f10c8a0ce430f858906d240841c488de813707c4322833901360bb43df809b05da0da448842ed85da298a458c5a508691efe79d87d11c1a1a8c1c489908f7b0dc41b3890481370bb431e89af14fa026c31e81f10712279c32286a30fc61cdc7168944813718f44d782ed14fa0e240f888b1116a191419c82c70c3e026c5a3894f21ae47147d2812d07ea158a04dc63d03e20bb453e89af0c8a0ce431f86390b321ef451190430fca1da404d88ed1682148c0f886450d3a187c30486010f7d23b631e86390c7e0ce40f889af05da29f42cc87bd1446026c32290430fca1da4300879b0a3e191434e861f0c121efe1ca92310cd5026e32290430fce1e740fb8389036a4b243df86a71682026c04e82850b7a2c7c2f48ed508ae10042068b088f7b18f40f882ed14fa26bc1c48645067223b40e187bd16823a142d892ee91db080431e81f105da29f414d85c30b3226bc1c486450c3e1824300827d013617a482b851f0fca1fa43b486fb0cd60c8418d810911da06023dec1b503864b245a042ed8c7a2b140f8864506720bb47ef87d11c1a3bac34f85b90f790bb60f886450672187c2c48fdf20421f441c1838b1c1a3bac50286091f2a0bb455f494f8c8a4b9c84190f491db04dc4a248e78c7a2b123dec9ad150a25fa3beceeb15dd1d4e326894e8d4b3a1c3524537870a0d020f8c6390ea62bf47f981f10a6e1df453c86391586277c559899d0f7a423a3bec33914f2162433d84d50c72187c3be93271586277c56884c115ba102c98084091e6e192c1b3878315de29bc7418a8514211df63be88ed16951df647385970c721814208899d07120e2c537877d142123b619c8fbb14f114de0f88ff3067229e42c488e70c72181429b8ab3142e0e0c7ec8a6f070e284495988ec942f18e429b8ab3067229e42c4932715a21304476cebb15b914de31c833914f21624473861f0c0a180c2e0843f1d8224745088a6f070e3d6c4ce44319b9e32c412a8dc483e318e4561833914f207c44764217829242b4102824683e318e45508ff314f2239c19c8639042e285c3c99029033a0ed43aa85890cf6135455989df0b6e100c2cc9275086214dc0f8807f2656284250bc79306723b9428f88e70c7217044ef91a505362cf229bc5b909aa41947b7421794f21e4c19c90291dca07541da87550b1219ec47385d109aa18e410b9037142e42643aa8567085610c42d883f7018214dc3948460a133101c847c4c315b9285e19c8a790b120ed43c9902909aa19ec10b8a16a0cb0dcc9858a6e842f1d542018217242d40de2b28216a03b0e241a04ff38fc61b1c19c8fdf14f13c5e0428c449ca31a94351855f211d38560fb85608f7b48ac48e47538c3e18e419c8a79098a132c56e8ab30b124aac56144099f0a3cda202c13720561e1c3658ef50fd21ef42fb9042855f16e433e84d50c9a119c82187530fce1f943c9930d0f7640a47728409080a07541574e078fce40f24f4c469076a120a22ec45d086602fc2ee4929851a11742ee48e78c7a239c31c8afa91cf0ce47ef88e713d216ac3e88e0d0d4a18e44ce838311ce3bac31f8639207a28444948aee969718e456e49ed8b020ed44f68fae968b4cfc3f14b3d94222c8681e899c951b19347e44a178c722aca4d4c5ab0d49239e31c88e71566132c4d448e7867229e42c489a90c72187c50b92ab11cd29fe29087c694f318e431e8afa94eb14846f84a178c722b0a4f6ce9d24c527a631c8af4935318e457e495f9dca1ee43474929a3ca2b8a476c7d91fbd239e2628adc91c311a42c49104913f1cdc363903706810ce631c863f06722b9a44ececf1c7a385219cc63f06722af224bc5c3092d0ce619c87d11c1a26a4322927313da426219ccb450c3e227419c835d0d21227631f8b4b16890ce64f689a90c8a2d1431f861f113a227c4af890711da) (q (ReplayFast.packedGroup 6 0x1de111807693030e2c8c3486590c22194030497f812602642cc806e8d37168c34d490582624142477cde319de11ec6f348ed86c212da473c407096523861b381f5070e17c62dc85f08f97168c1bb820520ea1a6a3e1c59106e21a3a3dcc6c720191ed675b91268edf16142d782890f6a487a2abc64d1d1d107600386870aee1074941453786c204ec7f7443383ee14da216c4330aae10b22a6c4db09b215323a6cfaf0f7240a22f8ce790e9a17c4850474d9d1e17ac73c46f18b061a3a373c633252514662c586290d1d0e8628e8519074246f236ec1e903611abe161820f06b518f66558d8d02de34b2301cca502de34922d9c6991d5a176a246c64b2215122e31980f905bd0b160828f9905890f462c78fb0875b0dcc90982b7204e453c7c4433980da00820f8cfe70965026e1b9809a830b1a1c92b413da3624b748da868e81b7001c017802d05f10366003929a8137001c15b8d790c05001e163861f067207c404d86af0c92119c24f81850cfe001c2c48fdf20121f643eb87d10f261d943b987691d9e1dbc23e847f0cda19a479b83ad01aa049429180d909163b5c1e886dd0219036679b8467091640ac1e881390dcd001e0f883390c7a1234003852915ed001e246818503e21abc04d80db067218f430f82c708ce127c32486690f861d3424787cb0f261f1475b84d50cfe424c445899f15ee16048778ed709d20eb406c8193000e417c2658ab4800f04f409f8006891b1ae406d41858de22384282833903e21abc04d849f091a1cfc0c285b31556162406d86490c7e187c7f0840d0c3e19a487a851f15b64a642cb92da91c318f456c8adf0672162430f81f101361924357849f0a46440a2d9c1f10d5e026c24f84670c92036c19c861f0b6623843b98769091619a487a83c70a3e4a6426286b916ad238619c88e10b12187c4da48e181b618f446cc4c515bd06160c28b0e91af14a42918aec911f13144ca46638d02198a04dc0db0136223c2649322911f036c26480db0d5e0ce4265861f155213144708ac88edf0ecc29784e68e7704fc81785fd09611abe3788abb0d5e036c19c88e70b12187c264910915711bc626280da8d5f2a9c26580da8cc704fc2058e150e761e0c8d790388b6719241e685b30de1180e301921281b7026c06d8ac68683097479583408c73166481940db81b618e431e86c081b7036c19c888f09460ce444786630fa23f7a331c76f0136198c0c28b1d0d5e036c46b84c11619235e3e384c316051abe447866301b6026c0f883391fbe1f643eb87d10f261da47678ee51ce62c445868f37098e2c0a331c6af0cc622d61d484d08cc7026c31e8aff01b60ce430f86628d5f026c57088b50d5e036c04d81f10672223c7ef87cd0fa21f147678e732056131c4dd813912a522d619c861f11c2223a357c09b067218f459589ab1fbe1f44767902d1275198e2c4932d09cd13462cb92408947128c77242a186d2248206dc4d10542187c19c81f10136223c06d81851fea2b1a298cecf1c9d036e29885230a5e0b1c58e88d911ae2d0c1da84690b123ebc78387d90fae403c3c987550eca198c8cc905d13d211f406d80c1024e3d8a268c33903e2148c04d8af30d5e134404d8ae08f370e147ad44d1911e0a8426881848d5f026c56346038d5e3f62252c57b08690a861508339111e147c04d8603158e2b847ef84a50fa22b5476783d91e6e2ada301c33903e2148c04d8af285430ce40f8852301362bcc300851f0542145c2de860285430a84301c1f1013618fc98b45158c923eb2150c63f223e104428f86030c02165c2de879b0a2a17a421c81c32226089c150488f8c7a026c57f44d1867207c43ab809b09822b52252c09b03e20ce431f86011fbe1f5c3b48e7325ea4c5a0c2c63d030a2a8a242c5290b5e0a2474d418581362a9419c858903e2187c2e28a97090a12b40c28fdf1fa24aac3e88ecf205604e449184d1124d12162628a9a830b0ce42c481f10c3e18042e28fdf0fae4b0c4d289a709a24aac4d14165a17a29aa041c1850106059207bc4a501ee12123efc84d105a1f7c3fb47bf86ba3cea3abc49f0e7f0ed47d78fa71fd51bc629190ec8ac7492c251c7b91f5d123631e8ade864f148c3d842ed821a0ace19386f0855f3cdc71d92ca81370bb431e809b133d001e159800681370abc04d848d0fc63adc815863d05da04e448f448d8ac61232157c4a305da0abc0f8809b067218f439f8a8f150e253c24f84c115051cfe251873f0ac5128e24684a30ac70bb40f886450c7a3bac34f85b915e22a1450944a385da18f456f833903e21f94176809b0c7a18042b185230945158e3f287691ce6158a39fc63d067207c404d82ed0fca1da457b85291ce622d2251c56325ea2bc2246c2ed055e18f45384405968a3baa176c1f10672162404d86450c3e0bb4251848d1fbe40843eb8383080a1304566448d83e20ce42c486450c3e123477587570fc9128e176809b03e219147e483390b12187c7ef90210fae0e0c3ab8ad885db07c432283390b12187c176848d87064082176c09b03e219147e482af0672182417687d70fca3cec34f835d0b6e16e424684c314063e54530448d94ce2a1450442ed8c12026c0f886451f920ce430f8769080a47741768b450d3d0bb62dc8a0709822822157c1f10c8a0ce430f8609055e0bb42c48f3b1e7a) (ReplayFast.packedGroup 6 0x2d1404f8b430f46258401e80dd176e00840358b7f011201a4126907d17d24adc5414b43980615c430c84d90ad6137c3028b42813f2d143df8c030ae2186426c856b09be181404f8b438bd241f45a182f4813f2d145e481890f7e0ccc5d98155181a30545f88bfb16d6076c179809104662f7403582a3004e2dec1268033200e027a5a1c091002a2d0a5a2c775020d1e8e8a489610f332f2460184db17461e6425584871ced1dd65a28c028e0705a43ba46df825604745cf41c796ae301a0c4c12b02522fba034c0331792300c26d816b0112062412686fd0e061b7c84484412372071c76c802717b201a45ea41c7838e1e8c5e7408982d6022404f470588861c123cccbb7181e2e8c91f8c130f3230225b5c60d0c0a19e489d8b0915e91efe3df8c028eeb035c3ba4b1d89b2136c58e4b5f84ce183430c831e96b70bcc89c4b57982212245d04b5586ce1a3a5a3c46709052d1602e87f2867300f4072833896871fcc02e81009683183430b803d0082127259fc03b203d256e01d895a8673137c26e802b0671099e0ef82670f452cf61358fa2966308e41374b1d83da179c2a541b7839a06da587c87305c62072586c523167d25b64b6816902d62dba4dec5db1d321bc24b6cb9d02ea2dca4adc02d09be137403980df0041238e4ad89bd11c5257e4af836f06c22a4a4afc97706c6242a3b1cb1115f10cce19983f907ee302a199c76318250cae2c4862923163f7a150cbb716a62e6214fc2eb226d08665868bcc825f29cc1508afe80c3018435e821880c3136426d812f06422bac57f8af30b1218a4030835d053e2bf4195868e853f257c33b812e80c3225457f889909b22bac4af812f043225b4792832f066601845258b0f053e2cc2587c12f12da0cbc5258f2515fe136457583210af215ac12189e3163a389a4b6caff09b22bac314858909b62bcc097832115fa3f847cf495f961e30521eac32f06f90cae7d08f9e853b09545dd412f93422cf485286190c1a0c64490812f0c0a25b417c829d07aa3c3c587821912be0dfc5398395065604dc1398bf317362dc40b78ba4967b04bc30c86051bba25b20f1c1e3038925b644a812f053a0f547878b0f0af215ac525837d070209144d0895f1c822e0c4b68b8101ca44aa4b6c92112cb05445cb495f8c1a186426d84df063242941a5838d038a078c5e68ba302d22eda2a6c7470fae389a1eac61909b2181417a8aeb16822bfa14ec12f0eee0a74302861905ea39045c28a4a853b1ddc0978b0f06ba0f54119829d06e63904525857709b215ac26e896d0a9a25dc4af892f22ea10e24afc4d912ca1624316895f128d15362bb84d90ad62bac57f85890c523ec43ec879309ce0ea421c8aa512be2b1a14ec21907aa04bc14e43d58eee04bc30c86051bba0e020a5c05900ae1532097c219025e455489c8b44825f06740178f0f161e0864306861909b2137c3028b4305ee2d1c3bb81e5025e03740d8814b1d420a6c3d18317167a0e547af8ecd00e60f5457f8aeb026a474c3c68ecf16972b848938ab6968f18645a1819d1e1e2c3c10c857909b2137c5a286dd03d2430c1ac84d915d62bfc53991d30e8e1f5c1508f3a968b15c42b585e896870bcc587861909b218145758e2b15fd0a660eb80c305312d062bc856b0486292c598cb3113c5052e26c84df005e07940a581b0967b1ddc30c860522aa08bc85882f6853b183430c829b053a08cc3d1832b062d2cc61b68f26963b1f5c39687d90f2618a42c4836d03462f6c27582e108f62b1a587cb0f09b22bac26d8af30a462bf2587c6bf04311dde306861909b6137c18c877721492c365e18bb8865715e42b5908104890aa62d485ad164d0866154832115f2136426d84df163a2c34197832b0a8e1b0457e896703622f7c4b389e309b62bcc32384d915d6188c2d48581163a15c42bc8fa921d206d41428289043228545b5826f04f92c3657c8b1d05522c344b386c10cee3052586ca4b177e2c7426c8aeb09b6278c0d18bdf0cee151a584cb87182927be26c84db00b2015c2a542a9961e136415484db0d76151a154c4d9161e147c30c84df0c0a0aa436e8aff13de2bac4f1862916120ea427387470fae389c79d8a4b06ba0bd2584c4d915d615dc2b58b088f7f136426e917485532bfc57c8b0f0552136428f85770ad6160c57587bf16132b1c251843515491efe314851f0af213642b584db07520ffc273854b0e8e07a43eb87bf04850aa626d84d9161e2be42b885770ad607b47898b0900b20ff41ff82a908ae259c5864b0f89b62be45668b31161e3052598c4d915d52c7626c84db15d614845794b11942a0a244f14b0f8a5214845af4b0d886a2bac57f8ab7154a27b45634b0981960a9c306861904d6099c18b422f89b2137c11781e503612c0e5c48c14959b18343028678951f10ec1e24a8783ae3d9a542c0e517a10f562b8857700ba045c1ea845695072cc45f24a7d83e63cb253cc5c31ead0abe32282ae8f6b1ed43f14a238b063aea286ceeb1d4a14323d8c5210f61285e03f816693cf282414489d686af4a1c1ab49bf870217ba2a2cf871c69150e2358fe480c3150c2a280609373100c87149b58b6e4cf24d7c16f1b3e110c6d149ad8b92070c1d09030935731747378c5a8c6b18d487b49a78b4a3b6a4d2c3b51e2d268e7508687000e187423990fb0041))) (q (q (ReplayFast.packedGroup 6 0x2214416881d0c8a16e42c88f331f89123644288370b3a3ebc713881d091a08148ac835d20751676322800f105a1f447068563a08620422a8c00f0ac61f4470685511059158e01884fb1fbe21ca2a8d03d102114f61c3903e89ff00bc0189318891b165c2cc881e88f318ac2c78f851c9d10e674392f280a738f470683891ca1003e0298f29001d10168e8885a87f700bc018859d0a05058e2d585da801f152c029800f005e00c441b863302c620741fd8873067213ec31b85010a0614f4446887d0afe21dc1b685ab09190fee20283fb1119101640e84e1001e0db479d87d90fa21e4c7068b0f0a3e42f4775887687f71aec0294163906e014c0078f2f10fa0fec439816310ae169420286bb111910162c0802b006210e4206841110b63aec43743fb805e00c438241638a9600b401883b50fee03e467a40db84023bc2029c54b07f6058c0078053110a191401580310aa210147e487d90fa21e4c70692e7136a036c28f90bd11a6231445391d111420ed43ab80691c3622f41cb884081b7003c02988850c8a15443e88e0d0d460e0c3eb87690fb21e4c1fd8621080a13540b182130d1619f492f866b0cd20c8423c87bb0556477406d878487f7003c2a887d11c1a3bac2a887d11c1a13fc1fd928d10ed0fee442800f0aa21f4470692e707f6147c4da87d70ed222b446688a51ce63b2c45c455180a6058c2c888850c421a3c1ae85ef060e1e8a27fc00f110a4b9c43e43fb805e00c485e88d3119a0cce2ca84fe82c72074797887d0402003c02988850b56160c0b1915906ba45f20b1c54b00a622142d2859f10e6158c42b414d8b56160c885405380a6215c0158031086d014e3df8053029a013c028804d10c9053619c800f0cfa058c0a683fb0c8a18943f7805100a6058c0a683fb067200b40188333107a230c07c86c9076a208479787750aa233da199c00f0c8a0ce433e800b00121fc441f82dd0666214a3f8ce4f0f021d943c187930c4a0ed42c58f8b09ce27a428f80f9217a21023f7c04f009a014402988010ffa1fc426a83b508d2393c9a087810eca1eec168848287f70ce44678845119218bc1da84691c9e1e043b2848301f220120a6c30706ea002c004814d06721fdc439802d005600c47a04163867200b4015803107f6233c40283b519ea31140b180f9010a378c4228379104d0fee35e87ef056a036c19c91e509860ce42608053101201441fd47ef86721fbc1008f2f12ce168c9268809103203e43fb4819907e210c91c88388fdf013c026802b0062014402987ef103220fc4d287f08fdf00b4017803110460ed46db8cf5034603e43f74823805a00ac4118801010a03e461243fb905211ec24f83fa901300b40158031184a491467a47bf91ba22cc41288091166237431287bf001e191401780311e5e236c973894f0fca23443b4859f266219a2414c02b0062490c6f947bf8f7e20a2404c8dd11662024412c49f1182003c46e86451166131c26088a9119616dc75848098056312a3dfc08510111e8e713868f06ce20ca3ccc0351efd1e1646a882510821dee0d1932e8eef418415e8ecb038619743e74775918e14a446147458b061a4a389ceef0aca1cea386c58f1f251c2e6a48c8f1a2d003e00786b711291c1e31585832555055e66f81571a950d0e1b5813b06851c1631b8ff88dbf04a4675400f912a003c44246d3879a39f2007c6b910fa152c00784c9099621a48df885b1f5621da2a5c04f009a014402988648a4b16242c88822895713543c287131ea50fee45e88b9114600c42a588bf08b229d21cecec51ce50e5e32f8007056a061219cc63b26350cce0a39060860f001c15a8d78807f00fc01e861b0c1e0c7a133c3fb0739034e865870b01a5072650a80ef871227f2035c6830d120df2021c33301ba185c30c84d909be010c06e8bc501ba02cc05d80c716e62ef459e8b5e80872f1405d80c716e62ef4035833904de41f40778213072e03745dc82671776063c02180b3058e0c1c0e44397a26e1dda19cc02b09be137459f43338666030406e8bc4866703745b043078e1a1c1a0c6c397079d0626061818c80d3300c26c84dd0ad601a42bb8a8e80d32f2403480dd818a3032034c7bf00d23052044c93d12820f34498406981121364601861700d2447c5e48b950f7e0ccc3068c11172e301c012803903122ecc19c849d16ae03720c4c4d9180601a488f8c0700722e5c0128c11181a02248a6842117922e543df8333031212ac5bd874521821b4c0e78bf1060e2f8a255c16b0e09037626c84db129603744a4418997422d5c2554089980601a426c911f0f7e2f24044818792ca2eca044c6170c1a0ce424e81c70111037629285230ef5022660685710ad62e5c0af8bfb266e17a45848ace80d31dd41848775020e02245e482eb00d2027e5d9815517f501a62b58089228e1efc1998bc90ae2027c2f4818900d22f4c36f40698ae215ac2f480cd228e2f240348187179e0374035826f053602a206ecb7501ba2dda0c3c267060e061c5b74189976e2ebc5d3812b004e075406e8ba904ce2dc40198f1a81bb009c0c4409f8f7e027c06e8bb6831300dc78d409f8112451c3df809f01bb49f44b0409f98060ccc5e4803109be13746098799025600f406e8069004201ac5bf408998061efc1998bc90062183426c84db09be137430286790312) (ReplayFast.packedGroup 6 0x3de31280f69003156481b47fd8b563a7a3fdc62b25551efe31487be8f3718ac3cd47b38b821eca0a7c459029d1fde3448e3681df0e2c077462f8b222d521d0c57307411066312901687cf18bc4f4418d87ce0632018c41900611dde1c68776822b0b0408a47f3800e3ffa3f8c0071fd10bd600382f485f7001c17d42f7800e0bda320c0070c8113ce00384f28fdf001c4ff4739870a1ce23f5c00721391f7e8cf8e568f7f19ec80447b3881a4a223d1c597212d1e1633f8e7e8eeb19748f047418fe61d023b0c0071c551d6633d92748e7719f490b4735800e1d82382c62d236d0b7633f82dc8e0319347e745d38cfe174a374c62321bd18fe31f92248d6b001c87545f18b0a498a2f3c2f32171176e0eb87008bb308c48d145bf933e26241b389788b770dc41b6890086f30de41b8836f138d16767149260867b1b1c39b82ad21a2156419e427f8726172c13f456186ee44922a6c31f062e03a48ef454b86ea17ba292c5a11cb9142600492ad1dcd10ce09b84328a0b05ac63b4501a5ce3cfc86e44ff82e605ec68c44cf8c02181c24e44859866368c2138d9c888f0dd489244059c9e439c77240d3831e034a1fdc455089e15f21a6c37f07020d3417cc00705f10f6e098916105fd0de683c88f2867319242d683cd0a4e14243ac8444860f19143258b5884a718843168a5284a319c433a86da849f00940118c2084370cbc00382bd1f020be41b98e64841b16b43c4875b08b23f1a0a7c4030b5a1112056c25704aa371a053cca3193a094c65a40818b0e07cc144821c80fb0204148821a80a300640a7404f8b4a081c0468244809b19548454031841a029c03e402f991635b412a8d748057165429f91a8801f18ac7c291ec801729647a5905e80130ce444a800b060e0d74004884d001e20b40fb85db005618a42c4868f0fa23b3c71e84c510de1cec408402b80122134005803100563fec439402b801600bc018802b0de621ca015c81d0056002c79485db06ce17c42ed800b000e21cc44285950c4221f434785af051214043ec402d89960f6a015c5db001600bc018857f0de61492004c339112a002c0078007005a00bc71c83731e4601340048051105a1fdc015886f099e02b442d8811049e0274027402b8bb6002c79488850c42003c4168007005a00bc71c8373103a07cc2c887f700a20d7433d802b00621a3c3ec8717243e215c1fd887309aa12142b0840510f9093e0058007005a00bc71c8051001e0dcc7918d7e80a3002c003802d005e38e41b9800f105a207414486b910f9013e016802b1832057462a400d992e09546b9400b86f222340068857009e2074007882d106e002c28f87df09fe1f74439400b801621f42f8800d106e0de42d7888d10ae18b42c1804f103a0db414489bc809f003c026805100160a9c1bc8705009d0036282885b0be213fc2ed8585106e19ec316868d08b216142dd8403009a14142a58009001e02b441b800d00a21f643e8875b0f1217742ec851f04a2111c5bc83c70dd24a6412781c51935094622c8585005a00bc12b825104aa1ba45f08bff17222f5c18082d717d9145e14491c28a0b132c2a544ff801621f2199c17302f63442027c37d2451002e41b8339112a0144027859d066a003c005800d005e00c42ed833310e6165427f8503038a1804304831b0992045a199c3330a3e138435a884d0bce178c282881d0a9a2c3a282c02b005e3ce2199c50506662132282c6590b7e013c005850510ee145c1c782bd22f20c62282c00f001a014428281c50d150cce19988730d6b1624007882d1de6003c416838510210cce017803106651a2e32c838f1e41176e1bc888c8b3b0ce435a88948ac70af418f454b86722252255c1f303460dac110448d800e4332212c0f91a010de619c86b311290ce633e800f009a00bc02885f10b72152c24682a7095621f41bc8387109a3ca4754881d03e60a2419c43798be2152c24684ab10fa16e433e8379103a07cc1448f2906730ce4439800f009a0144153802f106e068c2128dad06d61fda212c35d0d3210921bcc5f10a96123443e800f009a0144153802f06f248a4754883706ba21343d98ef50fd626a2255c8850c8a158c3f38789001e0134028854b054e123419c85f10b7200bc43e88730b0214a42ed8289103a0de49148ea9106e21341ae84aa8ac7158c2f845018f1200bc01892950a0215fc8ed458d800e38e2255c2ad2145109619c8213001e00ac01780311e4620dc439858d034612ac61a8daf0802109439a454b8d7a1236246888c86f3003c026805106f20a9c914448d8be2152c24685d10d161c143ba83071e520d742ce88608eeb1a2c3ba848d0b561e141448e9b0a3e1e8c3ee87bf102e1f7e017803124d11efe345848d0eea10e481e47a3891a1a2c3ba8439207a20323c2c48d0ba21a2c2a5870510391dd630f862b0c520fec4564705801e0134015802f00a2169410282a704891a2e2f88f33091a1a2c3828775115e10e4891477590ae12347d787d11c1a26a2382c6210c5622ba345c8571e521a2c3f186c71f5e20ec1e887fa8d1726a424645f1801e20b22a8c0f92459152e2a8848d0b06003c4188851070e152c779835d060e20ea2a5c1f70be11236246854a881318ac20444ff8b2a13fa246c87d091a154600787de891b1544246830706e60d742cec62b001e)) (q (ReplayFast.packedGroup 6 0x353c6e580d31b79089611a82249317262c6d14b599e9a334c0a98c2496af14a45204b5582c230aa0adcc3302b6352a5a4cc2902ba333a5a2cd1d1b3205dc6a540ad815a029a5a1c9990a42265a59fc36106de29c259ec15d188d2cee046808f22f509262b585790491089e11382370af92c4e6d58c4d02c237a2049d17b01252c3e6d58de902be3402584cd770bae363a547c56d1dd92a2e2b492d4950b2a2c5428cde9517486c0b0815f18492a1690a8c32950714a42938b1291bb36ac6b481511a01046e46e811a84771a1436d9270845308a411d4a758b4a10ea535c15d183d294e2c0862321b643d2505c2151415235646a89de855316ac154423d871e41a2050c23d014128767a48ab49403160c87e80398c5a1bc201bc039006e00cc64c49ff8b36445a05fc0250052008c61140b7816e02fa4f4c17102de32ca465c039119526b60eb81d119c5046e08d8cc5023e335a063c9ad228a2b9a05bc0c3016d02fe05b80c7017e30c24dec97d051225e24b2cc971a3e05ec6cd48b992ca074c0ed8db8876f22e41db44a58ade12924d6c529227d26960bb8d46931735fc2eb8daa918b00d44c544ff98ea13fc69a470b818623121dbc70b076e31ec0bd8d029347233c46248dd82462372467c0c7119d262e01b803318d125966d981d51bbd25861f783f707d233dc88e8cfa91a302ec0628c52836f06dc46846df912a1b7a08dc1250246046c68941b7836e05ac0b48c4e836f33140ba8c52831f063c0db48b9876e22e40b9817118c902de05b80bd018a30ea05bcc2d018235ea05ac0b7127a02d2470c8e1192124f606080bb182d02d661880b5192102de05e80c5016e3072470c4ff1b2d2376094811d198d141e2838a1c918b42348438ca08c2b231430a8c4e91b7267429489968f8f29ac53087c714c918a679d86292121215642a89d091ab0a2450848d399b6332c0b78c5e9193048c46448d198a233440b78cc2919f02e464848cd87d237fa465c03318e52326093811b1a35231e08e812b199923160b781731991230e0b88c78918305bc0b98d388c2b05c462c460b8c2a182c18c42e7800e0b9c30e41cf839e372c0e88db2839f074c0eb8db0839723040e781d90396370a0e7c8c11b76073c6e648c1839a076c0eb8dbe8567046c1598c04917f36948df8f9d003e445a45ecc8d1a8e05d468a48b99a1635240b78c82876f0edc0bc816d02ee319a1dbc70b02d605a463840fd9206237c09f8914800303f423d800100060eda459c46b1f363bfa457c63320b522b62078e9691530804453c4d90b3e15f2452c5c92061228e2c888e09143037c8374895824e04ac0968cd6911b15dc2b88456911719ec95e4885800e3fc243ec71d209d21de63e8d4302de3412439d0011c42155a3b8cdb51bb20b5c67946ed879a1bb43b88e7c90df366467981511ab121b60848f4502d205bc6424869992235bc12a8d7a90cf238c4c54865827e4a8c81745db8252176a068c03501a23dfa42cc13920b1215e27283f316910d0e07c8342883b001c15b83752325106e20d841c905f0ad419782f88ffb1484171477781be051a3b7c6230e8e1da4274866b033a0c8417a456783e61dba141c5c904160e340e190610eee3ba4039828283df07a40f782f88873163c8708f3085d310e497141af85d206ba28ec2032319139e83f91770bbe147222dc023017e3b62211c5850f12108c2b3433d86c60cf210ac5290b02188c26a882f10561ff42d686b3142a19f432288571412102c96587e7129e2cec3c987890ace04b427384e92622058c1f881d1042a116c1494857940a1acc50a84c121a6281a3feca030ffa132c50a47fd940614a450287fd098e281a1dbd173084e0eda42aca9f0512280240bc4d90c6e18722fac5eb0bea205a428c59f2351213615a82f4908b135416c82cf240613aa41ad25920bd206e23f866d01e20c8417b41dd83ba49b2216c0850eaa1c5c826842c8fdb0a248fd467f8cfe4ca204bc09701320054824476d988e30e42838c4c85df219444182ef10ae21c43b687ed10be18ac7df88508fdb160c35f887a8edb1fd41b7836906e220d442583ad10351be601380290b12211229fc06d02890bbe441886505de1fd41ae836f06d20dc43f6886d106a212c40d82b724263b340a0865510850bbe441886510be21b431582ef10aa2134261885885df217c3fa862b10ea008c01480250982219c5a3876d0eca1be43eb81671e761a3c09a88710b06130c719863710f621643078475101a00ac29f83cd05de33e2426c58f109a3a74347486591161aec441486197a60be242dc7c71d4a3daa42bc02700520caa429c027005218c4275485188d249aa426c02300524872422c62909d500260048a84908700244d1441d801210722a2c0090a8921060048a8a907f0024811483d80124bf241dc0091f0d082600482089073002487f43d780120f5a41bc00923cd1f4e00487d28577002415d48338012441a418c00921f120b6004907088df002423746ab80121aaa3f0c0090fc120a60048eaa904f002470448258012387a411c0091c1520860048ec6903f002475a440f8012103a010c0090041207634486870291206661e8dd5084e374a20fc07b083d205e7b884b0902315642af86a50d192036239846d07c5043608f810c901318ac7a843438c620d0a402c65d1359) (ReplayFast.packedGroup 6 0x4aa23dec8c70f79235e2bb88d698d708b411f857c91ab235457a4b3b886e103c59d478f80d22e5c5e48bb316a630420f6c2330f1e07b499a4c4b9896054c6d3415199fe05446b348c987ea0fa46fe489599f205446af47bd91921ef40908cc487e722546358e0307e637ba27cc4f90c8122561fa8c6e824b35f43338d808247048c44a812497df04ac5f741259b1204940948cdc98df0fbc1fb8df498d70fc41fc8df098d30fd422f8f0b095106668ca81df033506560ca819898cf44dc083913124c912a61fa84a88da7193c3694c659bf2122469f415d99fe369c0ae8c4a967f3e6408284751c6527c655b83cd15e5279e4f38ada939317d480a47c1967e28c41b48a488f4f1f0478f87a68b7727c42dd836f139131360a88c628f5b16043d644b5989a2bfa235c46b0969317e324849f21e91eae3d58f6a98bb19147584c5ba6862b5a62cd341158d31561448a0498a3015408344359f3a10d42098e6300b2391a61ecd7f1a9e054c61e4c4f9b1648dc6764c3f99da362c0ae8c3e87bf055c1a58c42803f007c1ef4c4d86de292a248c2bd09212c9e85e8b26905f49fc4174c49854a3872620c5c924f127c652e836b13e130ee5058a0e986b0a245034a0b9416284210fc587051207cc10f4a538a52294a618c6bd15f11a863268ad0874b07dc1c386a081d303a41d24c2d8a4e2e9a159c0f905651b9e30482ab0dce3fe2611c467184530963bc84a88ebf06d485f44919b4a12443af4c238d020ab4319909498434ce47b54c1d936a3a1c83341ad8fc61b1c0d64c19833a01f2248c1090921305e8f7831e90670dac53e46518a520b8a01fc03f1065083632885c90b0a083258bc0250525222e316888a8e53194431b90e48a732c5c6cf444f9b46113c6b1446387ee14e43948462830f061c5e44965979225945d9469b86ee1a6a161c20f0586066a5b0c2bd221922ce1e688b291af1a1c2b68573082248223dec8c71192337216bcd8b19be0b5c6b54629818e2b9446b8af483db07b433c452f8f7a2b12028c7f300a22d821d9c52f076618a2601cc031915303e2b685730bd105e60b981791a95302632a8be0980b15bc2ba85e8980735140bc8d84826319c433a813122dd2ffe0b5816918dd01de22a80cb0bca01da5fec5290fdd2f160b08c28970f2f145c392a09737167c5cd4bef824204b46894bed82520474695426784ce4a9c73b4be98b424a3a5f2c601230528d64bb85bb11d128ce4af8a3506d22972484c6730cde187247fca3311fe25bc1b1890897c7070c18a43ed87da37da5f0c00721651db6011876d10e92f7e08f8d1a97b7369c6a0816f197d2f66310904a896b16ac97284b4970b34746cf84891b4d27860b78cba8f7b1ef44e9437986f2247c4f0836b14910d9e1b38b8513960dc45384367920623941b3891e97af34c40b78cae90af075442b4203840600825eac6871da52f460d380d8805706740154bcf8b323b225b4cbcb02a62da25a4cb491a3929ae5358c94979b05e40bd8d0c89cf13d40ca84e69787341c63f816f1a892d165e18b44978b2f140b8816f19692f1669b817318ed2f0e5e1817102d235625e1cd0d02da34da382c3850e092efe034802900862e8401a811f01ae3df25ddcef5232120d609d883497733a4c7754bb78b2e4ae25d7ceb91c621a42366c58908110be617c838084473d64111426d8b061b32130c26104da15f25d4cc6704aa343a49ec0e520dd233e2368e328dbf188474d454d8c3615320efc1df1d4d048e09186de8c53162431447ed8b0e1fb211ec6590479030e06188ce918f048c4634541818a24f20d7c1e7035d06ae2a081aa801300ec004425b8b5e096a29dc5930a751aae1a886aa8b6718ec2d9445d8b0a117241bc38d106d082634382089073050c41c4333993e0ccc6358171191125960a98b6683932cf40a440ef839203bc1c28a729187259446088c290ef01bc43b46938d2618ac9674b3d8d12409243bc8771c8d1eb63d684e8962f2cf467c4a8395062c5a2add0a7228245b4137840d0ab52e9e74887ab02c52dd68b689a704dd05665ba815919be0554669415996ea057c0ac4b7599de364c0a88d5696272ddc5ba85d716252e965fe815517692e8e8d18a8490a3368c67e815d189106ae0d588508bbb433c2ee4b9f8b02161c4ec4199802e06643e44b1b833a020258bcb1b162d2e761bf837d04720be25cdc1a90a052e065c08daa9733160c2c2892c972311644874b8586ca0da44f04b73995a05bc6974b59a2722e144794b55873e11da4d1cd65190e110c6b048778b4a08b42be429d853a2dca21ec56908791c2e38589a28e7311ac39c426b84d63a520adcb5502b6364a227c153189101de227807690db08cc90045058ae612fa12cc87704b205ac0b48c6a84b332240ba8d1082af2d640ab42359ac633f40a88da2815b08d443685051e89029e05680a704b237425c4c38106b12e1e68e817b19292dd66e78b751afd02560368094970710dc00c84131fed2d565aa8c4102a6355a5aac15516a92e06680815d18992dfe5bf8d7e94d729ac6314b7f987a05746744b798ad615dc21a4b09961236525bbcda31bca05846244b7582c230f25b8c34b06fd2dbe472828911d5096612c8dbc96d70ad417b415982b2352a5b0c2bb05ed2d7e35883b6919700d4465423590da3432069cce91b62))))) (q (q (q (ReplayFast.packedGroup 6 0xa0c57643f1991a0fbe63e898887cb3dac48743e3a0ce40ec8298b0687bb3d544df43d58c8a188470b91cc849309244c8437192f20dc44cf439d8a3e0e7214ec6a3207a415c14e427d84fa1a8a1d2c5ab0d4a1d12198c64706610e8e7dc9126844704e443340cb9d2a00040658222866316a4974430b845e2482184cac301f2291a17dc30d25fe0e5217cc001056e44443f942f7986a275217ace9924750a863228752853b1934512427d8c8a19344db4249933a127c4c9422f91be0e24481421980020c2a0f6c00125ad07ae00090f6838f40f477581af91d60a0c48c41878b5616dc49b414b933e0dbc4c140fb8712298a06ec5b90749012e307804a813f1acc61840978c1e1532034c2b7108501863188844809711d441b404397460562004c38910e50006000806907522de4020803d1682071c004400180861af44b3806907522de400084db09b2151c6068c15035e012c213809716cd012e00084db09b22a0c58a8b0d1631010e10c86b900c2010c124809f00b2017403483a916f22f24608812b01ba2f4c18481ed009503760348b9708f6061a04fc60d0c32184c26d84dd0c0a0f741d1404381f6301c606806907522de45e48c1102560fc410c86b90ba218342b8861709b215ac5e98ba1038e12740a5827d008617a40f58bc901ba01a4014809f09a60a7c117844111723922021c00109b2136c8a88043179203740348029013e134c14f8b5b0882073c724427d8e062c145978b3320062cb20a5c0691dce130c284895b04e22dec5b38443084e2c0207dc069180e304410c86b900c215c42b58b9708f603ec0a585e9180e303403483a916f2061c06580cd16f6223464084431261052e6088069172e11ec1d48b790296061e26d8187124a24fc4a28bb91281061e0c390ad190103ee6088069172e11ec1d48b79043215c426d8ee70982130c28480fb01120dfc6408233215a052c8d2424989b6137426084c307c508660008c90835f000426d84d90a8e01a46088c15172e11ec0d741eb92920ed4493409f97f62f2404f816111422d9a07dc06909b603ec5cb847b0111052e000814a835f000426c84db166e000426c84db167101960f5908a809701a45e48c0d17662d9c5d0842700c9010e03484d92285002603484d9113622ac1da88ba8003000456680090086012c35d851f0c320bd40ce84d9123e4cbc48b404380861afc30686130c0a319a021c0090c320004566804b05ee2d62000c677000249f489b400180863c9435d80090002186417d824906f100060d7804b0cc201a45fb8bf516c600045c640439e4a010c004806d00d20ea42bb8219019a024a10cc5790ad6090c54740438cee1afc35d80091e4a198402185790c320d6402580690752136426d82fb11fe24644b1852104320a84609404380d22f045fb8b8d16a62eb2004c6bf001209f456691290612002413e8acd16b62f4c021427d853e00220f6c069075215dc8a58092835f01a41f783f11815002635f860d0c0a00240f6827d159a2c741f281ae84fb01a41d486bf0c1a181400481ed0cee30040d7c04b0cc201a46088c0d172e00045b340098d6e018435d804b0cc215e42b581af0f1e0a7456682f90a3e091489c83730662192c2d88eeb0fce1e7428581b50ae215e430c909b214a0e54004827c8663186426c84db12ba1d844b5429d8d760cc40d7c06907522de435f8661035e2b344f790ad0f1d06be35d867709be06bc03483a916f245b4385804b0cc200a42b884db065e0df47ab88eb23de0a745818c1517ba44f45ca885686630cc419783d4863b0e2c46f40fb97f62f240af8b968087010c03484db09ba30445e48bb317ba2fc45d083f103a60c7406b81690dde2efc07d84870e92301a04fc09f17910f563f08380835f08e40d742f98c32136426f86dd05f1012e1ea86bf0096320464d8964809701a41d48b790c26198430686050096303460883f50bb62fcc6339213012d176e8b68b7b00662f2409580dd00d200a40c38b97215a11ec06689ef1e1a2f9c0ec8c1487ab0f5464e806900520ea45bc916d1792061c5d98c0d18222dec04f8bd312da0fd4019886d053e2f9c2ed8bf087ab327403483a90c1a15dc2bc856b0c0a01b454789670d7e024c06689ef0cf20f547928242993b259464086bf19370c248a7912915993266072853e992f08c48784ba5974a2f2a506ca15140e28247da8a0c9923136426d85470c523052288d3130a221d246024c8f89764152646c139026e299a645c49b092a1fc261cc153187131b60948c6c990f0e5418792fe99071a1c72a4a8f80d20ea45bc91529517177c2f1806e832b065418d49bd937a266a120ca8b04822a3c74481b298db047c0968d1a82ef31b40bb81711a8931b6689816d1a0d2f0e5e18c6d191605d46894c6d82d605a46364c17982e0c6203dc07b097a051a640d133179131d602a905104792fbe12b8a6a934b2fbc63a89a51a2931f609d899498f700540824c798bc20892301c6031b05230665b88c11b3531de684816f190131d60b8816d1a112fbe6c68d2d02d235525f6c0b11c7e02ba466c3f707ea23325efcbef17da2f7c6c44511980a1444989427181be14fa0e2c27107f506560ca81c498e716849114bbd840a3f5a0e6c1cd023e1e6214ec29d177931c601480271b6d078e28981e298df3b746f048c78d12) (q (ReplayFast.packedGroup 6 0x65444688de832b1a0c21f837718e605242d1840d011e21dc2e3823904c61aec2e8869707ae1aec63983770b461a0c206808f10ee171c21f91ff075205241ca888112a6231c09d819487af386402d810707ad1496111877e832b17442a380c71ab5017e63982630d761a0c21f85d109861e7c02f889915c224841ca81491342088c0778d5880bf1824300808d011e1034341843f040a0d642928eaf028e41ec072805f169a46ac0ca48998f3e182430091250b46130c13186bb0d0610fc44c814902b244dc72082649133240c47588f312220e1c156891d1c86245a448c6db0a7d15de1db916105fd0f5e1ca888110dd077e55285ab0d76130c54b890d15362a842bb898c8333418c0cc8e7503be3b8488c831b07ae045a132c31b063239b41ca820104ca090a444cd21153d22060778f1d134121e632f88aa90d70ddc3cf460d8c1a247a433c3f507f237ea42ed27f1f0100ee01d874485771b747cb401180220aea101c01104052106008895c907f004459d40518022014241ec01110cd01a600880688837004420d45458022151204dc011013520ee00888409073004441f4831802220f2416c0111075082600882089053004441c404b8022012a3e9c0110fa5209e0088830904b00447594823802220b2237c01108dd1aae00886aa90430044414481f8022209a40ac0111049103e008882280830044410403d8022207a01dc011081d0086008802080272ef40234011902a224444c8013002200ec01e8041028e02b2020c86b0c9a21e42d5869f0fd21bec020803b007a130c0568b01170e2e14444813507062c0c0c0885d088634ea43cc879110121ae01d803d10d602b2582c157150a0d2c5c3486b9e8613044354891898a00440098147007600f45af4889808200f46328e0090f3004c0088b05028e1a1c26184c10d7e2054444889100262c1401d803d170e0e0c5838bd90afe18742de8878960f1ae444c4b05807600f4056881491231af444845dd8b56177209ec64502792c0e020803b091205bc65c4879808200ec01e887910d621745c283cd197205bc69d4b01807600f45ed487d90fa1f9a566d2271ff52a262068a888577001c15d8618951316942be48e18f82238448f49ef8b72155a470c7c115122382224c5ad0806116422445b78b6e02744f749e984020a6c31c90a71e0523863e088f289ff23844f484fe951f104c545c08d0875231e56e8ae10a022b5a446c921122a12dc481403180de00c2391c8c7111911ae203846a8da30fd439143fd87ea04b436841e388a23e7200fc3fd03c6144c00f4a8986c6240a4f0c9e11a79096e0f9828904b52a0e056834b23f1295e0668c96944b0d8c4794a17870e24823bfc8e315111c6e2e685c92371109e12e840b0efe1c6a016c4c9005906361f484271f9a06324f7c4490eb6381a432c58524750cf631086452569014e1c4836300a60cf43e887e31c450d7e0fa82ad06be21924bac5e10af9254e5348a6f0a0229ca150c2a112a619244ba4207833a16ca101c20704052736892911e937f1884881429d91c6242c1118a8884fb0a7413e46138c262652302c921122a1814488460d9242183448a49b7a0aa07224bfc363147d19e62cc867892db0eb452b4967871628224b1c9631c9d259609f862b055a0d8c347800f0fa2159485449638d961fa44d4495d8ca611bc3db42cd859a1f5a2c9c5850b2627724adce9120d6283a3d2d04303e61e924a5ceaf237647da10bc90d1236245448882171239252632188428dff17bc50742178b5631720f2c05703ca085a194c1d70dfe0ca2000c0011905071600081c492830004645493180022a2a495c00118f1231e00088c6924f0004635492580023e3203bc00100ed04c6000813085cf000417349098002302224bc001092d23fe0008908917700045e842278002089a45cc00117a922b60008bce915700045f0489b8002444231ac0010c692236000927084c300041304877800221da0e4c001039121ce0008b3c90db00048b7422580020892050c001014108a600082288477000411d4867800222b21edc00107b50946000825087f700041fd47f780021fda42bc00113990bfe00082fe8b3b00042ce439780020e5a422c00112fd15160008544830b00040c240d98002036241fc001107d210e0009264906f00048cf47d380021f4a21fc001087d1576000855c8fe300048e747e18002456a3efc00123351ede00087f080df0004037478f800236a236dc0010db51df600091648ec300048b4475f8002399a073c00101cd1d4e0008e288d6b000435a474980023c523a2c00121891236000848c8e07000483b46ab80021aaa36ec0011cd51a960008e708d47000474b44938002124a33cc0011cbd187600087de8afb00042be46198002187230bc5832621184e4c68ebd131d183648d8a23121d181654689128beb23a471389008b6304e41ea85f50b620a945908a11050629ba2fac13907aa0a943be45eb942e4a7a2edc7d11c1a1f643ce92811d861edc1c1875e896304e425845b18272406a2bcc5f5202115de32292b08ae34b8c3158fe284db04e4136456b80021a24966454d800244021f2c3e51225142e34f8eeb0c9a252a284c5830b1e24aa26fc62b1221137634f85eb25e50f062e183c089b7199c1778f1889b30414083801d00ba0efa23dceeb141e) (ReplayFast.packedGroup 6 0x2be204fcac700ce24044b88581007625944bb40839d9e38f492780f280cf2b1c55283b508d2019c04f84ad0106242c457829d24aa1d9a041caa5076a101c2348195013e18c410280c10f061e0436587930eca1f6c814808709060b6428c808312ed03067278aa481070ddc2d1920c80cf064404f808309ca03d43b38067161624bc043c469115d019e07a87670ea2064404184e5013e06842718027055a06541098631080e2b1c234905d115e0f9c08a847d0856030416c83f910161b3c7889157010e019c8d940f5958e027c2988e3d1d9e2c2c49785370aca03ca041c1a50aca020c7678c59161624bc079c4692509020e0d281fb03fa156404f82ad032218c43c686f50e5606b4275885320520ec41d58947116e04ec1b089b105be0b6c07a80f303b61b0c04186c4834b027c0d28469152e251c09d85370e7a1b2c47341a5834a027c3c681ad2052251c9058ef70a6d06b639582ad161624bc1b0848a834b027c71e8537125e027c71e85372682251a0cac921013e2a9456386c913c506465638aa5013e3b943ca876b076a11a44578920813f027c527411588d20ed41f3812708f9027e2c58a55076a101c42388491c9e101477d93410f061e0436581d507f21d543b287db085641741f380c1024e1b3c38481150ba6027c7ef8a5c822b064440081a480e301c435e8ac080e301c41bb919d032a1384038803b022a168c1bb87cb033308145f591c703ca06ca0cac07106ee449455e411584c601c63598ac703322aec35d8115157a1744488859b0c761a0c15e81a3032a06b456189d31322281432e86450b0e04e40f9838b0c321a9c5d38465036a147c2138071154d06b60ca8ac313a626445028abf0c8a161c1c58c2c83470af4830838d050646ec2a7805b1d7e457418a8fb7062d06662238abd022b04543598ac6832b31544e9412d881a1fda08ac5810d762b0c32286230a5204540b187af0e8e13a40968a3b0346274a096c375056e1dba08acac30c8a160442f886313a60a3c1448291042a045451d8375056e47645fe92e0822b14a431186450b56068c17186e914a61eb43c6812d07ea383497186d481f704e447340919fba0e245dd405f835a4b8a01dc4210b46017c01d86bb0122130408a80fb06ee081494e87cb0ac20e0c09a89a90fc63adc0ca9047157a265c32285ab25622b5a0cacac315ba417c55940fb8842017c04884c1022a098c35d803b01f6267497381990fc63adc4c783ef20be264207dc42100be0244260811504c61aec01d81950c8a4b9c3f1873703323adc07d41999576133c1ae912518b628fa07dc5ab2562139c07d900114c5065652381df13521f8c39b900114dd045604884c104c61aec210803b123a017c2d192e70fc63adc08a8377040a4a743e58561070604d4488904712aa417c49a4115a5ce1f8c75b88df122204549a18195224a0d74446419592aa24d49338906822b23ec47b926711e1024613186bb084200ec2d58091022a0a84488869f0fca1da448e819511fa317c47c41158d76108401d8115028b19143504115845a168c947822d04061744210805f0122045435d85a3028a050492083a912a50516046808f022a098c35d85a3028a0ddc102929d057a17bc43587f10b9e18049208199139a3aa483f83d6822b10442d18e331c5e205423a8473022a10ea101c091045a104413186bb084200ec02f85d10b460cdc8c2843b067e080c09a8e331c5e205423a8114867f0cdc0ef8b8b07124d249a18990840716ac74787e50fc61da439b81bb148e2d5c28d41bb86c23e42048c22d0822098c35d8421007616ac02f85d10b461a0c31d8561224a46141ae8be92482080c046823901221d2449383bd105a3a3408a81bb0a3e143c23a84bf0b3a04d4321865d0d3e173c3f387e304f21e7439b8383067e291c7c887c6867f16ac34f87e70f3a1f1c2d5869f0fc61cdc3f28769067e0ab428dca3d1ce628ea116c42100be134a101c22d008d06ee0d4851d208a06ec70c411584060452273c5ab14763cdc9588984899f28fc32285ab14ce2654132c2ad2269077e4ce838914dd06569a18916822b023411c802123aa41142e740ef813a243a01dc05f03be133c01d82630d76130452d8a73156e2bcc5258ac715fa2b5434082ad093e065201dc05f03be133c49080ef09a6197c49084cf04c61aec29281490b461a0c55b803b17a6210c89b86090c761a5c132403b8ba205640ab8115046a02343a48239012247548f8803b106220fc2eb871b0a8e268a077c2630a4a2d2c4d0878714e603bc77a90011495133e49085d10b461a0c1bb8205057a0d642f785cf0d461fc441b91c7028e208406f863510d618ec2a380c7161d077e0ef8a7300be077c273826306ee081415e83590bde471c4358561026a2d2c84f8ae113422adc3c1808d0eb6051c07284d3099e0f1c2258a1489cf24842e882630cba104498786bb14e60ddc102929d057a0d6476682c50ac20504542808f0332024c754911f09ce0f5e736851a83bf077c1318a4a83bf248435d83d7261e0b1c1b081df066e0e542608b3f158e03e45c78afd142a2b543248c2287af017c49088e306c20ab42e381df07ad171e02f892111c60d841568201038622942e484131dd20e0c1ebc33f0e7a1b2c5a541df866e22020cac46709ae193c376405f83be017c261837706ba))) (q (ReplayFast.packedGroup 6 0x28b45158a19144e3da4517418b829241543a9418982c234720bdd1ad230105b66f08d3302f632c20b4c995133e11e44c641539836309c0b78c2e823f368403288cd13c10476490891b122e246448980670f61044609f90671c8a1f447678712821f0cd477081e704850436496808912dd041e003876116d5040e0708bef16fd03f617b8ace81c71a2417c40e187be2a1206bc3f101f901a61b98068806320dc01840bd84260de2055c369144901961f58866809b0b0400d80e5182d00a62bd8510804f0e342484023903a167200ec019176a2df45e5816b0d0e1a241f74019803200743a486890d0e0fc200ec019176a1d2200cc01902ae2f4c6868c2b1a96056c00e82c705e60bac6a68d531ac6074c05e811d006a008c39983f51acd00760ab8c7b02ae041400c80271aba055c00e8bb50052115408384d900ba011c3a040298052055a013c0191ac6352c6b38157185602f45e98d0d004e00a662880aa804f11042298d5f0912063200cc15702b60a7c907815b009a055c01480d704d630f42278b6903ae09ac05b8bd3032200d462583f50d32038c0818195004e0ff4387806517da02bc058800705ca016400c810d02220382086c49322bd040e2b6856905e608a41c040e383ae047c01a86ef0dd6116c37e8c3302d2062a06bc4c708a6483c0ab8bd30322113c26584c30882038406b84891895035e0ab8bd30322047c06b804d0706038c09c8ac881c70fa44dd89b3021e1bbc3a5917107a60e641cd8fb31d8503866cf8153188d01961268273031e0682014c04d0d62483c032804d04d630f40eb80b702ae2da45e9815b089e00a4070831b04e62fb4057800700aa1df2070c60905ca210a014c60f18960fd40c8830f0caa197432f81a109a612fc70280e10052009c011876d032a45dc62240e1823e035c0e6816d170901965b4815b009a1ac40e283fb06920e52026c15717a6056c032815716d22d140c880d718960484026920f01c2043461986eb0dfa062c062844e809b04cc17581e1009a0bc449240e182ae01940ad920f01c2064406b8b45021a1bac08f80350da2113a070c1d303ae06542f38c3c80cb055c032815b05d6483c179819503a60b1c5e98b4503120642032c1571c820194099831480cb055c7208b690206038c0708065062a02a644d8b5080cb055c07080e3002a2da40ad8e41015602a42e6831511360194830930704f5068661c8d70832b35ac0a98c36832330a40a98d1c8313035c08f82ec82db035c01a8169018a092a0b3cc0302da05cc63f416596de246a096ca3b11da264208ac2990e420622044c0dd123e243c0b28089022a19142d6869e822b1f8c3638faf1221022648e80dd121e02240b28115128a3af4260893e822b037448f890f01ba05942e8811502ce18dc0448403172204b43064167923e27b448b4165822a2482044c8df121e045406e8403172224842db88eb011205944a840899722243c08a8921080616b40b387e70fc61d6c3c486c7088a185c7d783c70a3e02220b3d2e3122505962018f6b137216dc3f3896b041a23aa096c5ad025a1f643f384dc825b1a1c32985ad0eb61e242228617078e147c096412f8b0a0bd47d74115921e037426289110b0a247c3fd891481bb1aec48e80dd121e449409740dd81ba243c08a863b025f245c91c8910822b1aec48e40dd8d76243c5c8835d0d6624744908645080616144da85dd0fce03743c493110a3e149c08a40dd96de23ac34d80dd120504b60968f6481133104044412d88da0f6c24e4115a17a246207ac6b3124103ce23a802081370e14205813f0cc617e42f685f30bf60d12041c7f10135019e48783cd123101262568049124205241118067025e03ca033c6bd001d0126490800f0d7a1384033800f01061e8c0248ac68107003c3448067040a1f7c56386bd009312d457f86cd156d003e0338ac71496003c0248af90b0211a44908aff06de3f041d48409134e2ada024c6bb0091003e02486bb13c6003c52580830b760a8c3b183811b9d020e475897112ee28d407a85f480932be40338421158e292c00780830b0211a450a8aff112e248457e8893096a16bc07c85290dbe0ecc5008693051a0a2c204804881eb1c6428b40c1a3ea3e6467440839242003c525806709c230ec57c8afd007614a441989e2801f292c56384e101060304007854720c23e6449086290849003e35d800e8183019c00785a1010604b410586830b9215f420985c904160e340e18ee8813f42f432e91e517c63b2c91e8ae30d4a045a041c08314e5003e5258083158e11a4033809f15222a4c2c080c101ea1694485895f01f23ec47e0800f0fb60ea420586f70bd629ea07aca93139e1dec28f852102c90306256829c813f292c5638067013e2bfc2c480c124de11a407a893b01f23ec41b78fc10fb6003c1d486f70802059c351807f087903d620580f481832bfc2c4809f14962b1c8308135022a03044f24115826a16241b68e270ef6003c3ec851f08161e4c59487fd164d030682f86cb0fb6030207ad0610bde04d41ae800e81833ec42fa409f8ad6019a041cac700ce027c490813b130e270415683610686020c4bd87d11e7600ec4e1409f958e027c060890106be23a2060c09f066e12b40a4813f264a0dec6ab409f866e12b40a4813f00ce027c0608a3301e70df46ab40c18076) (q (ReplayFast.packedGroup 6 0x1ab404a809703ba07141c84095857a0d5c072809520da01ec7ca8f57044a0e0204ad05100b61f5203cc09500f20e3c0158d8b1bb205cc654409580f20e3c05784cb09921e5c7c78095005502be83084c900f2132c63a8f76812b05dc6a88d271b0901e603c86b716a20af42658095015e3ddc1c8409580f21acc15e838f06ae01e435b86b9039a3b8c1c786ad1d16131426484cb057a19645a88b4d120a1f3c0f080950faa07040fe4095871e02548c08436812b1acc04a837902d107f632c86851f3a3ef494c84ed09e220dc2a686db03f70e7c01041698d721acc07e8855152e0ccc0b440fd9032279c7b0843901f9073603c84c90d6e132c15e838f040a0d6c4828b511eee059e5c3802a812f0adc4304079812e059c1c780070d5213242628079039907b65e98905069901e635487b7000e1a1436d84c50992132c1c78fd90d721acc35b820b00f20d3c1078fdb054600842c6839f216212940fd802a812f059c1c780070d0a025c32b84c9098a1b6c85581ec83f70ccc7b088d510aa279c7b480fc83db001c0e6c9b71cd1025e1c78167038a077435484c9012e1eda0e2c38f23b2132400386a9098a26da0b3c38f056e0d6c1c88fd9000e1ae434281c502ce132c7ed416785460edc5e983db189e059c0b28dc8838b0adc1c882a3000e1a1446f89bd187a47c45de80550d521df2018c5cd006106fe2ef85e30af906664388ef88327333c0b78c6282970adc39a835881ef1a2441c82110041035e30e8e5a81ab0c7449040878b461f2c1bb8561033100ae0e68087133e2644315802b132e03544ce80d70a3e148c4cc81c5134206fc4c983d90982184a06bc087133e00ac4cb8991039a128c4c640d58d7e07344c689910056265c043899f133603544f6898e81ab035c4be899b0b5e07344c689910056265c1da8087133e18ac409880f099626847d784a30e9a1f643eb87d10a3e14ac2968b430eaa1e243b28e0d07b211744c984670c9a1cfc5a387bf1d2212840c980d505a20e1c36b40d780561afc4cb8087133e07344c689911336128c28f90bd168500ae4c88087133e07344c6814b005603dc06b81ed131e132c4d08faf232e176c4cc41ed81ee1afc4cd8087133e07344c6899103da404c28f812e83db07344c684031312021c4cf858f132218ac33d897903ea18bc3ec925b232e266206bc14b01ee035c35f81ec81af03dc06b89950d0e0734566890883db266c4be802b13122644043899f0c5607344c689790b7e18bc3ec871725f6237a07bc0d7132a2644043899f0c560e5c4c984c5037d00ae0a580071322021c4cf862b039a263440783ad11be25e41b887c30fb21f5c3aa87170f3a1d94015899d03da25f40f992fb0442487c4cd819d03a2165429d86f3216e10b44cc83a90a3e135c2da80f724ba1d6472541ed800e035c4ca83ad0056001c4c88087133e18ac1cb804b0a9a07ea015c8df039a2644043899f0c5625e43e187d90e2e0dc406b8995131a00ac101897c805707cc97d82210056266a0a5c0d7132a07f431b814b03da080e02581ea83db18dc4c180d7132a1a1c4c8808711c2237c1be80f919de1954421414b91be25f431b81c51342260c06b89951322021c4cf862b039a26341e880f902961f643eb87d10e2e1d943968e0d1c7a14f44c481ed132619345a383a909f6266c4ad92fb070625e410286e7173619543e941fd838a035c4ca8991010e07f44cf41c5911e035e043899f039a26344c88e7b039a26347278990810f07344c68991042a1d1c04389971dca1aec46d820c810f035c22388df132208543b2820301ae088c4ca8983010e0ea435d899d038a1b2c3f4863b0b36073435e869b0d66266c4a589ff1342448c1c186ae81af264410184c1132a11a40a480d713121a040e286cb0fd21e0c10a81cd131a1aec35e8bb10d6626744cd89a10c4a19142c285ab22461eec19d867e838b080c0e28990844718ec0f64215840626443c081c4840707344c689911326119c35d899d0492085426289a10d7a266c7ba89970b3618ec94587e51ed6080a10ac9910d7626741248993039a26344ca8e4f1df61e044cb81e58eca1da498f41cd839a26840f286b91335079610a898f03ca267c4c881cd134213143838994842b073426589a0839b26440f2899f0c5607344ca8fd31326085451182af13361afc4ce41e583ca1acc4d041e58d7626744c881cd03ca26541578215898e263a106c6bd1335073626081e50399080e261898e839b13044c9869d1322267c31581cd0d7e06fa0e6c99f0d3a264431584c1039a264a0fec62b098207ee0df899283cb264c32689910b421aec4ce82490c4a1af44cd894f25ce265c3f2863b0ee61da493d901923e619a40ed82b311bd07563eb87e51f9506fe4ce89a1133e150c4ca864d037e267424f89970b121d5c7ef89bf131a1f5c46d8765133622d420c41bf839a26843268487133e1afc4ce8543132a074c4c88419075213444c68249073a119c23e922d07524b4400381bf1305074e3b387651c1a1f5c7e541cd9342267c174899a838b130426389951e6e263a0d0c0b903ae06820dfc0f911bd06b615f81be834b28bc04e8b2a8343095c1494047808e29d45c4404995d6012457040c984f2032413d4195886206440af8c951ae209546bf419199d2339c12a8c62831f2b745fe8ad6831b) (ReplayFast.packedGroup 6 0x1aec1ba841d22d62214223854b0f3e04d41c185690afe282c0578ad113be2a84573839703e61354561878515b902be15a864522461f9c5fe87891596276432f87ed04b618a204fc0750b5600ac15a8263000e1af435d864d0d3e1f9c38e8789013e0dd420e916b110a111c2a5879f026a0e0c2bf8a0b015e2ff44ec904f0f421fb455681b50a3e42d431440af8c9a16ac34f87e70e3a277c550904f08d6423c559409f8056098c35d809f033e29ba04fc09f005602bc32680750b561a7c3f287690ee61d9400380fd02161e7c486410b80160b1c1ae8699111a2444486924108ce189424f91f3203239cc1d4810a81fb193403a85ab0d3e1f8c39b87e50ed21dcc15a8263000e38b44e889d30f3e47cc80c8e7306ba0c8408485270866276c92389c4815f027c32680750b561a7c3f287690ee61f9c38b8263000e0b1c35d884f1096272c52f85a10f3e240c1ae8a63015e119c8f98e73129e076c780851f0a6629a43998c1909f9027e32680750b561a7c3f387890f261f9435e86bb013e29bc07e8a62813f00ac131809f0c9a01d42d5869f0fce1e243c987e504c61af435d80fd033f277c380891c81fb119c3b487730eca001c163924b093e47cc28a8e73091e3c041e38533263a076c2c288710c521ccc6d280fd1415027e4e98701122101d635e891b0d7a01d4536800b15f21aec57a86450056027c52282ad06c22eac25b8ab109862b6a04fc02b0d7a01d4536800b15f2098c4ee83650e0212dc567839715b501d601582bd00161af457c86bb15ea191448d8075013e41841ad8a0f103e16e40dc8ada813f1af448d800b00562be435d8af50c8a067c56d809f0b7206e69588ac0813f1af404f8a9f0b4201d494e81e10d76283c37f869703460124560419f8d7a027c54f85a100ea4a744ee891b001600ac0f08a4515f21aec57a86450d0613040a0841124822b3c1d4819f0d3e410c2d387230dfd067e2d087e70fca1e4c70d8ae50c760734560409f8d7a01d494e89dd1236002c0158af90d762bd43228421010a027c09a9153033e2b6c0dc9043071607cc3f38b650e76130c55841b980161af457c86bb15ea191403a8421013e04d40cf8adb141e0a0c57684c109863bac5678ab10fca0f343b985151581067e01588e7080e1b2c0f887e9071611ea04fc02b057a2be4830835b141e207c1c5809f00e101d635e891b001600ac35d8af503c229143138af90c8a21ec43f8383071a415c50787e70fca1f8c2dc87550e2e1c743b48eb700ea1f2c4ee836b03e607f454f80fb0956164c0428221243e2b6c572819d03a2067c14384c30982166c31d84fd0a062ac4567851f0752100c04e86690cd6216c217825f07fa1c3c0dc41fd8d7a01d400586bb15ea2be41c190570fca1d941c68a0f0b7200ac0f08a450b422b0448d862700162be432292b101f22b6c46792411c662b3c1d48465093e120203ac6bd0d762bd41c68a0f123600ac0f08a45057a0d2c1a9912515820b1402480f9098613045588075159e027424f8c6083c30af400586bd15f219f435d8af50c8a001c1318375083a45ac44284470a961e7c4ee83830afe2b9461d895b153e00ac26a85b90f4a1fbc203862915b6197441441cd81f249ea0e1d2b10055027e4448ada8093027c0058048813f1aec35e81c3013e2b6c51f8ad726862b7204fc02b0d0611a425892bb0d961fa481e8eeb1876071415792e720ae2ac45768383013d0716537828315dd070e005892111e6246c48b93431239070645080df00da183c72682c500aa01a48c0417780161b020b4ca7f0f161ff206dc38b10fa27ba04dcf8f0031025609c8f852259021e3ae844880f310442d28a8a805b28fc479826d001601e452486bb005901e609c800b146212dc82087c101f600ec51b402d8d8200ec0434013954a002e00986b30d6e00ac264802d26422bec5388ad311b22b1432c800b1426172c2658ab51f56499c2ff8af0805b1324015865900261acc35b80950b0601e42e583930996131404d802d14c62b0c5538abb027e18842d6840b221e1e0c365879d0f121f6c98286f1157e036c297402d8b06026c015862b02d2299c56e8aab1f5600b43ba92c3056a1f5c4bf86f082d318ac2c187fb25e629843e8813f257d026e04d8ab880f302542c184c90056004c03c8a65140e2ae43cd891281372aa43fd8ac880f3025401580130d6e131403c84cb013502be537849f14c501e603c89fc8137160c0578621013605dc5308169155505de2c1809b0ff6299c3cd89148137298c553809b157503f62d78928812b1ae40098a6d005603f404a4169870a07dc40486490f9a1ce4382889d0f8a0ac43b38e7323e64b1c91640fd8d6e1ae457a84c9159e2b0424f86490cb2172c26584c515622b6c20588b31c222bb2057cadd14de026c5594095941e2b040fb83851012246a005c38503ee2b1409f84cb156a026c90c85d5001501e65088a090c4204fc1d184cb140500b65788ad9155e1c1c55f4013898a1acc1c780790642132411e82bd0d721adc34280950b8a004c1ab80e520a23abc855807b00ba00b41aa857d1f7a167c1c040138d0a08f45e9868b03860af432c80071fb212343f986a510da15241ae8055015e0d6c23b8fd700260e7c0ab80fd02ca375c54b40af8cb226da04ac6b3071e01e419084c90d1608f415e86590d0a)))) (q (q (ReplayFast.packedGroup 6 0x3094371416582de2f1209fc4c70982026c09f8161992a058c0a480f5170e2a0c0af816118c6228460f40f597a603d20b1cc95015a32145e98c4c827f0024263809b0992130404e813f026a04dc09c80ad164a2c8c53b903d12821f8c3dc8a50827f131c26484c10012027455b8aab156a0a9481e413b95060624614412d903a0072085c5e10bca20da07ec019015903ee15e838d063103d649e8a6a81bb002456f40db9246022449b40c992ea091a060c8210eee041a057c2b91175027e369891881231b4c579408793e22b5203fc0071fb21aac909407d83e61c5c211821e80eb05241a581c9092a2e1a01fc03f03d501c633e8e0d200a1c42024c9430077022454b402d81122432007ce3b01f5002604f800900e2003c8928048801f003c004809f0d761a5c03e802d13be1a6c0438a6e805b01f434b8075001e16ac03880090c8a00b434d89d703862392016c00f0c8a01f41ae80750b5601c4004809f0d7a002c35d807f007600ac10b802d25620994533407f93ae01fc4e5407d80fa084c34c8697001e01c4004809f0d7a1aec0158091015e29bc48e8049027240ac0d186cb14221fa459040af8056003c04880750b5601c432292b1015e01f410986990d2e002404f86bd0d76240c0d18048815f003c03a92e70fce084c03a800f0b5601c4004809f0d7a0124475816503e602ba048c02b00fa084c34c869700ea003c2d580710012027c35e86bb14ce2b7402481a312ce28244f3912303e602bc3f3407d8426027c981400f80e2002404f80750d7a002c35d8ae1001e2bac2cd863b224a01f4552803b012102be2c3835d0e2e1e24103821c8123002c570800f15d6292c490837b01f200ac0d182a30ec6030203ec00b013e01c435e800915c2003c575863b14961aec57e868300fa278c34d892114e604ec07c82dd02922524669407d8d7a002c04f807100122b840078aeb224a0d7452580f5010a03e442c802a80e300240388a630012027c005807c810f291c56e891d06c201fe25b802a80fb2aec563812d1221002604880090982027c03a807f010e01f405792e70fce1d5406d83a90be2032206dc075013e024403f808700fa002405784c1147a4d0c56592e70fce1e247bd851f10ca03262618aa8815f191424f92e725ee1f943b2855103ca2902004c07d098201d404385ab00fe0244015809f25ce1f9c3ce8ab91476002453180af09862a9a057c02b08b2100c98285b701b901f62608075010e16ac03f80910056027c35d8a4715a200243268a6f0d3e1f9c3f287170f121d943968ac3110e220c2c2863308ce03e45a3847f07520ebc1da84a115ce44942b08f7b252e0d744ef851f033a058c170807d1e31021e26084c300162b5435d8afd00fe024404f8075156e1164201833915e6021c5759239158d021e0158ab71496166c31d912506ba02bc34d880514e6220450a81370376027404340af956e11644f188bf0ace285203fc091013e01d435e800b0d7601fc57e8a4b154a168401d84c1098649044f18ad5156e3e742c3836b0b5a02bc31d9125158e03e47d5927b15e61c543d78da50ec6285458d85b2815f4c5c5758a7d02d228546d28af280ff1304048802b013e01d400586bb015e28f45688a9925ce168401d84c30fce1f8c92089d515521e4c38b87371f3a19441b5818f159618ec8928ab9167e03e4947807f0ab6087c7a38a07071a082c830861510524cdc18980c8815f130c03a85ab0c9a1a7c3f38793012200ac04f800b0d761a0c0578a4715422acc00485a100761044537924113be0ea47ce80db1c3628445738283071a082c83081c5077a15f47cc83cd061247ac4d58cf102e63d1a057c0750b56193434f87e70f3a00ac04f800b015e28dc51c85a100764c1492089c714863e7406d8da513e502be03a85ab0c9a1a7c0578a9700ea16ac326869f0fce1e74015809f0016168401d92410752140455e912506f6274c55380db260a03765028283157d02be31387e50ed21d94048807501f20b2c7398467093e120428f83a91ef62a742d09240812300ac04f807500161aec07a88f3123a16ac26180dd121e243401d84c111ca244c048891101b63eac0d78902813f002c131800700ea1af435d809f15fa02bc1ba84470a961e7c98b8aeb14161d8c55285af240a2b1a057c00b04c6027c4f186bb15fa00ac00380750d7a29cc0fa80af15aa03f45708ac702161e7c490918506ba04dc2618ab71f562bcc8df88810ec60d0450a410b8016027c0578ad50d762bf4563849f01fa2b84324826313c629cc0fa800700ea004c97b8aeb0b3644941ae8921230a18fc945819d25bd03f6005809f158e00ac04f800b14e604fc0578ad5095a1aec57e849f0292359a057c09f001629cc35d8afd0056001c03a8397158e2b8409f80af224a1e7c57591fd002502be015809f001629cc1cb868315c204fc563887904c6278c0fa835d111a052400c8c85015e20d42638ab6815f12545e6409f8056002c13180750b56027c05780fd0c8a4b9c3f1873702160d740c78397111a067c53192b114cd067e25b8e2d13ad063e53289d51c5a244a085c075015e4b9c13186bb0d0644945cf8645056a2ff45348acb10f20e5c23292bb031d03f604f80af0056001c03a86bb14de2b440ef839715862b7425b896306ba1e7c55040af80ea16ac13180070d7a) (q (ReplayFast.packedGroup 6 0x24547b98691121a0d741dd8078815f17b480540798986027c47589030262002c490864d0cca1f8c39b853d11e61f943b9891100f2195432e891d00ce145203cc687015e01e400840c7813e23ac4818131001624842dc8a172676244204fc1310016248404f8915151a244204fc6870016248432681311206027c48d858303ea173420b891108ce07fc3a288a9121a245c26a84a31116147c47990bd24fa031a0ffc131122218ac4908085045e4ad20fac91b001624840988903121e00b47b587e30d8e45fc47981f511ca4b0448841f59ed61f9c3ce930f1232216c53f81f4813f1afc261800b123a24844878f6b0fca1dcc48892d9093e027a0fec5d102ed07d6917891683e7002c49041ab840a167c0d58e812391019646680a900ca380a0f6cd7f1ba205cc65141eb8cea0f6a0a8c1511b4d01d60f58f8f06b5006600c807483d7082c7ed41e797a62e1a079cfdf25e62d3a06cc6870142249c35a80d90a7e4bc2008c68701e6004201fc32f007d079625c841a801300240f6418d80120632086c00902190786004860c83bf00241ee41db8012238205ec009017907460048b98839b002427c41c980121f020e2c00906f1070e0048a1c837700245ce41b980122dc20d7c0091669068e0048f60833f00247a7419b80123d220cbc009100d05de0048176831f0024574418780120dfa0c2c009154505ae0048a1282cb00244fc4161801225ca09dc00912b104e600489508263002448f4127801224e2090c00915e104760048ab48203002451740fb80122b4a07ac00915fd036e0048af681a3002456240b580122cca024c009163d011e0048640807f02d4338867501ea00fc25d8872807f19d407a80470d6200fa023c0090d0e03d405a80fb068e0d2444d847508e612e40248047070208e404680210602066a023c009008d012602484c30cea19c407a80b501f60d1c0c286bf0d0e0aec015835d15322a9432680db214e055c06888f481b71a1c1ed81a48093130c33a867101ea02d407d86bf0d0e0aec1c183db00560d7402490a703490126004842102ae036c490810d00924ce470e40fb8cea00fc07ac00906fa02d2075c00906f902d600580b4817705644488a84816b002433886870cea02ec36d82bb016a238425d889b0a7e0bf4542830b1bc102ee00486bf016a19d43388687057602ec47086770982130c0ac88f312262484326813111be08bc4d28395217a034493b811c81a300240c3810d0a12463a05dc0d10d0e19d405d80b501d612ec44d40eb8012461472988e10d0e186c416876105fe01b40398a851242237c117863c81a302ec05a81e70d0e19c433a84bb097a1ab411d889b0ade3f0c4538196817702d435f86710cea19dc06884c50175034634382ba8177002434383db0986130447081591242237c4d28761097202ec4778910817700240ac822f11be23844d28395217a04740ac88df134a0e5427b820904ee02b205ac6710cea20a420740a987ee0fe41f640a3860642c45b5408580120d9a028c00915f500760158003803a000c00c401d8012000c028824d098e1304042801d015a058424a849b09322f4c0bc823502b221bc46480bb0606048c4558381042608cc11c91f1039e028c6a58d9f05ae04e42218a50814700cc0b58b1719a50216001807582ae018e5e980ac800b00241c04003801203442608149066e014412684c916ba121c054849b093224f40728bd310a2057429c814720da038454285411192018c0b0817300ea028c5e38cdf1866187c37186e10dca049c3a187790e9e0f3c1e984a70952117c2308003000a0e641cd85a90c8e03e4042842903fe1b6439240a980a213040a484c7016a02a41c68b86816b034426091bb0292014426484c712822adc05a80eb002a210455580090b622ad2075c149028e41b40368b04816b00240a489411d5e121c45080df0202051c836818f00ba04645c18161170e069405a8177077e3ff40b28661090a2ddc6348da681a300242608eaf103a014426484c701f60344003813b033e05da068c009026a102c25986cb0fd203d40a480a9170e06941c18e1d096902a60a4881d090e429c7bb906d1ef202cc075847101be2dfc3de80e110a22d240ae80a902e20fd461f8cdf049e075c06840fb898203d40a4881d00a20484329813b03460694836825101f506965418b868347002451f836f15bd04ee07a91bb0292207400382b71082124c039806d02c22e1c4d7813a8243002426080f51d5e207402884c702ee0484003819f831e00542388544831f052440e814720da042c53c41218292197c1c680fb16a23ddc5c340f5893224f40728bd30a722144836844301e9014609f84c9098e130404d816100a202b40bc849917a608d40ac835d0242110c0c4c8951b3d04860048a1b143e288409c857880a3002426084c70136058409f84c9026a0524028849917a624f44a0853910a22a14221835d1436287c51089c913e9014626091bb029204d4263809b02c204b409f84c9170e2a0c1c18ffd02420384036846f00a205a40c4836f13f631244fb41898012069451487b51c3905a60048a1f06de27d2028c0070ec20142090c00909820524263809b170e0d447fe8a8302c204b409f84c9090e228406f80b516ee051c03181651b4e34741fa81211f32001c24989af1436287c51080a307aa) (ReplayFast.packedGroup 6 0x1fc02684d301ee03945c3404d91d60af4102835b1d5e46ec09a8e2506ba00ac344865f098e107c1538221182e0134084811303021d7c04e861f1266049c386892280ff090c10f82bd040a0d6c8dd8e2500561a24109842104ae045426981470cbe11bc072831f009a13fc24e82210a260acc09b824b03f20fdc99b808b02a501a60fe803d857a08141ad906d23761a2410f803d07f615cc10f86890e9200841028f5d019610dc12284f504f100f610286890516097403a401ba3821a2410f803d0036035a01ec205222a096c102829b049607a401081b304e613cc03482a7007a208434483510c32081414d88a10e9204d401085ef0e060c3c03f8195141901fe479819111d501a61538021040a1a245a882bd1c4a0c1414088d706b246ec0ed883c804308141b981fd01820a6c01087f3242601b410283731cd2001c3448761018e0c14076806903150086060837303fa1a24102829b0e921c2c9098e6904b6027c015821f1faa01fc0ce806d07060eb410980df038222843c882e7004209b401e8397010606fc110830f17be072446281cb00ca0e9c1d480c500a20cac57340c5818a48841958198818b070c090818f064e03d2060c1fd043e484c344822f02160a9c041820506e639a490986892376030204fc30317a61fca017ca591302112c06283e91e3500361028689095e1004145811c80070a4c00188eb118a1c2c11e8bdf0396027c6d08869005e00346448125013a200c784409f83962f7c149800311d607cc81e87e70f26231404f87f502e20fcc0328f9d04d646e20b8c8c502e1027e5ef82990e16088c14484c708ae06f4133821707e6027c78d400d8526000c475823d03e640f43f486fb07162ea4006802f02ea05fc12a8d7082eb05d464986671239072673b83e100b2024a0c9c0650fea05c63858f1a82d323145878171032647e46918195194626bc0b4419383b2064a0b8c17105dd064e3858ef882e321d42918870827b20ac14b40eb80562a1464c817080a704f440e81930e92014c0e48c9901d647e4015419380a603ac0c98a8483b713cc36d41939f3204f20afcb0f03b6262c0af819283b7373c58485d716e502ee40e86070c1e02ea09ec0eb027905e6015817902c504f609e81db00a600ac72081f502b62e943a4413d82b2014a088c0350e6102ae00e84d280a704f4029823d120600ac09880ab122a044448e413d80f2133448188f300a604c41b1862d047a0ab40158921123a0e2409e42bb898201e2029c13111e600ac4818053057624842668078857723cc481802b02620d8c01c87d11d9e38f43898914857312f4262825d07290aae2fe82ab0bee206a15bc0050bdd000e984800285673cd400141ab8ba206aa158c9e90005042e0858002855f0f0400140c98192000a0dfc1bf000503de07b8002821b174408641df83be000a153c67900050a9696c800283c317440f042a39262000a14fd291000500a60148002853b24ac001429ba242000a03bc07700050a66607800285273014001426784ce000a148c49700050a3e7818002851b22e4001428b915a000a038c07100050a265db8002850f215c0014281908a000a13dc639000509e6999800284ef20ec0014273a54e000a136c839000509ae32d800284cb1ecc0014263a54a000a12ec55d0005096e8e5800284af1f7c001424ba34a000a124c5d120c5068e2e881a284873c14001423d8d7e000a11dc5e3000508be2f08002845b177c00142298b86000a111c5c1000508862de8002843f1664001421d8b2e000a10bc595000508562e885ce84231744151420f8ba20a9a0fbc29b000506f62f48002832f06f492841658c4e18840b24177997a37ac6d141719bc234cc0b88d92826f230c46041298b06025208ac5a5151d03ce0058ad481b7002c55b40c786e6031a061c00b01e9027e04f8196815f1814098409b82520452038c5970875000e0018ac0804f075433d80710f761f4405740038422002c0018af901b62a3456d400380062b3c04d800b01862be406d862b08ce193448d81d50ee603cc107802715d903ce0058af901b6154c2c885890d3e277457287e3075a1b1c8068a448137026c50740c394da002c57c80030056036c3158389042201e41b48137113e1f8c2ab855f0aa61a5480e409b813607dc19b802b00162be41c5800301b6202403c409b80162be4001802b01362a0481e87e30d8e253406d862b0f8627ac079900d12d9026e2618177007e00ac558809d02ee19840058af900560e2c4f787e30d8e036c3f287730fce1c743268467049a18ac558891b0f86026c4088ca904ba3c04061832884232b3c001c02b0006246a107c0db21e61a32106ccd519c233647a3850682df329c694816f1b0d08265eb8d9080873e64021420785860082101c62d22fa442c325828312d10646218819105aa32a46e082551b9507fe856806d22f5053e7b587e30d8e1f9c3c4875b0eaa160c22c89b9029e3b444328f7307920f2c0ec82811fbe18841dc87270a6907d645e8bff18ed069e0d38ad11532191497641a78c9a3f4c2aa84671575052e0c387b70009031e102868910f2052c0d3846e813f1be43ff407d8b5e01f203cc9130016240c0988921013e23ac03c88a311c901e609884df0262002c490864d013e23ac48186650fc61b1c39b853d11e63f7c48b8ffb018e))) (q (q (ReplayFast.packedGroup 6 0x74c013847f06ba1dcc3b482a5059e0aac3698a4c805f05140178ad115663084561402f8c4207547b987d11c1a3bac9658aa715520a9455740138982130c005823d15fa030c06d801301e618847b987d70ee62b1c24f82a50121003e26084c50986003c044803b021a074449785711531003e28f84c1098a130c0078a97158e00bc553814f1571003e28f84c1098a130c00785830c561a343ec87d10f12383401a8ab710ca004a01ad2e3153204bc554400f83fa00ac26084c3006a03f4858800f046900d633786870976008c0a188ab00a5008e25d86730cde008a017ca97016a01243d58864804301e402982710176041a00dc00b015d003e08e84590309003611e80018042002c007838d001a000400d8383026a02ac01588eb124223cc48e903d0fca1da43f3875b008e243c322903d0fd21bec04e8181006a2604095903d0fc63adc3f3875b122a1fd4098840b1f9200bc8878044808f189c322866d121e24543fa87f9064a0c8c017401b8016011c4908047001a000415e820506b20d74487801b02c22ebc4ab401b8c8a006a023c001001a002c055401b922a04c4001cfc912210006006800f071a0e0c01582bd040a07f402388eb00020d641ae81f3098216e413e87e70fc61c74363890f013a247409892d31c261564486825f036a045420880711c6608e42398475040d00060108f9903fa087c1028003045e0002001c00f071a011c475800b03e616e40a1800d1f1e0d2c09a802103fa087c1c18205048e006c12d8573044208b40ee84c10392142c3f486fb009a000c5a88305012607344144003806e00ac0e580030212064c0be404d8232043c828811a808f07f410f800d001e0e3401582050d12084c02684c1008e0d2c7c78143000212f41178221045a4684064870b0392077401b806500b22c3c67481d9032a08340c1813c80b300847cc80478d12011c3a4803c808f00ac03182bd040a0d64260804d03fa0034007838300561a2410980e1036e08e41198303061a0c448f88123135a47c411a88d1005606dc02c918910da0a641d08047219213c401b8ce500d241cc44a406998a644bc66c4059846a234402e805511ae06fc25f89610c0e11cc77e822b006e339477c404d801a003c1c680f10706038484281fd043e00ac010820504261304026805900aa02cc066808f16a2048c034834b000241445f58221045a07741f08037039601949108195027901a60788123004a00ac11a91f1189e075c0348e6102c644bc0c4406980564624056404d801a003c1c680f107060384842802503fa00ac10286890426235c0df82a7045e0884385804d097e47c44068065015a0c0c1868123039600dc77c404d83fa03c4007838301c2235c1538221045e1a2410281bf098200341c6908500560084109834b0282050c25d90ad22ce07fc58781c903ba02a40e682190ec2046c0b481a9106100f600c802a801b130c0fe82050d120a2c200821f07f6095c11184c7001a087c0078383001600ac0108205034a02b41ae81351f322fac00d85d901c207cc15081f112290036102868905161054226821f07f6095c1118441001e0af401082131c820c0c1868123006e003449e828106b2016405980cd04721d040e78c71007a08d44648f08807b23cc48880d305ae026c6ed400d801e0c0c0108e41040a1a24145841504ae088c2638441071a0e0c01580e111e623ac0f985b9207a1f8c75b86c7007a1d04488800d1bb618cc16481a7026100f6007838d11d600ac0f9903d0fc61b1c75b82050d12095c2638441057a0174828835906ba00361f18139027606bc006400f80d2131c034802b0986003c0fe803d170d003e034800f049a013415e820506b600843448e4101ca414449e807b20da040c124828a80d3008401582051c4a0af41ad804d001e093403a80690716002c03f81fd043e1a2405584bd00020a741108cb503ce2e1c053809d120a07743b88a3880ff01fc0154069801e0134015806900ff093409f4069801603d4010800b057a08141ad804d001e093403a8afd15aa00ac55b809d0c92292c33d8f99158e03e4806849f08ce2db4166400f80d2003c0b5807f00d2003c02682051c4a0d74015802104a616c45048a11051a19140a6407f80d2003c0b582051c4a0d745018c1d1421003e015804d001e16c4010825305060814712835d001601fc2618307029a00f4121407f84a60a0c05581df0b060aa40a6917d0c962bba007c283009a002c0108689003a067c00780dd03be130c154869f0fce1e7408e812100a24c1407d400f805612b4055843f024206140078eea80d30814712804d003a002c03480ab15c20af41ad813506ba00ac010868900fe020c21f80f504a6160c38680951531020e0808a2d144e0594094407f840a013400e800b00d202ac344803d04ae090c0c640698016285400580f500162bf40108253040a38941ae800b03be0a0c026801d09862bcc2c1868f0fb21e740438330809b0814712835d057a0d6c0058021009a050c034808300fe23aa041c24d01aa02c4146892102620cf448e407f91e6077c49081310b56160c1014069801624840fe824311d60c740268205051a0af41ad8135005640f43f486fb02ce04240778180809b002c15e820506b600ac8dd8eaf00d207f4490821f048623ac18e85b9207a1f9c3f4871d0df6) (ReplayFast.packedGroup 6 0x84647890911fe00c416284bd150a130c066822703fe078c11e820f032e085200cc011001e19648ce80158046014a008c00b001e481c007801111020e546f08011072a220400a81551b310056008839511023562008c00f174a00542e6800f20c2014c00891e3000e07f432a8f81206a056c36e804101410056007906100a6004400c80ab002a056a00cc39300310056853906100a6001c007802b0d0e00540668231046e235c4268261065a15da00ad06100a6429c008800f002a006642e81fc802b09fc83080150c1e14146434015a0c2014c007839701461a1c15a81e501b209d40ac87e10635004683080530402003c0fb827b045200441588b9307260c3c05581e50d0e0972008c015045207dc8308053058e080412682130056004414792ff06022f0c12c81d7052a1c7c3978c6d1cb10056007827b20c2005400890a6802b07dc13f80268023080410f800f174a0fea007c00f0002014c15a81fd002200740058015055e080401d80ab003242c4013815703de02945ba81bb065a209200cc0110065005600781fd0022002c00e800100a600ac1ca888110de0bac858860b076e1d24017801a8023003c0fe821f000200ac40e81490026130c14f841125d60ae464c8b86801f007432a800b047a00541b9832f0046003c0558019025a004200cc39511024354858886e80230dcc15a80070056478c2e680190376249c36e8040801f49f432a918503ca003c2d29241087602348578011105e478c1ca4023903a052425d88aa802b08f400e8655005601ac02982bd002a130c01f802506961f3c0a08829097a2f9408b867300aa3ddc01181ed02ee0a142eb898b1bda05cc6604025802a014c15e820500d608f432a802b06b600940ab8235046608e411f91f10bae03f446e830d0ce6003c47f82c301ce490402781fa802b014c0358655002a1e3c720813316c20d2c012ce41006500560298205057a01ac11e801d004a0d6c0ab8233047e08d48f885d7002a055c15e8655005603f446e867311fe039c43680e900aa2d54049401582ae1d2411a800b0156198400b801500de208c22882ef005a00dc01983030246313c4648a868073058c015403381fa00aa016c02b061a03f2012c053057a01ac00e865506961f3c016806d00e60092016c655028e062c072825117c900960ae8c43237608f4005801d042600ac5358b87015607ac019817320a203944288123187e093c02083f503422dfc011c24904d2089200dc149007900360158383150a45045c340038262006c0018079001a000c0f9802300f21a2434e801b005a082c01280391d26243412b84d2805b006c475823d005900e60118914805b07cc015838b11ca16445ec891c8047000c03c802d06ba103c25e84c3003608f4009821d25d6008a016c02d000601e40f980250fc61b1c7c18910805b2394001807900360032001c00309822452001c1f3003608f448e86450005006e0058131003600b448981f325c61f8c36381fd00f21a242c180af122218ac347835d104e242200dc131008a23ac02980430d12006c21f81f3098624343d389148037002c00d84c103c1006e479801b00721f4470683e503e5011600d88f303e604c401c87d11c1a40f4015404383fa04c4479804311d6006c01c87d90f121c5c33d88e5000a2dbc3ee87ed01022fe448b851f033a01f493b890c80870adc029401b808607cc00d81308087002c016c4c1098e078200dc8f30c5a160c33e835d00a607f40e28913040a1934021801b098600fc207802d121e1ca40158025097a169498788b1122e1f9c9758911058a23ac1d4879308ce027403084eb05a6315a021c913038a014c00581fd015e24641ae84c3007e103c016890f00ce050c0a0885b0a1a147c29081b50c22245c28e883080770a44009402380f207cc01287e31d6e00ac0fe80010d1204d401d8915097600bc8c08055235a41445c381a50046239408380bc80771ea47518138804b071c01540239ffa0d2c15d40218046008411e4023847a008c00e881d1f3246b464788ab215a19bc5894021803a2a14647803b0e16198440e802b00420d4447f889b161e048c02192210bae07640128e00808700745428c8f103a00840718031097a0d4c1a8806d23120c4402e805b00aa205c85687c922c645ea012c3f911a634fc0b780250221008e0fe8023103a09c40fe88a1104e24247cc402381be10dc58983ff1706008c0a3403b903a01cc3a48a851626037c011906c8063010c0188053006a0d441a5802b0d1200ec13788a100da24f40a380ed02be23fc0fe40438062014c1a580428063014c01a8351069646ec3448001008a011c018805306960e0c120805b01fe0382023c01d005622848568749127a033482a88ff02bd01160298001006a002c055835306963abc8dd8689151210fc4d38455218e228449e8045234e08c40d583c2808b00ac8d084f502bd00c601882370077014c1a9834b07060b14070403180a600d400580ab06a60d2c1c1868917d6176407080df01fe051c0188248806b014c00580ab006a00340e2403580a61a241a98257001a454c1c1802b01c2390406f906d034900be14f8012804f08a40fb82fb0485004e00984c1047a130c01380d101f604740288f6b0fca1dcc152819b0a29009e0a2802f152e2a8454a8a990c4a119c24f8c1d03aa)) (q (ReplayFast.packedGroup 4 0x3fb42ba857b177a02ac252805508ae383c3be4009800200ac0c3808502b6056413790b103e9001e004800d000205640c38689000a001c00783db189e41840ab809714ae47c40eb826f007202e400e81fd046a05e4437831110da016c02a80991c8e108400b82a30362237427084630cce0542007c00900650036004802b003a42c407e4009801e002c00680ab23763abc00e8001005607f4008800901be2f4c83680f7042e2e1c1a587eb0069002613191bb1d5e2074000802b150a057442881b9069e0fd400487bd170e01dc1fd845320da02dc5bf8217047614e406783c517022d2405f81d909121e62004c81d20a20394004805b04da085c0d8401184463abc40e826f22a6468c49e8f5704ae099413c83530052007c2b1400d803a003c40e8001005612ec25e8143098600440fe8013005e0a1c10e918104de446c21a805700aa02cc82887bd11960064910800d18de0d4c0838277037e0cd40e28221161e047c30184db04110066015835d0349004600081fd02f600ba007c149001e09c40fe802e801f014c0008187029212ec042881d020e03aa000c00f00220064000805302920e5c00d890517a62daa00dc011003200040a484c3097a207401581fd0026087c15c92eb170d00660088655002a081415e800f0bde470400c881d003a) (ReplayFast.packedGroup 3 0x60024003865500020014006807304de3e3c261814701da037c0a58a84800b001c32a8009002a002c000838d0bde00140a5832f21aa42fc02581ad17a6025c10d882124fa13bc3fb80aa801b00340038009001e007406f881d191e2424082400f800e19540048015103a0004015801d160a468c647890902960714010816c801b0004003800917a608f41088655002a002c00e905100aa46045bf810305ee068c02f8b10801300740038001001608f40049061042200341ae8005065e00cc5e9809702ae47c459881a3162205e41d2400d803a002415e86890016001c32a800102b6056488a840f04de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24555 : (runProg 6 (evenMask 217) (s24555,get4 s24555 0) p24555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h91 h96 h106 h111 h112 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u128 (R u112 (R u111 Z2483 111) 112) 128)
  have u108 := (R u128 (R u112 (R u111 Z2486 111) 112) 128)
  have u104 := (R u128 (R u112 (R u111 Z2488 111) 112) 128)
  have u80 := (R u128 (R u112 (R u111 Z2490 111) 112) 128)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24555 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4026 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1053 117),(R (R Z5235 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,(R Z6606 u104 104),Z1871,Z1871⟩,⟨(R u121 Z2930 121),(R (R (R (R Z7833 u46 46) u104 104) u108 108) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z242,(R (R Z4456 u32 32) u96 96),Z242,Z242⟩,⟨Z1180,Z5555,Z1180,Z1180⟩,⟨Z2160,Z6922,Z2160,Z2160⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4798 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1372 91),Z5654,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2610,(R (R Z7168 u46 46) u110 110),Z2610,Z2610⟩,Z3471⟩,⟨⟨(R Z731 u47 47),(R Z4935 u79 79),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6106,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u53 Z2754 53),(R Z7432 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4158,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1101,Z5267,Z1101,Z1101⟩,⟨Z1924,(R Z6733 u80 80),Z1924,Z1924⟩,(R u57 Z2947 57)⟩,⟨⟨Z303,Z4494,Z303,Z303⟩,⟨(R Z1229 u96 96),(R (R Z5595 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2246,(R Z6976 u104 104),Z2246,Z2246⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1394,Z5719,Z1394,Z1394⟩,⟨Z2667,Z7229,Z2667,Z2667⟩,Z3548⟩,⟨⟨Z879,(R (R (R Z4990 u32 32) u79 79) u96 96),Z879,Z879⟩,⟨(R u65 Z1698 65),(R (R Z6218 u46 46) u110 110),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2787 117),(R (R (R Z7474 u80 80) u104 104) u108 108),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4294,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1123,(R (R Z5346 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1977,(R (R Z6844 u46 46) u110 110),Z1977,Z1977⟩,(R Z2998 u106 106)⟩,⟨⟨(R u4 Z347 4),Z4614,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R Z7032 u46 46) u110 110),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,(R u128 (R Z3312 u96 96) 128)⟩,⟨⟨Z644,(R (R Z4863 u78 78) u106 106),Z644,Z644⟩,⟨Z1471,(R Z5781 u106 106),Z1471,Z1471⟩,⟨Z2707,(R (R (R Z7283 u46 46) u108 108) u110 110),Z2707,Z2707⟩,Z3613⟩,⟨⟨(R u91 Z958 91),(R Z5053 u79 79),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1761,(R Z6310 u80 80),Z1761,Z1761⟩,⟨(R u117 Z2835 117),(R (R Z7584 u46 46) u110 110),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1157,(R (R Z5510 u32 32) u96 96),Z1157,Z1157⟩,⟨(R Z2055 u48 48),(R Z6896 u108 108),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3052⟩,⟨⟨(R u65 Z421 65),(R (R Z4745 u78 78) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1314,(R (R Z5631 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2560,(R Z7080 u80 80),Z2560,Z2560⟩,Z3384⟩,⟨⟨Z666,(R Z4891 u78 78),Z666,Z666⟩,⟨Z1506,(R Z5970 u80 80),Z1506,Z1506⟩,⟨(R u53 Z2731 53),Z7381,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3691⟩,⟨⟨(R u68 Z1004 68),(R (R Z5125 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1816,(R Z6425 u104 104),Z1816,Z1816⟩,⟨(R u128 Z2894 128),(R (R Z7737 u46 46) u110 110),(R u128 Z2894 128),(R u128 Z2894 128)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4042 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),(R (R Z5239 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1881 53),Z6646,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u121 Z2934 121)⟩,⟨⟨Z250,(R (R Z4460 u32 32) u96 96),Z250,Z250⟩,⟨Z1186,Z5565,Z1186,Z1186⟩,⟨Z2198,(R Z6934 u80 80),Z2198,Z2198⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z493,(R Z4822 u78 78),Z493,Z493⟩,⟨(R u91 Z1377 91),(R Z5670 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2634,Z7178,Z2634,Z2634⟩,Z3489⟩,⟨⟨(R Z780 u48 48),(R (R (R Z4966 u32 32) u79 79) u96 96),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1569,Z6122,Z1569,Z1569⟩,⟨(R u53 Z2758 53),(R (R Z7439 u80 80) u108 108),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4182,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1107,Z5290,Z1107,Z1107⟩,⟨Z1940,(R (R Z6760 u46 46) u110 110),Z1940,Z1940⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z328 u79 79),Z4546,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1234 u96 96),(R (R Z5599 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2267 u48 48),(R (R Z6988 u46 46) u110 110),(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u128 (R u111 Z3243 111) 128)⟩,⟨⟨(R u4 Z563 4),(R Z4843 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5749,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2677,(R Z7242 u104 104),Z2677,Z2677⟩,Z3560⟩,⟨⟨Z897,(R Z5006 u79 79),Z897,Z897⟩,⟨Z1712,Z6242,Z1712,Z1712⟩,⟨(R u53 Z2807 53),(R (R Z7481 u80 80) u108 108),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4311,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1127,(R (R Z5350 u32 32) u96 96),Z1127,Z1127⟩,⟨(R Z2001 u47 47),(R (R (R Z6870 u46 46) u104 104) u110 110),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z361 68),Z4638,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1289,(R (R Z5617 u32 32) u96 96),Z1289,Z1289⟩,⟨(R u112 (R u111 Z2433 111) 112),Z7044,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3333⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4870 u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1475,(R Z5787 u106 106),Z1475,Z1475⟩,⟨Z2714,(R Z7298 u80 80),Z2714,Z2714⟩,Z3644⟩,⟨⟨(R u4 Z973 4),Z5087,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1770,(R (R (R Z6334 u46 46) u80 80) u110 110),Z1770,Z1770⟩,⟨(R u117 Z2845 117),Z7634,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4434 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1162,(R (R Z5515 u32 32) u96 96),Z1162,Z1162⟩,⟨(R u57 Z2089 57),Z6904,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4767 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1325,(R (R Z5641 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2582,(R (R Z7114 u46 46) u110 110),Z2582,Z2582⟩,Z3418⟩,⟨⟨Z706,(R Z4895 u78 78),Z706,Z706⟩,⟨Z1510,(R (R Z6016 u46 46) u110 110),Z1510,Z1510⟩,⟨(R u117 Z2737 117),(R (R Z7393 u46 46) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3710⟩,⟨⟨(R u68 Z1012 68),Z5159,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),Z6486,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2908 u104 104),(R (R Z7764 u46 46) u110 110),(R Z2908 u104 104),(R Z2908 u104 104)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4070 u32 32) u79 79) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),(R (R Z5244 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1905 117),(R (R (R Z6674 u46 46) u108 108) u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z275 u78 78),(R (R Z4464 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1198,Z5583,Z1198,Z1198⟩,⟨(R Z2215 u47 47),(R (R Z6940 u80 80) u104 104),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z517 u27 27),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1386 91),Z5686,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2647,(R Z7190 u80 80),Z2647,Z2647⟩,Z3519⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1594,(R Z6145 u104 104),Z1594,Z1594⟩,⟨(R u53 Z2762 53),(R (R Z7448 u80 80) u108 108),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4214 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1114,(R (R Z5327 u32 32) u96 96),Z1114,Z1114⟩,⟨(R Z1949 u46 46),(R (R Z6787 u80 80) u104 104),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z333 u79 79),(R Z4581 u106 106),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u57 Z1254 57),(R (R Z5604 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z6997 u46 46) u110 110),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,(R u128 (R u111 Z3247 111) 128)⟩,⟨⟨(R u68 Z580 68),(R (R Z4849 u78 78) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1429 91),(R Z5757 u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2681,(R Z7252 u108 108),Z2681,Z2681⟩,Z3585⟩,⟨⟨Z913,(R (R Z5020 u79 79) u106 106),Z913,Z913⟩,⟨Z1724,(R (R Z6277 u46 46) u110 110),Z1724,Z1724⟩,⟨(R u53 Z2817 53),(R (R Z7508 u46 46) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4382 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1132,Z5365,Z1132,Z1132⟩,⟨(R u111 Z2020 111),Z6885,(R u111 Z2020 111),(R u111 Z2020 111)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u1 Z389 1),Z4686,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1296,(R (R Z5622 u32 32) u96 96),Z1296,Z1296⟩,⟨(R u111 Z2444 111),(R Z7053 u80 80),(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3352⟩,⟨⟨Z653,(R Z4874 u78 78),Z653,Z653⟩,⟨Z1485,Z5807,Z1485,Z1485⟩,⟨Z2718,Z7344,Z2718,Z2718⟩,Z3671⟩,⟨⟨(R u4 Z982 4),(R (R Z5115 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1788,Z6358,Z1788,Z1788⟩,⟨Z2859,(R (R Z7656 u46 46) u110 110),Z2859,Z2859⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4445 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1169,(R (R Z5519 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u121 Z2125 121),Z6908,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u128 Z3085 128)⟩,⟨⟨Z440,(R Z4785 u78 78),Z440,Z440⟩,⟨Z1330,(R (R Z5645 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2600,Z7138,Z2600,Z2600⟩,Z3428⟩,⟨⟨Z711,(R Z4900 u78 78),Z711,Z711⟩,⟨Z1520,Z6038,Z1520,Z1520⟩,⟨(R u117 Z2742 117),(R (R (R Z7419 u46 46) u80 80) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3718⟩,⟨⟨Z1023,Z5192,Z1023,Z1023⟩,⟨(R u4 Z1833 4),(R (R Z6518 u46 46) u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2918 57),(R Z7806 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4126,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z5257,Z1088,Z1088⟩,⟨(R u117 Z1913 117),Z6719,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z280 u78 78),(R (R Z4468 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1208 u32 32),(R (R Z5589 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u111 Z2233 111),Z6964,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u128 Z3199 128)⟩,⟨⟨Z546,(R (R (R Z4833 u32 32) u78 78) u96 96),Z546,Z546⟩,⟨(R u91 Z1390 91),Z5698,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2661,(R (R Z7196 u80 80) u104 104),Z2661,Z2661⟩,Z3534⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),Z6162,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2783 117),(R (R (R Z7457 u46 46) u80 80) u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4270,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1119,(R (R Z5341 u32 32) u96 96),Z1119,Z1119⟩,⟨(R Z1973 u104 104),(R (R Z6814 u46 46) u110 110),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z340 4),Z4598,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2332 111),(R (R Z7018 u46 46) u110 110),(R u111 Z2332 111),(R u111 Z2332 111)⟩,(R u128 (R u112 Z3298 112) 128)⟩,⟨⟨Z603,(R Z4857 u78 78),Z603,Z603⟩,⟨Z1453,(R Z5775 u106 106),Z1453,Z1453⟩,⟨Z2692,Z7263,Z2692,Z2692⟩,Z3593⟩,⟨⟨(R Z941 u27 27),(R Z5027 u79 79),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1736,(R Z6294 u80 80),Z1736,Z1736⟩,⟨(R u53 Z2821 53),(R (R Z7562 u46 46) u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4425 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,Z5413,Z1146,Z1146⟩,⟨Z2033,Z6892,Z2033,Z2033⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u1 Z401 1),Z4707,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1305,(R (R Z5627 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7075 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3359⟩,⟨⟨Z658,(R Z4881 u78 78),Z658,Z658⟩,⟨Z1498,Z5829,Z1498,Z1498⟩,⟨(R u53 Z2725 53),(R (R Z7366 u46 46) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3683⟩,⟨⟨(R u4 Z989 4),(R (R Z5121 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1808,(R Z6378 u104 104),Z1808,Z1808⟩,⟨(R Z2880 u64 64),(R (R Z7701 u46 46) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4452 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1176,Z5536,Z1176,Z1176⟩,⟨Z2138,Z6915,Z2138,Z2138⟩,(R Z3102 u108 108)⟩,⟨⟨Z459,(R Z4790 u78 78),Z459,Z459⟩,⟨Z1338,(R (R Z5649 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2606,(R (R Z7154 u46 46) u110 110),Z2606,Z2606⟩,Z3458⟩,⟨⟨Z719,(R (R (R Z4908 u32 32) u79 79) u96 96),Z719,Z719⟩,⟨Z1544,(R Z6077 u104 104),Z1544,Z1544⟩,⟨(R u117 Z2748 117),(R Z7425 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3727⟩,⟨⟨(R u53 Z1039 53),Z5206,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1838 4),(R (R Z6553 u46 46) u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2926 57),(R (R (R Z7819 u46 46) u104 104) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R (R Z3999 u32 32) u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4037 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1056 117),(R (R Z5236 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),(R (R Z6614 u46 46) u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2931 121),(R (R Z7835 u104 104) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z243,(R (R Z4457 u32 32) u96 96),Z243,Z243⟩,⟨Z1181,Z5557,Z1181,Z1181⟩,⟨(R Z2161 u46 46),Z6923,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4813 u32 32) u78 78) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1373 91),Z5662,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2611,(R Z7173 u80 80),Z2611,Z2611⟩,Z3472⟩,⟨⟨Z759,(R (R (R Z4939 u32 32) u79 79) u96 96),Z759,Z759⟩,⟨Z1553,(R Z6110 u80 80),Z1553,Z1553⟩,⟨(R u53 Z2755 53),(R Z7434 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4166,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1102,(R Z5275 u106 106),Z1102,Z1102⟩,⟨Z1928,Z6740,Z1928,Z1928⟩,(R u57 Z2948 57)⟩,⟨⟨Z304,Z4518,Z304,Z304⟩,⟨(R Z1230 u96 96),(R (R Z5596 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2256,(R (R Z6978 u46 46) u110 110),Z2256,Z2256⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u4 Z557 4),(R Z4838 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1409,Z5730,Z1409,Z1409⟩,⟨Z2668,(R (R Z7234 u46 46) u110 110),Z2668,Z2668⟩,Z3550⟩,⟨⟨Z882,(R Z4991 u79 79),Z882,Z882⟩,⟨(R u65 Z1700 65),Z6226,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2788 117),(R (R (R (R Z7475 u46 46) u80 80) u104 104) u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4298,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1124,(R (R Z5347 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1984,(R (R Z6852 u46 46) u110 110),Z1984,Z1984⟩,Z2999⟩,⟨⟨(R u4 Z351 4),Z4626,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 (R u111 Z2429 111) 112),Z7037,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3317⟩,⟨⟨Z645,(R (R Z4864 u78 78) u106 106),Z645,Z645⟩,⟨Z1472,(R Z5782 u106 106),Z1472,Z1472⟩,⟨Z2709,(R Z7295 u80 80),Z2709,Z2709⟩,Z3620⟩,⟨⟨(R u91 Z961 91),(R Z5056 u79 79),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1762 u106 106),(R Z6318 u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2836 117),Z7586,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3858⟩⟩,⟨⟨⟨Z175,(R (R (R Z4431 u32 32) u96 96) u106 106),Z175,Z175⟩,⟨Z1158,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1158,Z1158⟩,⟨(R Z2056 u48 48),(R (R Z6897 u46 46) u110 110),(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3060⟩,⟨⟨(R u65 Z422 65),(R (R Z4750 u78 78) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1316,(R (R Z5638 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2573,Z7084,Z2573,Z2573⟩,Z3385⟩,⟨⟨Z669,(R Z4892 u78 78),Z669,Z669⟩,⟨Z1507,Z5990,Z1507,Z1507⟩,⟨(R u53 Z2732 53),(R (R (R Z7384 u46 46) u104 104) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3694⟩,⟨⟨(R u68 Z1006 68),(R (R Z5126 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1817,(R (R Z6434 u46 46) u110 110),Z1817,Z1817⟩,⟨(R u128 Z2896 128),(R (R Z7744 u46 46) u110 110),(R u128 Z2896 128),(R u128 Z2896 128)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4047 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),(R (R Z5241 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1885 53),(R (R Z6654 u104 104) u108 108),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2935 121)⟩,⟨⟨Z251,(R (R Z4461 u32 32) u96 96),Z251,Z251⟩,⟨Z1189,Z5572,Z1189,Z1189⟩,⟨(R Z2210 u47 47),(R Z6935 u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3158⟩,⟨⟨Z506,(R Z4825 u78 78),Z506,Z506⟩,⟨(R u91 Z1379 91),(R Z5671 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2635,Z7179,Z2635,Z2635⟩,Z3495⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z4978 u79 79),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1573,Z6126,Z1573,Z1573⟩,⟨(R u53 Z2759 53),(R (R (R Z7440 u46 46) u80 80) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4201 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1108,Z5291,Z1108,Z1108⟩,⟨(R Z1945 u46 46),(R (R Z6775 u46 46) u110 110),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z329 u79 79),(R Z4556 u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1235,(R (R Z5600 u32 32) u96 96),Z1235,Z1235⟩,⟨(R Z2268 u48 48),Z6992,(R Z2268 u48 48),(R Z2268 u48 48)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u4 Z564 4),(R Z4845 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1422 91),Z5752,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2678,(R Z7243 u108 108),Z2678,Z2678⟩,Z3563⟩,⟨⟨Z903,(R Z5011 u79 79),Z903,Z903⟩,⟨Z1718,Z6250,Z1718,Z1718⟩,⟨(R u53 Z2808 53),(R (R (R Z7484 u46 46) u80 80) u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4369 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1128,(R (R Z5351 u32 32) u96 96),Z1128,Z1128⟩,⟨(R Z2003 u47 47),(R (R (R Z6874 u46 46) u108 108) u110 110),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z366 68),Z4642,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1290,(R (R Z5619 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z7047 u104 104),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3337⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4871 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1476,Z5790,Z1476,Z1476⟩,⟨Z2715,(R (R (R Z7303 u46 46) u80 80) u110 110),Z2715,Z2715⟩,Z3645⟩,⟨⟨(R u4 Z976 4),(R (R Z5102 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1776,(R (R (R Z6336 u46 46) u80 80) u110 110),Z1776,Z1776⟩,⟨(R u117 Z2847 117),(R (R Z7639 u46 46) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4436 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1163,(R (R Z5516 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u57 Z2095 57),Z6905,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1326,(R (R Z5642 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2585,(R Z7123 u108 108),Z2585,Z2585⟩,Z3422⟩,⟨⟨Z707,(R Z4896 u78 78),Z707,Z707⟩,⟨Z1517,Z6022,Z1517,Z1517⟩,⟨(R u117 Z2738 117),(R (R (R Z7407 u46 46) u80 80) u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3713⟩,⟨⟨(R u68 Z1013 68),Z5161,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),Z6494,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2914 57),(R (R (R Z7783 u46 46) u104 104) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4071 u32 32) u79 79) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R (R Z5245 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u117 Z1907 117),(R Z6682 u108 108),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z276 u78 78),(R (R Z4465 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1203 u32 32),Z5586,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u111 Z2226 111),(R (R Z6941 u80 80) u108 108),(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u91 Z529 91),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1387 91),Z5693,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2649,(R Z7191 u80 80),Z2649,Z2649⟩,Z3527⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u91 Z1597 91),(R Z6146 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u53 Z2763 53),(R (R (R Z7449 u46 46) u80 80) u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4258,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1116,Z5336,Z1116,Z1116⟩,⟨(R Z1950 u46 46),(R (R (R Z6789 u46 46) u80 80) u110 110),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u57 Z2956 57)⟩,⟨⟨Z334,(R Z4582 u106 106),Z334,Z334⟩,⟨(R Z1256 u27 27),(R (R Z5605 u32 32) u96 96),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7003 u104 104),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨(R u68 Z586 68),(R Z4851 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1430 91),(R Z5759 u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2683,(R (R Z7253 u46 46) u110 110),Z2683,Z2683⟩,Z3586⟩,⟨⟨Z914,(R Z5021 u79 79),Z914,Z914⟩,⟨Z1726,(R (R Z6278 u46 46) u110 110),Z1726,Z1726⟩,⟨(R u53 Z2818 53),(R (R Z7518 u46 46) u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4398,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,(R Z5379 u106 106),Z1134,Z1134⟩,⟨(R u111 Z2021 111),(R Z6886 u80 80),(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u1 Z392 1),Z4694,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1299,(R (R Z5623 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u111 (R Z2453 u79 79) 111),(R (R Z7064 u46 46) u110 110),(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,Z3353⟩,⟨⟨Z654,(R Z4875 u78 78),Z654,Z654⟩,⟨Z1487,Z5808,Z1487,Z1487⟩,⟨(R u53 Z2721 53),(R (R Z7349 u46 46) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3674⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1790,Z6362,Z1790,Z1790⟩,⟨Z2865,(R (R Z7663 u46 46) u110 110),Z2865,Z2865⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4446 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1172,(R (R Z5520 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u121 Z2126 121),Z6910,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u128 Z3089 128)⟩,⟨⟨Z446,(R (R (R Z4786 u32 32) u78 78) u96 96),Z446,Z446⟩,⟨Z1331,(R (R Z5646 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2601,(R (R Z7141 u46 46) u110 110),Z2601,Z2601⟩,Z3430⟩,⟨⟨Z713,(R Z4901 u78 78),Z713,Z713⟩,⟨Z1531,(R Z6042 u80 80),Z1531,Z1531⟩,⟨(R u117 Z2744 117),(R Z7421 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3719⟩,⟨⟨(R u53 Z1027 53),(R (R Z5195 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),Z6526,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2920 57),(R (R (R Z7808 u46 46) u108 108) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4137 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1097,Z5260,Z1097,Z1097⟩,⟨(R u117 Z1914 117),Z6722,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2944 121)⟩,⟨⟨Z281,Z4480,Z281,Z281⟩,⟨Z1212,(R (R Z5590 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u111 Z2234 111),(R Z6965 u104 104),(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1391 91),Z5699,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2663,(R (R Z7197 u80 80) u108 108),Z2663,Z2663⟩,Z3538⟩,⟨⟨Z859,(R (R (R Z4987 u32 32) u79 79) u96 96),Z859,Z859⟩,⟨(R u1 Z1674 1),Z6170,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u117 Z2784 117),(R Z7459 u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4274 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1120,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1120,Z1120⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6823 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z341 4),Z4600,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2334 111),(R (R Z7022 u104 104) u108 108),(R u111 Z2334 111),(R u111 Z2334 111)⟩,(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨Z609,(R Z4858 u78 78),Z609,Z609⟩,⟨Z1458,(R Z5776 u106 106),Z1458,Z1458⟩,⟨Z2693,(R (R Z7274 u46 46) u110 110),Z2693,Z2693⟩,Z3594⟩,⟨⟨(R u91 Z945 91),(R Z5028 u79 79),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1744,(R Z6298 u80 80),Z1744,Z1744⟩,⟨(R u53 Z2822 53),Z7567,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4426 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1151,Z5416,Z1151,Z1151⟩,⟨Z2040,Z6893,Z2040,Z2040⟩,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z404 1),Z4714,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1310,(R (R Z5628 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7076 u80 80) u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3373⟩,⟨⟨Z660,(R Z4882 u78 78),Z660,Z660⟩,⟨Z1499,Z5830,Z1499,Z1499⟩,⟨(R u53 Z2726 53),Z7368,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3684⟩,⟨⟨(R u4 Z990 4),(R (R Z5122 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1813,(R Z6382 u108 108),Z1813,Z1813⟩,⟨(R Z2881 u64 64),(R (R Z7708 u46 46) u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4453 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1177,Z5541,Z1177,Z1177⟩,⟨Z2151,(R Z6917 u80 80),Z2151,Z2151⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z461,(R Z4791 u78 78),Z461,Z461⟩,⟨Z1339,(R (R Z5650 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2607,Z7156,Z2607,Z2607⟩,Z3465⟩,⟨⟨Z722,(R Z4920 u79 79),Z722,Z722⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z6086 u46 46) u110 110),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u117 Z2751 117),(R (R Z7428 u80 80) u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3729⟩,⟨⟨(R u53 Z1041 53),Z5207,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1848 68),(R (R Z6554 u46 46) u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2927 57),(R Z7821 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4010 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4038 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1058 117),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1877 53),Z6622,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u121 Z2932 121)⟩,⟨⟨Z248,(R (R Z4458 u32 32) u96 96),Z248,Z248⟩,⟨Z1182,Z5560,Z1182,Z1182⟩,⟨(R Z2162 u46 46),(R (R Z6928 u46 46) u110 110),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4816 u78 78) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1374 91),(R Z5663 u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2613,Z7176,Z2613,Z2613⟩,Z3475⟩,⟨⟨Z760,(R Z4941 u79 79),Z760,Z760⟩,⟨Z1567,Z6114,Z1567,Z1567⟩,⟨(R u53 Z2756 53),(R Z7435 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4170,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1104,Z5282,Z1104,Z1104⟩,⟨Z1931,(R (R Z6744 u46 46) u110 110),Z1931,Z1931⟩,(R u57 Z2949 57)⟩,⟨⟨Z317,Z4530,Z317,Z317⟩,⟨(R Z1232 u96 96),(R (R Z5597 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2258,Z6982,Z2258,Z2258⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u4 Z560 4),(R (R Z4839 u78 78) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1410,Z5731,Z1410,Z1410⟩,⟨Z2670,Z7238,Z2670,Z2670⟩,Z3555⟩,⟨⟨Z885,(R Z4993 u79 79),Z885,Z885⟩,⟨(R u65 Z1703 65),(R Z6234 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2789 117),(R (R Z7477 u80 80) u104 104),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4302,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1125,(R (R Z5348 u32 32) u96 96),Z1125,Z1125⟩,⟨(R Z1998 u47 47),(R (R Z6859 u46 46) u110 110),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z352 4),Z4630,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z7038 u80 80),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3325⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4866 u78 78) u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1473,(R Z5783 u106 106),Z1473,Z1473⟩,⟨Z2710,(R Z7296 u80 80),Z2710,Z2710⟩,Z3633⟩,⟨⟨Z966,(R (R Z5060 u32 32) u96 96),Z966,Z966⟩,⟨(R Z1763 u106 106),(R (R Z6326 u80 80) u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2843 117),(R (R Z7593 u46 46) u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1160,(R (R Z5512 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2083,Z6901,Z2083,Z2083⟩,Z3062⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1320,(R (R Z5639 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2576,Z7087,Z2576,Z2576⟩,Z3390⟩,⟨⟨(R Z676 u46 46),(R Z4893 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1508,Z5993,Z1508,Z1508⟩,⟨(R u53 Z2735 53),(R Z7386 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3696⟩,⟨⟨(R u68 Z1008 68),Z5147,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,Z6442,Z1818,Z1818⟩,⟨(R u128 Z2900 128),(R (R (R Z7755 u46 46) u104 104) u110 110),(R u128 Z2900 128),(R u128 Z2900 128)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4058 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1065 117),(R (R Z5242 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1900 117),(R (R (R Z6658 u46 46) u104 104) u110 110),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2936 121)⟩,⟨⟨Z264,(R (R Z4462 u32 32) u96 96),Z264,Z264⟩,⟨Z1192,Z5573,Z1192,Z1192⟩,⟨(R Z2212 u47 47),(R Z6936 u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4826 u32 32) u78 78) u96 96),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1384 91),Z5679,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2639,(R (R Z7184 u46 46) u110 110),Z2639,Z2639⟩,Z3498⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R (R Z4979 u32 32) u79 79) u96 96),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u91 Z1590 91),Z6130,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u53 Z2760 53),(R Z7444 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4202 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1110,Z5311,Z1110,Z1110⟩,⟨(R Z1946 u46 46),(R Z6781 u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u57 Z2953 57)⟩,⟨⟨Z330,(R Z4566 u106 106),Z330,Z330⟩,⟨(R u57 Z1242 57),(R (R Z5602 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R Z6995 u104 104),Z2295,Z2295⟩,(R u128 (R u111 Z3245 111) 128)⟩,⟨⟨(R u4 Z566 4),(R Z4847 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1423 91),(R Z5753 u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2679,Z7248,Z2679,Z2679⟩,Z3566⟩,⟨⟨Z908,(R (R Z5016 u79 79) u106 106),Z908,Z908⟩,⟨Z1720,Z6254,Z1720,Z1720⟩,⟨(R u53 Z2809 53),Z7502,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4370 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1129,Z5358,Z1129,Z1129⟩,⟨(R u111 Z2014 111),(R (R Z6879 u46 46) u110 110),(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z372 68),Z4674,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1291,(R (R Z5620 u32 32) u96 96),Z1291,Z1291⟩,⟨(R u111 Z2439 111),(R Z7048 u108 108),(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3341⟩,⟨⟨(R Z650 u78 78),(R Z4872 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1479,Z5802,Z1479,Z1479⟩,⟨Z2716,(R (R Z7316 u46 46) u110 110),Z2716,Z2716⟩,Z3647⟩,⟨⟨(R u4 Z978 4),Z5109,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1782,(R Z6342 u80 80),Z1782,Z1782⟩,⟨(R u117 Z2848 117),Z7641,(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4437 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1164,(R (R Z5517 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u121 Z2121 121),Z6906,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z4778 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1327,(R (R Z5643 u32 32) u96 96),Z1327,Z1327⟩,⟨Z2598,(R (R Z7124 u46 46) u110 110),Z2598,Z2598⟩,Z3425⟩,⟨⟨Z708,(R Z4898 u78 78),Z708,Z708⟩,⟨Z1518,Z6029,Z1518,Z1518⟩,⟨(R u117 Z2740 117),(R Z7412 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3715⟩,⟨⟨(R u68 Z1015 68),Z5166,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),(R Z6509 u104 104),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2916 57),(R (R Z7792 u46 46) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z3922 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R (R Z5246 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u117 Z1909 117),(R (R Z6694 u46 46) u110 110),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2941 121)⟩,⟨⟨Z277,(R (R Z4466 u32 32) u96 96),Z277,Z277⟩,⟨(R Z1204 u32 32),(R (R Z5587 u32 32) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u111 Z2228 111),(R (R (R Z6942 u46 46) u80 80) u110 110),(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1388 91),Z5694,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2658,(R Z7192 u80 80),Z2658,Z2658⟩,Z3530⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4983 u32 32) u79 79) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6150 u108 108),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u117 Z2780 117),(R Z7451 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4261 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1117,Z5339,Z1117,Z1117⟩,⟨(R (R Z1971 u104 104) u110 110),Z6794,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u4 Z335 4),(R Z4583 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5606 u32 32) u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2320 u46 46),(R (R Z7005 u46 46) u110 110),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u128 Z3295 128)⟩,⟨⟨Z599,(R Z4853 u78 78),Z599,Z599⟩,⟨(R Z1446 u96 96),(R Z5766 u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2690,(R Z7259 u104 104),Z2690,Z2690⟩,Z3589⟩,⟨⟨Z917,(R Z5023 u79 79),Z917,Z917⟩,⟨Z1729,(R (R Z6280 u46 46) u110 110),Z1729,Z1729⟩,⟨(R u53 Z2819 53),(R (R Z7535 u46 46) u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4421 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R Z5381 u106 106),Z1135,Z1135⟩,⟨(R u111 Z2023 111),Z6889,(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u1 Z395 1),Z4702,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1300,(R (R Z5624 u32 32) u96 96),Z1300,Z1300⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7069 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3355⟩,⟨⟨Z655,(R Z4877 u78 78),Z655,Z655⟩,⟨Z1495,Z5809,Z1495,Z1495⟩,⟨(R u53 Z2722 53),Z7353,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3675⟩,⟨⟨(R u4 Z986 4),(R (R Z5118 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1796,Z6374,Z1796,Z1796⟩,⟨Z2875,(R (R (R Z7674 u46 46) u104 104) u110 110),Z2875,Z2875⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4449 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1173,Z5526,Z1173,Z1173⟩,⟨(R u121 Z2128 121),(R Z6911 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u128 Z3091 128)⟩,⟨⟨Z452,(R Z4787 u78 78),Z452,Z452⟩,⟨Z1336,(R (R Z5647 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2602,(R (R Z7148 u46 46) u110 110),Z2602,Z2602⟩,Z3451⟩,⟨⟨Z716,(R Z4902 u78 78),Z716,Z716⟩,⟨Z1533,Z6046,Z1533,Z1533⟩,⟨(R u117 Z2745 117),(R Z7423 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3725⟩,⟨⟨(R u53 Z1032 53),Z5197,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),(R Z6546 u104 104),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2921 57),(R Z7810 u108 108),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R (R Z3997 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4138 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1098,Z5263,Z1098,Z1098⟩,⟨(R u117 Z1917 117),(R Z6725 u104 104),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2945 121)⟩,⟨⟨Z301,Z4490,Z301,Z301⟩,⟨Z1221,(R (R Z5592 u32 32) u96 96),Z1221,Z1221⟩,⟨(R Z2239 u108 108),(R (R Z6967 u46 46) u110 110),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3211⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1392 91),Z5701,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2665,(R (R (R Z7198 u46 46) u80 80) u110 110),Z2665,Z2665⟩,Z3540⟩,⟨⟨Z864,(R (R (R Z4988 u32 32) u79 79) u96 96),Z864,Z864⟩,⟨(R u65 Z1689 65),(R Z6174 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2785 117),(R (R (R Z7464 u46 46) u80 80) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4282,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1121,(R (R Z5343 u32 32) u96 96),Z1121,Z1121⟩,⟨(R Z1975 u110 110),(R (R Z6825 u46 46) u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z345 4),Z4602,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u111 Z2336 111),(R (R (R Z7023 u46 46) u104 104) u110 110),(R u111 Z2336 111),(R u111 Z2336 111)⟩,(R u128 (R u112 Z3304 112) 128)⟩,⟨⟨Z614,(R (R Z4859 u78 78) u106 106),Z614,Z614⟩,⟨Z1469,(R Z5779 u106 106),Z1469,Z1469⟩,⟨Z2694,(R (R Z7278 u104 104) u108 108),Z2694,Z2694⟩,Z3595⟩,⟨⟨(R u91 Z952 91),(R Z5035 u79 79),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1750,(R Z6302 u80 80),Z1750,Z1750⟩,⟨(R u117 Z2833 117),(R (R Z7574 u46 46) u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4428 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1153,Z5417,Z1153,Z1153⟩,⟨Z2046,Z6894,Z2046,Z2046⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z415 65),Z4722,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1311,(R (R Z5629 u32 32) u96 96),Z1311,Z1311⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7077 u80 80) u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3380⟩,⟨⟨Z663,(R Z4889 u78 78),Z663,Z663⟩,⟨Z1500,Z5837,Z1500,Z1500⟩,⟨(R u53 Z2728 53),(R (R Z7373 u46 46) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3686⟩,⟨⟨(R u68 Z999 68),(R (R Z5123 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1814,(R (R Z6386 u46 46) u110 110),Z1814,Z1814⟩,⟨(R Z2883 u64 64),(R (R (R Z7723 u46 46) u108 108) u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3879⟩⟩,⟨⟨⟨Z225,(R (R Z4454 u32 32) u96 96),Z225,Z225⟩,⟨Z1178,(R Z5549 u106 106),Z1178,Z1178⟩,⟨(R Z2157 u46 46),Z6920,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z462,(R Z4793 u78 78),Z462,Z462⟩,⟨(R u91 Z1368 91),(R (R Z5651 u32 32) u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2608,(R (R (R Z7159 u46 46) u104 104) u110 110),Z2608,Z2608⟩,Z3469⟩,⟨⟨(R Z728 u47 47),(R (R (R Z4924 u32 32) u79 79) u96 96),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z6088 u46 46) u110 110),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u117 Z2752 117),(R (R Z7429 u80 80) u108 108),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3733⟩,⟨⟨(R u53 Z1043 53),(R (R Z5222 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1854 68),(R (R Z6556 u46 46) u110 110),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2928 57),(R (R (R Z7823 u46 46) u108 108) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4018 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4041 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1059 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1879 53),(R (R Z6638 u46 46) u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2933 121)⟩,⟨⟨Z249,(R (R Z4459 u32 32) u96 96),Z249,Z249⟩,⟨Z1185,Z5564,Z1185,Z1185⟩,⟨Z2189,Z6930,Z2189,Z2189⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4820 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1375 91),(R Z5669 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2623,Z7177,Z2623,Z2623⟩,Z3488⟩,⟨⟨(R Z779 u32 32),(R Z4951 u79 79),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1568,Z6118,Z1568,Z1568⟩,⟨(R u53 Z2757 53),(R (R Z7438 u80 80) u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4178,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1105,Z5284,Z1105,Z1105⟩,⟨Z1937,Z6755,Z1937,Z1937⟩,(R u57 Z2950 57)⟩,⟨⟨Z323,Z4534,Z323,Z323⟩,⟨(R Z1233 u96 96),(R (R (R Z5598 u32 32) u96 96) u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2264 u48 48),(R Z6986 u104 104),(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u4 Z561 4),(R Z4840 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5746,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2671,Z7239,Z2671,Z2671⟩,Z3557⟩,⟨⟨Z895,(R Z4994 u79 79),Z895,Z895⟩,⟨Z1706,Z6238,Z1706,Z1706⟩,⟨Z2806,(R (R (R (R Z7479 u46 46) u80 80) u108 108) u110 110),Z2806,Z2806⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4309,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1126,(R (R Z5349 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2000,(R (R Z6865 u46 46) u110 110),Z2000,Z2000⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z353 4),Z4634,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1288,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1288,Z1288⟩,⟨(R u112 (R u111 Z2432 111) 112),Z7042,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3331⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4867 u78 78) u106 106),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1474,(R Z5784 u106 106),Z1474,Z1474⟩,⟨Z2713,(R Z7297 u80 80),Z2713,Z2713⟩,Z3641⟩,⟨⟨Z970,(R (R Z5075 u32 32) u96 96),Z970,Z970⟩,⟨Z1765,(R (R (R Z6333 u46 46) u80 80) u110 110),Z1765,Z1765⟩,⟨(R u117 Z2844 117),(R (R Z7601 u46 46) u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4433 u32 32) u96 96),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1161,(R (R Z5513 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u57 Z2086 57),(R Z6902 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3072⟩,⟨⟨(R u65 Z427 65),(R Z4762 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1322,(R (R Z5640 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2581,(R (R Z7103 u46 46) u110 110),Z2581,Z2581⟩,Z3413⟩,⟨⟨(R Z677 u46 46),(R Z4894 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1509,(R (R Z6014 u46 46) u110 110),Z1509,Z1509⟩,⟨(R u53 Z2736 53),(R (R (R Z7388 u46 46) u108 108) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3707⟩,⟨⟨(R u68 Z1010 68),(R Z5155 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),(R (R Z6478 u46 46) u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u128 Z2903 128),(R (R (R Z7759 u46 46) u108 108) u110 110),(R u128 Z2903 128),(R u128 Z2903 128)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4069 u32 32) u79 79) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),(R (R Z5243 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),(R Z6666 u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2937 121)⟩,⟨⟨Z270,(R (R Z4463 u32 32) u96 96),Z270,Z270⟩,⟨Z1195,Z5582,Z1195,Z1195⟩,⟨Z2213,(R Z6937 u80 80),Z2213,Z2213⟩,(R Z3180 u64 64)⟩,⟨⟨Z515,(R (R (R Z4827 u32 32) u78 78) u96 96),Z515,Z515⟩,⟨(R u91 Z1385 91),Z5682,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2646,(R Z7189 u80 80),Z2646,Z2646⟩,Z3505⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4980 u32 32) u79 79) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u91 Z1592 91),Z6133,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u53 Z2761 53),(R (R Z7447 u80 80) u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4203 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1113,Z5312,Z1113,Z1113⟩,⟨Z1947,(R Z6784 u80 80),Z1947,Z1947⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z332 u79 79),(R Z4578 u106 106),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u57 Z1253 57),(R (R Z5603 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6996 u108 108),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u68 Z574 68),(R Z4848 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1424 91),(R Z5755 u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2680,(R Z7251 u104 104),Z2680,Z2680⟩,Z3583⟩,⟨⟨Z911,(R (R Z5019 u79 79) u106 106),Z911,Z911⟩,⟨Z1723,(R Z6274 u108 108),Z1723,Z1723⟩,⟨(R u53 Z2810 53),Z7504,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4371 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1130,Z5362,Z1130,Z1130⟩,⟨(R u111 Z2018 111),Z6884,(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u57 Z3013 57)⟩,⟨⟨Z387,Z4682,Z387,Z387⟩,⟨Z1294,(R (R Z5621 u32 32) u96 96),Z1294,Z1294⟩,⟨(R u111 Z2441 111),(R (R Z7049 u46 46) u110 110),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3351⟩,⟨⟨(R Z651 u79 79),(R Z4873 u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1481,Z5803,Z1481,Z1481⟩,⟨Z2717,(R (R Z7339 u46 46) u110 110),Z2717,Z2717⟩,Z3651⟩,⟨⟨(R u4 Z980 4),Z5114,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1787,Z6350,Z1787,Z1787⟩,⟨Z2857,(R (R Z7648 u46 46) u110 110),Z2857,Z2857⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4438 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1165,(R (R Z5518 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u121 Z2123 121),Z6907,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u128 Z3083 128)⟩,⟨⟨Z436,(R Z4782 u78 78),Z436,Z436⟩,⟨Z1328,(R (R Z5644 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2599,(R (R Z7133 u46 46) u110 110),Z2599,Z2599⟩,Z3427⟩,⟨⟨Z710,(R Z4899 u78 78),Z710,Z710⟩,⟨Z1519,Z6034,Z1519,Z1519⟩,⟨(R u117 Z2741 117),(R (R Z7417 u80 80) u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3716⟩,⟨⟨(R u68 Z1016 68),Z5179,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),(R Z6514 u108 108),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2917 57),(R (R Z7803 u104 104) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4098 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,Z5252,Z1082,Z1082⟩,⟨(R u117 Z1911 117),(R Z6716 u80 80),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z279 u78 78),(R (R Z4467 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1205,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1205,Z1205⟩,⟨(R u111 Z2232 111),(R Z6944 u80 80),(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1389 91),Z5695,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2660,(R Z7193 u80 80),Z2660,Z2660⟩,Z3531⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4985 u32 32) u79 79) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R (R Z6154 u46 46) u110 110),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2782 117),(R (R Z7455 u80 80) u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4262 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1118,(R (R Z5340 u32 32) u96 96),Z1118,Z1118⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z6802 u46 46) u110 110),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u4 Z339 4),(R Z4587 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),(R (R Z5607 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2321 u47 47),Z7007,(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨Z602,(R Z4855 u78 78),Z602,Z602⟩,⟨Z1447,(R Z5774 u106 106),Z1447,Z1447⟩,⟨Z2691,(R (R Z7261 u46 46) u110 110),Z2691,Z2691⟩,Z3591⟩,⟨⟨(R Z938 u27 27),(R Z5026 u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1734,Z6286,Z1734,Z1734⟩,⟨(R u53 Z2820 53),(R (R Z7542 u46 46) u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4422 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,Z5386,Z1137,Z1137⟩,⟨(R Z2026 u104 104),Z6890,(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z398 1),Z4705,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,(R (R Z5626 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7071 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3357⟩,⟨⟨Z657,(R Z4880 u78 78),Z657,Z657⟩,⟨Z1496,Z5828,Z1496,Z1496⟩,⟨(R u53 Z2724 53),(R (R Z7358 u46 46) u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3677⟩,⟨⟨(R u4 Z987 4),(R (R Z5119 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,(R Z6377 u104 104),Z1805,Z1805⟩,⟨Z2878,(R (R (R Z7678 u46 46) u108 108) u110 110),Z2878,Z2878⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4450 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1175,Z5534,Z1175,Z1175⟩,⟨(R Z2131 u106 106),(R (R Z6913 u46 46) u110 110),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u128 Z3096 128)⟩,⟨⟨Z453,(R Z4788 u78 78),Z453,Z453⟩,⟨Z1337,(R (R Z5648 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2605,Z7150,Z2605,Z2605⟩,Z3456⟩,⟨⟨Z717,(R Z4903 u78 78),Z717,Z717⟩,⟨Z1535,Z6050,Z1535,Z1535⟩,⟨(R u117 Z2747 117),(R Z7424 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3726⟩,⟨⟨(R u53 Z1038 53),Z5200,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1837 4),(R Z6550 u108 108),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2922 57),(R (R Z7818 u104 104) u108 108),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R (R Z3998 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4142,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1100,Z5266,Z1100,Z1100⟩,⟨Z1919,(R (R Z6727 u46 46) u110 110),Z1919,Z1919⟩,Z2946⟩,⟨⟨Z302,Z4492,Z302,Z302⟩,⟨Z1224,(R (R Z5594 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2245,Z6973,Z2245,Z2245⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1393 91),(R Z5715 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2666,(R Z7200 u80 80),Z2666,Z2666⟩,Z3547⟩,⟨⟨Z869,(R (R (R Z4989 u32 32) u79 79) u96 96),Z869,Z869⟩,⟨(R u65 Z1694 65),(R Z6214 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2786 117),(R (R (R Z7470 u46 46) u80 80) u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4290,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1122,(R (R Z5344 u32 32) u96 96),Z1122,Z1122⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z6835 u46 46) u110 110),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z346 4),Z4606,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2346 u110 110),(R (R (R Z7027 u46 46) u108 108) u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u128 (R u112 Z3307 112) 128)⟩,⟨⟨Z615,(R (R Z4860 u78 78) u106 106),Z615,Z615⟩,⟨Z1470,(R Z5780 u106 106),Z1470,Z1470⟩,⟨Z2703,(R (R (R Z7279 u46 46) u104 104) u110 110),Z2703,Z2703⟩,Z3596⟩,⟨⟨(R u91 Z954 91),(R Z5049 u79 79),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1760 u106 106),(R Z6306 u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2834 117),Z7576,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1155,(R (R Z5509 u32 32) u96 96),Z1155,Z1155⟩,⟨(R Z2052 u48 48),(R Z6895 u104 104),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1313,(R (R Z5630 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7078 u46 46) u80 80) u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3382⟩,⟨⟨Z664,(R Z4890 u78 78),Z664,Z664⟩,⟨Z1505,Z5867,Z1505,Z1505⟩,⟨(R u53 Z2729 53),(R (R Z7379 u46 46) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3690⟩,⟨⟨(R u68 Z1002 68),(R (R Z5124 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1815,Z6394,Z1815,Z1815⟩,⟨(R u128 Z2890 128),(R (R Z7728 u46 46) u110 110),(R u128 Z2890 128),(R u128 Z2890 128)⟩,Z3880⟩⟩,⟨⟨⟨Z228,(R (R Z4455 u32 32) u96 96),Z228,Z228⟩,⟨Z1179,Z5553,Z1179,Z1179⟩,⟨(R Z2159 u46 46),Z6921,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z487 u78 78),(R Z4795 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1370 91),(R (R Z5652 u32 32) u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2609,(R (R (R Z7163 u46 46) u108 108) u110 110),Z2609,Z2609⟩,Z3470⟩,⟨⟨(R Z729 u47 47),(R (R Z4927 u79 79) u106 106),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6094,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2753,(R (R (R Z7430 u46 46) u80 80) u110 110),Z2753,Z2753⟩,Z3735⟩,⟨⟨Z1044,(R Z5225 u106 106),Z1044,Z1044⟩,⟨(R u68 Z1860 68),(R Z6577 u104 104),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2929 57),(R Z7825 u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4025 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24555 ok24555)
