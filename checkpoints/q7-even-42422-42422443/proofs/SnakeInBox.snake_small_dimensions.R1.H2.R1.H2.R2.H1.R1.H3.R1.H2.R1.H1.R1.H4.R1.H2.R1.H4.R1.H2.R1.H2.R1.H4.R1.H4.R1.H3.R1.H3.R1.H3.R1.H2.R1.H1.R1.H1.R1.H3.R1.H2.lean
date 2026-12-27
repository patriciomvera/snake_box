import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s24815 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1135019264605519900) (lf 155653) (lf 155653)) (node (lf 91277957943850287122169894) (lf 136353133035596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206733) (lf 1022431477239513148) (lf 15101206733) (lf 15101206733)) (node (lf 7986798647) (lf 972865486751203360) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473615) (lf 113261241024556) (lf 3288473615) (lf 3288473615)) (node (lf 101717107859607) (lf 8412724221582542372950) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020867820175514) (lf 6789122472035066576908) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3326221)) (node (node (lf 14698111115) (lf 7600878312461798129716) (lf 14698111115) (lf 14698111115)) (node (lf 8523341871) (lf 1022421578413490188) (lf 8523341871) (lf 8523341871)) (node (lf 123709890961569) (lf 6493929535256949604372) (lf 123709890961569) (lf 123709890961569)) (lf 3506491)) (node (node (lf 98967590576290) (lf 119858981978166) (lf 98967590576290) (lf 98967590576290)) (node (lf 1908935) (lf 1022425977399590938) (lf 1908935) (lf 1908935)) (node (lf 1859755) (lf 7674728322658879438870) (lf 1859755) (lf 1859755)) (lf 3359091))) (node (node (node (lf 172037) (lf 139646433132572) (lf 172037) (lf 172037)) (node (lf 3288719377) (lf 9298122896727891165262) (lf 3288719377) (lf 3288719377)) (node (lf 48933972254741) (lf 1022438074846249028) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040507) (lf 846767995719483430) (lf 1040507) (lf 1040507))) (node (node (lf 10403111059) (lf 125355869110316) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 123159932829786) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 8117396131735627300876) (lf 53332555767837) (lf 53332555767837)) (lf 3162395)) (node (node (lf 33537319477261) (lf 8265069185507607035956) (lf 33537319477261) (lf 33537319477261)) (node (lf 4228358201) (lf 1022425976594284558) (lf 4228358201) (lf 4228358201)) (node (lf 1859747) (lf 7010483405318030360596) (lf 1859747) (lf 1859747)) (lf 3457357)) (node (node (lf 127005875364007) (lf 8265060181606887161914) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893197963) (lf 1022438072430329888) (lf 13893197963) (lf 13893197963)) (node (lf 15906480301) (lf 7305703371390492999706) (lf 15906480301) (lf 15906480301)) (lf 3506557))) (node (node (node (lf 9597722763) (lf 1135030259721961500) (lf 9597722763) (lf 9597722763)) (node (lf 12282388643) (lf 9372081009808703979598) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748167) (lf 1044959922884509788) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523735135) (lf 7231979457584931782704) (lf 8523735135) (lf 8523735135))) (node (node (lf 12080816274) (lf 102266258800686) (lf 12080816274) (lf 12080816274)) (node (lf 1548349) (lf 9371981940512506298464) (lf 1548349) (lf 1548349)) (node (lf 138553499295948) (lf 8117234003248553295886) (lf 138553499295948) (lf 138553499295948)) (lf 3309861)) (node (node (lf 10403111055) (lf 9150566944242804670516) (lf 10403111055) (lf 10403111055)) (node (lf 466993) (lf 1022420479438716948) (lf 466993) (lf 466993)) (node (lf 1044962122311188646) (lf 7674638249566820237332) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3178841)) (node (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 1022420480646676518) (lf 130306960629901) (lf 130306960629901)) (node (lf 958563) (lf 747685505382268960) (lf 958563) (lf 958563)) (lf 1135024762163740677))) (node (node (node (lf 13691363466) (lf 6862999537914772619308) (lf 13691363466) (lf 13691363466)) (node (lf 103916265447589) (lf 1135030259721961556) (lf 103916265447589) (lf 103916265447589)) (node (lf 136904298930391) (lf 7231790286609372577804) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260675) (lf 7674737351848366751806) (lf 3260675) (lf 3260675))) (node (node (lf 3825410069) (lf 8043744282121173909550) (lf 3825410069) (lf 3825410069)) (node (lf 68723570810909) (lf 9372081023002843512934) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338137) (lf 7969786151448175050766) (lf 6510338137) (lf 6510338137)) (lf 3375413)) (node (node (lf 11208532131) (lf 9372080995515052818484) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1022421579084578838) (lf 1630279) (lf 1630279)) (node (lf 1007727) (lf 972858889681436692) (lf 1007727) (lf 1007727)) (lf 3424613)) (node (node (lf 90673421238059478307651620) (lf 1135019264605585484) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858267791) (lf 124806381682736) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121131093) (lf 7674692299359418548256) (lf 8121131093) (lf 8121131093)) (lf 837769590141796380)))) (node (node (node (node (lf 548875) (lf 981897974504865820) (lf 548875) (lf 548875)) (node (lf 97318524510351) (lf 963883575726997582) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107603027) (lf 1044959920737026108) (lf 6107603027) (lf 6107603027)) (node (lf 8121032793) (lf 7010555471708161441828) (lf 8121032793) (lf 8121032793))) (node (node (lf 5435957261) (lf 11543412780) (lf 5435957261) (lf 5435957261)) (node (lf 855784546461073558) (lf 125358687682646) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332555817045) (lf 7969714092754625363980) (lf 53332555817045) (lf 53332555817045)) (lf 3260687)) (node (node (lf 18143888236557) (lf 100067638165556) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216672815) (lf 972854491970469900) (lf 69823216672815) (lf 69823216672815)) (node (lf 1013430876934635680) (lf 6493947549655459119124) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3260741)) (node (node (lf 125356406571173) (lf 9371954895824997842998) (lf 125356406571173) (lf 125356406571173)) (node (lf 1777873) (lf 124804905287706) (lf 1777873) (lf 1777873)) (node (lf 1941613) (lf 6493974574551758274586) (lf 1941613) (lf 1941613)) (lf 3506547))) (node (node (node (lf 188423) (lf 1117010363385823260) (lf 188423) (lf 188423)) (node (lf 1450156) (lf 9150566958536455831630) (lf 1450156) (lf 1450156)) (node (lf 102762974726248130400632852) (lf 1022435875957178438) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089211) (lf 7010591507102250238000) (lf 2089211) (lf 2089211))) (node (node (lf 14161240211) (lf 138550008840236) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 125358956118106) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556749) (lf 855760901323079692) (lf 68725718556749) (lf 68725718556749)) (lf 3440925)) (node (node (lf 51129237020685) (lf 9371873829932193398836) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228325425) (lf 124804099981326) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076771388835266596) (lf 720657310548230164) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490127)) (node (node (lf 126456052433063) (lf 113262180548666) (lf 126456052433063) (lf 126456052433063)) (node (lf 44535388921925) (lf 1022413883442593828) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927759) (lf 7969822186842263846938) (lf 7449927759) (lf 7449927759)) (lf 3408255))) (node (node (node (lf 10403045515) (lf 15435874332) (lf 10403045515) (lf 10403045515)) (node (lf 6863008549520194945170) (lf 1035945568885194836) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118761685926038) (lf 6493893502061884063756) (lf 118761685926038) (lf 118761685926038)) (node (lf 140204511707326) (lf 855780692532379696) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 10256777027746147745798) (lf 112161863598126) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8389107771) (lf 9298276029010826690656) (lf 8389107771) (lf 8389107771)) (node (lf 53332690001999) (lf 7305586271203111387150) (lf 53332690001999) (lf 53332690001999)) (lf 3260711)) (node (node (lf 855771900466610318) (lf 123157382692916) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 14161600707) (lf 1022425976996937748) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498665) (lf 6936804515414115024916) (lf 57731273498665) (lf 57731273498665)) (lf 3359067)) (node (node (lf 11745468587) (lf 9372080998813587701818) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132620) (lf 1022431475763118118) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 7010555469509138186272) (lf 974899) (lf 974899)) (lf 17046683653))) (node (node (node (lf 43433863553039) (lf 8264961094718503436332) (lf 43433863553039) (lf 43433863553039)) (node (lf 846777897163571348) (lf 1144039658134208596) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1794139) (lf 8117234002149041668108) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 972881979425620030) (lf 3449251) (lf 3449251))) (node (node (lf 5973155865) (lf 119858445107246) (lf 5973155865) (lf 5973155865)) (node (lf 139100906021037) (lf 9372081032898448162936) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555800657) (lf 846754801579950094) (lf 53332555800657) (lf 53332555800657)) (lf 3522869)) (node (node (lf 8338730055520019054755) (lf 8265060179407863906358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504384708614) (lf 1022435872735952918) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 811051) (lf 7674566193072293806102) (lf 811051) (lf 811051)) (lf 3424615)) (node (node (lf 103915728511141) (lf 9298122895628379537484) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781587041621250719886) (lf 855785090914435128) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566517) (lf 7674701306558673305632) (lf 8389566517) (lf 8389566517)) (lf 1135007169977434140)))) (node (node (node (node (lf 1204363) (lf 1144027563506122780) (lf 1204363) (lf 1204363)) (node (lf 131404458762415) (lf 1135020364117213262) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 1022435875420307518) (lf 14430134419) (lf 14430134419)) (node (lf 113643491687329514818043960) (lf 6789194543922755797030) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1204243) (lf 9298122878036193493036) (lf 1204243) (lf 1204243)) (node (lf 8120639543) (lf 126458199326806) (lf 8120639543) (lf 8120639543)) (node (lf 51133398294605) (lf 6789194529629104635916) (lf 51133398294605) (lf 51133398294605)) (lf 3227925)) (node (node (lf 33537051025429) (lf 9371783757939645825076) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325103) (lf 1044959917515800588) (lf 12819325103) (lf 12819325103)) (node (lf 1013430876934635680) (lf 7674539170375017906196) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3211591)) (node (node (lf 56628540203047) (lf 126456051843126) (lf 56628540203047) (lf 56628540203047)) (node (lf 5167996995) (lf 1022413883174158368) (lf 5167996995) (lf 5167996995)) (node (lf 8389501005) (lf 7674566195271317061658) (lf 8389501005) (lf 8389501005)) (lf 3449251))) (node (node (node (lf 204817) (lf 1035947767908483100) (lf 204817) (lf 204817)) (node (lf 3959873587) (lf 9371954909019137376334) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 1022435876628267088) (lf 52232775721031) (lf 52232775721031)) (node (lf 114852565098911132447113276) (lf 7969822198936891752496) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 46731190542357) (lf 98967723868206) (lf 46731190542357) (lf 46731190542357)) (node (lf 105016045559963) (lf 136354072559706) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890977997) (lf 7969930265536739541004) (lf 123709890977997) (lf 123709890977997)) (lf 3178785)) (node (node (lf 85837127663780156267462668) (lf 12080283700) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516145) (lf 1022405086275698708) (lf 516145) (lf 516145)) (node (lf 1044961022799544484) (lf 7674584206371291693076) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3342673)) (node (node (lf 3825541159) (lf 9371909862027747311674) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939109294114947140) (lf 1022424878559035428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449731119) (lf 8560136011600552755226) (lf 7449731119) (lf 7449731119)) (lf 3539327))) (node (node (node (lf 1155085) (lf 16912449564) (lf 1155085) (lf 1155085)) (node (lf 33538661720085) (lf 1144031961552699476) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 8117206980551277395980) (lf 1777753) (lf 1777753)) (node (lf 1040505) (lf 990888681353740336) (lf 1040505) (lf 1040505))) (node (node (lf 118209782145171) (lf 8043708253324154880046) (lf 118209782145171) (lf 118209782145171)) (node (lf 68723570860061) (lf 9150621013826612281444) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364451415) (lf 693632414249074702) (lf 69825364451415) (lf 69825364451415)) (lf 3440941)) (node (node (lf 104464343285902) (lf 9150611980239078457396) (lf 104464343285902) (lf 104464343285902)) (node (lf 46734412128323) (lf 81370505003028) (lf 46734412128323) (lf 46734412128323)) (node (lf 16712016101) (lf 8117414150532183326740) (lf 16712016101) (lf 16712016101)) (lf 3490139)) (node (node (lf 12550791339) (lf 8265069198701746569292) (lf 12550791339) (lf 12550791339)) (node (lf 52232238784583) (lf 1044959919260631078) (lf 52232238784583) (lf 52232238784583)) (node (lf 111830139851395718072385586) (lf 8117360113933724549152) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 11543085084))) (node (node (node (lf 9961593105863934074886) (lf 102266124582956) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 34638441930791) (lf 17046683732) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825608357357895706) (lf 6493947545257412608012) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 7969930297422576746566) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 9371954891426951331886) (lf 50031738724379) (lf 50031738724379)) (node (lf 138551150198956) (lf 1022401787203895308) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332555735073) (lf 7305793436785970806798) (lf 53332555735073) (lf 53332555735073)) (lf 3473719)) (node (node (lf 55528894341157) (lf 9371873831031705026614) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 1022405086678351898) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941731) (lf 6936768487716607623190) (lf 1941731) (lf 1941731)) (lf 3309929)) (node (node (lf 130304812884109) (lf 9298140910026889052236) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 1022435875017654328) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 7674728328156437577760) (lf 8523817079) (lf 8523817079)) (lf 12482723868)))) (node (node (node (node (lf 1597587) (lf 126450682986524) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651726) (lf 8412679181188222074958) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972369477) (lf 1044959920871243838) (lf 48933972369477) (lf 48933972369477)) (node (lf 16711876792) (lf 8560081975002093977638) (lf 16711876792) (lf 16711876792))) (node (node (lf 10134659219) (lf 8486511174787770613804) (lf 10134659219) (lf 10134659219)) (node (lf 12416630964) (lf 138552827412566) (lf 12416630964) (lf 12416630964)) (node (lf 51133398229021) (lf 8117360102938608271372) (lf 51133398229021) (lf 51133398229021)) (lf 3227927)) (node (node (lf 51131384569883) (lf 9150503893848021368884) (lf 51131384569883) (lf 51131384569883)) (node (lf 140200551833775) (lf 1022408384407977998) (lf 140200551833775) (lf 140200551833775)) (node (lf 811043) (lf 8559982885914686996500) (lf 811043) (lf 811043)) (lf 3342663)) (node (node (lf 88859811120685952419553286) (lf 138550679928886) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893214411) (lf 1022424878290599968) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 8560009910810986151962) (lf 15906676941) (lf 15906676941)) (lf 3391869))) (node (node (node (lf 1138699) (lf 1144034160575987740) (lf 1138699) (lf 1138699)) (node (lf 12550840499) (lf 136353267253326) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 1022438076188426328) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104999932092) (lf 7010609521500759752752) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 83418980840614172431630340) (lf 8486322024702932336686) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150620029098) (lf 9372081016405773746266) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123160135155916) (lf 990868890144440332) (lf 123160135155916) (lf 123160135155916)) (lf 3178789)) (node (node (lf 12819112091) (lf 9150548929844295155764) (lf 12819112091) (lf 12819112091)) (node (lf 4094042145) (lf 1022413882368851988) (lf 4094042145) (lf 4094042145)) (node (lf 108203214782563847118798886) (lf 6789194534027151147028) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490133)) (node (node (lf 7046766629) (lf 9298167921729048674362) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849485) (lf 1022438072698765348) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718415) (lf 6493992592248802672672) (lf 17114718415) (lf 17114718415)) (lf 12482723847))) (node (node (node (lf 81000833945388945089052676) (lf 8043564137036567134252) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93091568025198314593222676) (lf 1117012562409111636) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12691792317210438565912) (lf 6493920523659648335884) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 991329) (lf 8117414170323392626744) (lf 991329) (lf 991329))) (node (node (lf 2214797335) (lf 963865983540953134) (lf 2214797335) (lf 2214797335)) (node (lf 8389107757) (lf 136354877866086) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 7674566188674247294990) (lf 1843297) (lf 1843297)) (lf 3359023)) (node (node (lf 6509830173) (lf 136351522422836) (lf 6509830173) (lf 6509830173)) (node (lf 11953940565911115702276) (lf 1022407285433204758) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1007725) (lf 8117450179329202356244) (lf 1007725) (lf 1007725)) (lf 3440993)) (node (node (lf 1417261) (lf 981896874993287244) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 1022424879364341808) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859763) (lf 7969822190140798730272) (lf 1859763) (lf 1859763)) (lf 11677319196))) (node (node (node (lf 13892968591) (lf 8265060173910305767468) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 119861129461846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 7969687071156861091852) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293449) (lf 990910671586295896) (lf 3293449) (lf 3293449))) (node (node (lf 10404369013426366930954) (lf 138550143057966) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228341807) (lf 792710506875322380) (lf 4228341807) (lf 4228341807)) (node (lf 6510288929) (lf 7969885230639977381902) (lf 6510288929) (lf 6510288929)) (lf 3359035)) (node (node (lf 99517413499043) (lf 8486466144289054965814) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575865442498) (lf 1022418280818081818) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1958115) (lf 7969822184643240591382) (lf 1958115) (lf 1958115)) (lf 3506539)) (node (node (lf 8707709974640019669132) (lf 9371954907919625748556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513262256791076880) (lf 990893081346408504) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8523800679) (lf 7969930276531855818784) (lf 8523800679) (lf 8523800679)) (lf 981896874993221660))))) (node (node (node (node (node (lf 286725) (lf 1144026463994478620) (lf 286725) (lf 286725)) (node (lf 91277957943850287122169870) (lf 138552156323916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123159329751244) (lf 1022435875286089788) (lf 123159329751244) (lf 123159329751244)) (node (lf 7986667575) (lf 990879885260718112) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957263) (lf 9371873825534146887724) (lf 5435957263) (lf 5435957263)) (node (lf 855785096552530086) (lf 123159664394326) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9224362949183415074970) (lf 6936696424625011425292) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162383)) (node (node (lf 14698373275) (lf 819754093865517108) (lf 14698373275) (lf 14698373275)) (node (lf 34638576148527) (lf 1022424876948422668) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890896033) (lf 6789077440436839301140) (lf 123709890896033) (lf 123709890896033)) (lf 3522875)) (node (node (lf 125355869642914) (lf 9150566945342316298294) (lf 125355869642914) (lf 125355869642914)) (node (lf 1712325) (lf 1022431474957811738) (lf 1712325) (lf 1712325)) (node (lf 2056395) (lf 891795195900248086) (lf 2056395) (lf 2056395)) (lf 3391859))) (node (node (node (lf 303109) (lf 981902372551442460) (lf 303109) (lf 303109)) (node (lf 11879694508) (lf 9371909873022863589454) (lf 11879694508) (lf 11879694508)) (node (lf 51132995510293) (lf 124807723860036) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007707) (lf 855775194974240806) (lf 1007707) (lf 1007707))) (node (node (lf 12013723795) (lf 126455380754476) (lf 12013723795) (lf 12013723795)) (node (lf 34638710399003) (lf 9298167939321234718810) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725987057741) (lf 8117414146134136815628) (lf 68725987057741) (lf 68725987057741)) (lf 3195163)) (node (node (lf 51129505521677) (lf 8412643138097551884340) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228358193) (lf 1022431474152505358) (lf 4228358193) (lf 4228358193)) (node (lf 57731139018789) (lf 7674566191972782178324) (lf 57731139018789) (lf 57731139018789)) (lf 3490125)) (node (node (lf 100067236438178) (lf 112162668904506) (lf 100067236438178) (lf 100067236438178)) (node (lf 14698504387) (lf 124805307940896) (lf 14698504387) (lf 14698504387)) (node (lf 1135037413527748780) (lf 8117360110635189665818) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3539325))) (node (node (node (lf 10403029131) (lf 1144037459110920220) (lf 10403029131) (lf 10403029131)) (node (lf 12282388627) (lf 981902372551442516) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 127558583386206) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523604031) (lf 7305766433879904206896) (lf 8523604031) (lf 8523604031))) (node (node (lf 1474709) (lf 9371783754641110941742) (lf 1474709) (lf 1474709)) (node (lf 4094124085) (lf 136354475212896) (lf 4094124085) (lf 4094124085)) (node (lf 53332690034775) (lf 666610816484802574) (lf 53332690034775) (lf 53332690034775)) (lf 3162407)) (node (node (lf 12819062935) (lf 9371927873127721943092) (lf 12819062935) (lf 12819062935)) (node (lf 466977) (lf 855765299705135124) (lf 466977) (lf 466977)) (node (lf 1071983720075411622) (lf 7969786154746709934100) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3211609)) (node (node (lf 3154485291) (lf 136351925076026) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 1022421580158320678) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958547) (lf 8560036935707285307424) (lf 958547) (lf 958547)) (lf 14630469639))) (node (node (node (lf 112161729912970) (lf 8264952087519248678956) (lf 112161729912970) (lf 112161729912970)) (node (lf 103916265447573) (lf 1144037459110920276) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711885015) (lf 7305577262904345001996) (lf 16711885015) (lf 16711885015)) (node (lf 3293443) (lf 891817186132803646) (lf 3293443) (lf 3293443))) (node (node (lf 5972893717) (lf 117659421818926) (lf 5972893717) (lf 5972893717)) (node (lf 68723570745373) (lf 138555109113976) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690018337) (lf 8560081961807954444302) (lf 53332690018337) (lf 53332690018337)) (lf 3424565)) (node (node (lf 12013838499) (lf 8264979114614571089974) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 1022424877619511318) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 990873288190951444) (lf 909387) (lf 909387)) (lf 3457381)) (node (node (lf 90673421238059478307651596) (lf 1144026463994544204) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405666967695) (lf 1044959919931719728) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121131061) (lf 8117414157129253093408) (lf 8121131061) (lf 8121131061)) (lf 100061195714588)))) (node (node (node (node (lf 286739) (lf 1026933971449659420) (lf 286739) (lf 286739)) (node (lf 105015240155303) (lf 981897974504915022) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107619411) (lf 1022424880303865918) (lf 6107619411) (lf 6107619411)) (node (lf 8121032761) (lf 8560081973902582349860) (lf 8121032761) (lf 8121032761))) (node (node (lf 3288604689) (lf 1144008871808499756) (lf 3288604689) (lf 3288604689)) (node (lf 1515577) (lf 9150611998930776129622) (lf 1515577) (lf 1515577)) (node (lf 53332555817037) (lf 8117288045344570212364) (lf 53332555817037) (lf 53332555817037)) (lf 3326223)) (node (node (lf 33537319477275) (lf 9371765743541136310324) (lf 33537319477275) (lf 33537319477275)) (node (lf 105015911309487) (lf 1022435872064864268) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709823844512) (lf 6789095454835348815892) (lf 123709823844512) (lf 123709823844512)) (lf 3293509)) (node (node (lf 1368103) (lf 8486529194683838267446) (lf 1368103) (lf 1368103)) (node (lf 1908945) (lf 1044959918455324698) (lf 1908945) (lf 1908945)) (node (lf 8389501029) (lf 6789122479731647971354) (lf 8389501029) (lf 8389501029)) (lf 3539315))) (node (node (node (lf 319495) (lf 1135024762163740700) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 9298140911126400680014) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 1022438074980466758) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056411) (lf 7231952435987167510576) (lf 2056411) (lf 2056411))) (node (node (lf 7748434236364146507923) (lf 139649520484396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178115550791936065562) (lf 9371972930014716657754) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 51132995575837) (lf 8117450174931155845132) (lf 51132995575837) (lf 51132995575837)) (lf 3473693)) (node (node (lf 51131384569877) (lf 963869282075836468) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228325409) (lf 1044959917650018318) (lf 4228325409) (lf 4228325409)) (node (lf 128108474179749) (lf 8560009907512451268628) (lf 128108474179749) (lf 128108474179749)) (lf 3178833)) (node (node (lf 1035927981531652258) (lf 12482936890) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 42336231399437) (lf 1022418281489170468) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927727) (lf 8117396139432208695322) (lf 7449927727) (lf 7449927727)) (lf 3441023))) (node (node (node (lf 11476885643) (lf 1135033558256893980) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 14362001492) (lf 1482805) (lf 1482805)) (node (lf 972895731106496662) (lf 7231763265011608305676) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17114808510) (lf 7674728336952530599984) (lf 17114808510) (lf 17114808510))) (node (node (lf 84023517546404981246148614) (lf 9371864819434403758126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064504365) (lf 9372063005305799114848) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701911) (lf 7969669057857863204878) (lf 69825498701911) (lf 69825498701911)) (lf 3309863)) (node (node (lf 87971266216078) (lf 9298167918430513791028) (lf 87971266216078) (lf 87971266216078)) (node (lf 14161633475) (lf 1022431474555158548) (lf 14161633475) (lf 14161633475)) (node (lf 1621361843598295080) (lf 7969822183543728963604) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3391835)) (node (node (lf 11611234467) (lf 927853679062138956) (lf 11611234467) (lf 11611234467)) (node (lf 8707854107422429315212) (lf 1022435873809694758) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 7231916398394055458848) (lf 811091) (lf 811091)) (lf 17046683655))) (node (node (node (lf 43433863536651) (lf 100067101294636) (lf 43433863536651) (lf 43433863536651)) (node (lf 828761849185206420) (lf 15435874388) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52233044189211) (lf 666609716973174796) (lf 52233044189211) (lf 52233044189211)) (node (lf 3514795) (lf 7674737355146901635140) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 9298140893534214635566) (lf 1269787) (lf 1269787)) (node (lf 139100905971885) (lf 1022395190134030348) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321753) (lf 7305766415188206534670) (lf 6510321753) (lf 6510321753)) (lf 3359031)) (node (node (lf 1351717) (lf 112162400469046) (lf 1351717) (lf 1351717)) (node (lf 14430101703) (lf 1022438071759241238) (lf 14430101703) (lf 14430101703)) (node (lf 614443) (lf 7969714098252183502870) (lf 614443) (lf 614443)) (lf 3457383)) (node (node (lf 97318390243469) (lf 9371909871923351961676) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416656526) (lf 1022424879901212728) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7852564565) (lf 7969849211738563002400) (lf 7852564565) (lf 7852564565)) (lf 1144014369366392860)))) (node (node (node (node (lf 1335435) (lf 117653516222492) (lf 1335435) (lf 1335435)) (node (lf 131403519221903) (lf 1144027563506171982) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569923) (lf 1022438074443595838) (lf 14698569923) (lf 14698569923)) (node (lf 136904835801273) (lf 6936768496512700645414) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1543675923) (lf 9371909854331165917228) (lf 1543675923) (lf 1543675923)) (node (lf 8120639541) (lf 9298194958719975735382) (lf 8120639541) (lf 8120639541)) (node (lf 68725718605909) (lf 6936768482219049484300) (lf 68725718605909) (lf 68725718605909)) (lf 3277077)) (node (node (lf 51129237069845) (lf 918833285667848244) (lf 51129237069845) (lf 51129237069845)) (node (lf 140200551866543) (lf 1022398488803180558) (lf 140200551866543) (lf 140200551866543)) (node (lf 827491) (lf 7969687075554907602964) (lf 827491) (lf 827491)) (lf 3227975)) (node (node (lf 88858040197222780681601030) (lf 9150620988537844842550) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107537483) (lf 1022418281220735008) (lf 6107537483) (lf 6107537483)) (node (lf 8389500973) (lf 7969714100451206758426) (lf 8389500973) (lf 8389500973)) (lf 3187075))) (node (node (node (lf 335889) (lf 14630469660) (lf 335889) (lf 335889)) (node (lf 3959840803) (lf 125358150811726) (lf 3959840803) (lf 3959840803)) (node (lf 52232775720983) (lf 1022438075651555408) (lf 52232775720983) (lf 52232775720983)) (node (lf 139104127525053) (lf 8117396151526836600880) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 46732801187861) (lf 9371756733043346669614) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399648923) (lf 138553095848026) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218715) (lf 8117504218126684389388) (lf 139103322218715) (lf 139103322218715)) (lf 3211553)) (node (node (lf 85837127663781805736230924) (lf 1116991671688134708) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516129) (lf 1022407285298987028) (lf 516129) (lf 516129)) (node (lf 1062975421309026468) (lf 738671709057744916) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375445)) (node (node (lf 7046766631) (lf 119859250413626) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114947084) (lf 1022425978070679588) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718439) (lf 8117504225823265783834) (lf 17114718439) (lf 17114718439)) (lf 3277185))) (node (node (node (lf 24740957921293) (lf 17046683676) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593337380) (lf 1008926169741606996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348821) (lf 639588119208902668) (lf 53332287348821) (lf 53332287348821)) (node (lf 1040481) (lf 1044931877553291312) (lf 1040481) (lf 1040481))) (node (node (lf 14429905047) (lf 113261375242286) (lf 14429905047) (lf 14429905047)) (node (lf 4094074925) (lf 136354743648356) (lf 4094074925) (lf 4094074925)) (node (lf 69825364451407) (lf 6493974567954688507918) (lf 69825364451407) (lf 69825364451407)) (lf 3457325)) (node (node (lf 104463940632718) (lf 9371972909123995729972) (lf 104463940632718) (lf 104463940632718)) (node (lf 55531042086981) (lf 124804502634516) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355080093924) (lf 846758100114833428) (lf 136355080093924) (lf 136355080093924)) (lf 3539291)) (node (node (lf 11745452171) (lf 113263388508236) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 1022418282294476848) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056419) (lf 792721501656055840) (lf 2056419) (lf 2056419)) (lf 1135001672419213340))) (node (node (node (lf 11745222795) (lf 9297996777246626889772) (lf 11745222795) (lf 11745222795)) (node (lf 31339772698647) (lf 1144050653250650196) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584816600607743361050) (lf 6789095450437302304780) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211529) (lf 8117540284307098763344) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707979) (lf 8486529190285791756334) (lf 50031738707979) (lf 50031738707979)) (node (lf 138551150149804) (lf 1022405085738827788) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510321697) (lf 7674728318260832927758) (lf 6510321697) (lf 6510321697)) (lf 3522871)) (node (node (lf 88253503491431971867082756) (lf 981884780365381686) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486173379) (lf 1022407285701640218) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056429) (lf 7010555464011580047382) (lf 2056429) (lf 2056429)) (lf 3359083)) (node (node (lf 8707709976289488486564) (lf 9371927886321861476428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 972878682836893752) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147495) (lf 882793494203629600) (lf 8121147495) (lf 8121147495)) (lf 1135009369000722460)))) (node (node (node (node (lf 1597603) (lf 688156) (lf 1597603) (lf 1597603)) (node (lf 8781505959233624260750) (lf 8486466157483194499150) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076869) (lf 1022425980218163268) (lf 51133264076869) (lf 51133264076869)) (node (lf 136904768684216) (lf 8560118003799113007142) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 10403094675) (lf 123156845821996) (lf 10403094675) (lf 10403094675)) (node (lf 136351858475188) (lf 139652339056726) (lf 136351858475188) (lf 136351858475188)) (node (lf 68725718605853) (lf 792710506539778060) (lf 68725718605853) (lf 68725718605853)) (lf 3277079)) (node (node (lf 18143888187405) (lf 9371864822732938641460) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325175) (lf 1022413881966198798) (lf 17114325175) (lf 17114325175)) (node (lf 1876195) (lf 6493974571253223391252) (lf 1876195) (lf 1876195)) (lf 3375437)) (node (node (lf 100617059360931) (lf 139650191573046) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698520779) (lf 1022425977802244128) (lf 14698520779) (lf 14698520779)) (node (lf 15906676909) (lf 6789194537325686030362) (lf 15906676909) (lf 15906676909)) (lf 3416479))) (node (node (node (lf 1006739467) (lf 1026943867054456860) (lf 1006739467) (lf 1006739467)) (node (lf 12148170915) (lf 138552290541646) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 124809066037336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1139548160517701820) (lf 7969840213335401267248) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12080816274) (lf 100067235512366) (lf 12080816274) (lf 12080816274)) (node (lf 9224227824150620029082) (lf 125359358771296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553499295962) (lf 6493920524759159963662) (lf 138553499295962) (lf 138553499295962)) (lf 3195173)) (node (node (lf 10805764239) (lf 9298122882434240004148) (lf 10805764239) (lf 10805764239)) (node (lf 499761) (lf 828743701940862996) (lf 499761) (lf 499761)) (node (lf 108203214782563297027211302) (lf 6936768486617095995412) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3539285)) (node (node (lf 3825606697) (lf 9371954898024021098554) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301381) (lf 124805576376356) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718383) (lf 6789140497428692369440) (lf 17114718383) (lf 17114718383)) (lf 117653516222471))) (node (node (node (lf 81000834017446539126980612) (lf 8264925065921484406828) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916265447603) (lf 1135026961187029076) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691900407449987498008) (lf 6789068428839538032652) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1729451534465302624) (lf 8117423177522647384120) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 3825410071) (lf 981880382318870574) (lf 3825410071) (lf 3825410071)) (node (lf 8389107741) (lf 138553901154406) (lf 8389107741) (lf 8389107741)) (node (lf 53332690051153) (lf 720654012013346830) (lf 53332690051153) (lf 53332690051153)) (lf 3408175)) (node (node (lf 10625756950164750401552) (lf 138550545711156) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 125907840311491) (lf 1022408384944848918) (lf 125907840311491) (lf 125907840311491)) (node (lf 893003) (lf 882786897133862932) (lf 893003) (lf 893003)) (lf 3514795)) (node (node (lf 24741897609229) (lf 1008918473160163404) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644899552838074382) (lf 1022431476434206768) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1728691) (lf 8117396142730743578656) (lf 1728691) (lf 1728691)) (lf 98961684070428))) (node (node (node (lf 113261375774858) (lf 112161729380396) (lf 113261375774858) (lf 113261375774858)) (node (lf 93696104730988573316399126) (lf 9150566962934502342742) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733373595) (lf 8117261023746805940236) (lf 121510733373595) (lf 121510733373595)) (lf 3326217)) (node (node (lf 12550627475) (lf 139649654702126) (lf 12550627475) (lf 12550627475)) (node (lf 8523341883) (lf 1022413881831981068) (lf 8523341883) (lf 8523341883)) (node (lf 6510223393) (lf 7969930266636251168782) (lf 6510223393) (lf 6510223393)) (lf 3391803)) (node (node (lf 125905692565667) (lf 117659958689846) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630405) (lf 1022420479841370138) (lf 1630405) (lf 1630405)) (node (lf 1958091) (lf 8560117995003019984918) (lf 1958091) (lf 1958091)) (lf 3539307)) (node (node (lf 1433647) (lf 125358016593996) (lf 1433647) (lf 1433647)) (node (lf 1513262256791060496) (lf 1044959920468590648) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 8523800663) (lf 8117504229121800667168) (lf 8523800663) (lf 8523800663)) (lf 1008918473160097820))))) (node (node (node (node (node (lf 155659) (lf 113255335444508) (lf 155659) (lf 155659)) (node (lf 91277957943849737030778894) (lf 139651667968076) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 1022438074309378108) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1044923081460269088) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 963864884029325356) (lf 2214731789) (lf 2214731789)) (node (lf 855785096552530070) (lf 9371954913417183887446) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1126020317460381850) (lf 7010483400919983849484) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211535)) (node (node (lf 981886983751221386) (lf 8043600170231632674868) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823216705591) (lf 1022425976460066828) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709622460577) (lf 7969669061156398088212) (lf 123709622460577) (lf 123709622460577)) (lf 3350935)) (node (node (lf 125356406513826) (lf 9371927874227233570870) (lf 125356406513826) (lf 125356406513826)) (node (lf 1777861) (lf 1022435873004388378) (lf 1777861) (lf 1777861)) (node (lf 1663147) (lf 7969930271034297679894) (lf 1663147) (lf 1663147)) (lf 3424627))) (node (node (node (lf 565253) (lf 1008923970718318620) (lf 565253) (lf 565253)) (node (lf 11879694508) (lf 8265123242996786741326) (lf 11879694508) (lf 11879694508)) (node (lf 102762974726248130400632900) (lf 1044959921273897028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007675) (lf 891803991993270310) (lf 1007675) (lf 1007675))) (node (node (lf 14161207443) (lf 9371981911925203976236) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 9371954915616207143002) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555702301) (lf 846753702068322316) (lf 53332555702301) (lf 53332555702301)) (lf 3277083)) (node (node (lf 51131384602653) (lf 113261777895476) (lf 51131384602653) (lf 51131384602653)) (node (lf 4228358177) (lf 1022435872199081998) (lf 4228358177) (lf 4228358177)) (node (lf 107598678076773038304280644) (lf 7969714097152671875092) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3539277)) (node (node (lf 126455515504802) (lf 9371864826031473524794) (lf 126455515504802) (lf 126455515504802)) (node (lf 14698504331) (lf 1044959918857977888) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 792718203121172506) (lf 1957999) (lf 1957999)) (lf 3359103))) (node (node (node (lf 11476770955) (lf 15301640220) (lf 11476770955) (lf 11476770955)) (node (lf 12550824099) (lf 1008923970718318676) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 5460875833932270125068) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457101795695841518534718) (lf 7969849220534656024624) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1237015) (lf 7896125293534955274286) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 138553498501216) (lf 4094124077) (lf 4094124077)) (node (lf 53332690034767) (lf 6124994650483552600078) (lf 53332690034767) (lf 53332690034767)) (lf 3211559)) (node (node (lf 12819062927) (lf 8412724202890844700724) (lf 12819062927) (lf 12819062927)) (node (lf 401441) (lf 1022421578950361108) (lf 401441) (lf 401441)) (node (lf 1908841) (lf 8117360107336654782484) (lf 1908841) (lf 1908841)) (lf 3277145)) (node (node (lf 3959791659) (lf 138550948364346) (lf 3959791659) (lf 3959791659)) (node (lf 8117504253868195217548) (lf 1022424878693253158) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974947) (lf 6789194540624220913696) (lf 974947) (lf 974947)) (lf 15033171973))) (node (node (node (lf 13691617421) (lf 98967589650476) (lf 13691617421) (lf 13691617421)) (node (lf 101716973625493) (lf 15301640276) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950553) (lf 7674512144379207122956) (lf 16711950553) (lf 16711950553)) (node (lf 3326211) (lf 7969930293024530235454) (lf 3326211) (lf 3326211))) (node (node (lf 3825475609) (lf 9298122879135705120814) (lf 3825475609) (lf 3825475609)) (node (lf 103916399665325) (lf 139654620758136) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510338129) (lf 7969840194643703595022) (lf 6510338129) (lf 6510338129)) (lf 3473717)) (node (node (lf 11476983971) (lf 102266795671606) (lf 11476983971) (lf 11476983971)) (node (lf 12027664488512300269574) (lf 1022425977131155478) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 909355) (lf 6493947550754970746902) (lf 909355) (lf 909355)) (lf 3506533)) (node (node (lf 90673421238057828838834188) (lf 117661435084876) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071971074416656582) (lf 846777891659677752) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8389566565) (lf 846764697184600096) (lf 8389566565) (lf 8389566565)) (lf 981884780365135900)))) (node (node (node (node (lf 548883) (lf 13825064988) (lf 548883) (lf 548883)) (node (lf 97318524477583) (lf 1026933971449708622) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698602707) (lf 1022425979815510078) (lf 14698602707) (lf 14698602707)) (node (lf 8120901689) (lf 8560118002699601379364) (lf 8120901689) (lf 8120901689))) (node (node (lf 5436088337) (lf 8265105209906579554348) (lf 5436088337) (lf 5436088337)) (node (lf 3825655861) (lf 9298185951520720978006) (lf 3825655861) (lf 3825655861)) (node (lf 68725987057755) (lf 720652912501719052) (lf 68725987057755) (lf 68725987057755)) (lf 3178773)) (node (node (lf 51129505521691) (lf 102266661453876) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819325111) (lf 1022438071088152588) (lf 12819325111) (lf 12819325111)) (node (lf 123709823778976) (lf 6936669407425293664276) (lf 123709823778976) (lf 123709823778976)) (lf 3342661)) (node (node (lf 30239724216359) (lf 125356540198966) (lf 30239724216359) (lf 30239724216359)) (node (lf 1908953) (lf 1022407286104293408) (lf 1908953) (lf 1908953)) (node (lf 7315693645) (lf 6936696432321592819738) (lf 7315693645) (lf 7315693645)) (lf 3252619))) (node (node (node (lf 581639) (lf 1144031961552699420) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 9371927887421373104206) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400518164) (lf 124807858077766) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056379) (lf 7305739412282139934768) (lf 2056379) (lf 2056379))) (node (node (lf 1220629) (lf 9372062976718496792620) (lf 1220629) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 126458467762266) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718556701) (lf 882782499087351820) (lf 68725718556701) (lf 68725718556701)) (lf 3490077)) (node (node (lf 85837127663781805736280084) (lf 981883680853753908) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516153) (lf 1022399588717477908) (lf 516153) (lf 516153)) (node (lf 1062977070778040516) (lf 6493992585651732906004) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3244369)) (node (node (lf 2751782949) (lf 1116994970223018042) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 1022420480512458788) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 8117414153830718210074) (lf 8523735119) (lf 8523735119)) (lf 3473791))) (node (node (node (lf 13624369291) (lf 1144040757645852700) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286629) (lf 1117010363385823316) (lf 33538930286629) (lf 33538930286629)) (node (lf 118761685827734) (lf 7305550241306580729868) (lf 118761685827734) (lf 118761685827734)) (node (lf 140204511707326) (lf 8117450194722365145136) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 12282159251) (lf 927837186387722286) (lf 12282159251) (lf 12282159251)) (node (lf 33539064504349) (lf 9372081019704308629600) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701903) (lf 7231817309306648477710) (lf 69825498701903) (lf 69825498701903)) (lf 3375405)) (node (node (lf 104464343318678) (lf 9371954894725486215220) (lf 104464343318678) (lf 104464343318678)) (node (lf 8338874188302428700867) (lf 1022435872601735188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835916005) (lf 8117396136133673811988) (lf 136904835916005) (lf 136904835916005)) (lf 3440987)) (node (node (lf 12550774955) (lf 7896134317226884448332) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898083468) (lf 1022438072832983078) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 7674638256163890004000) (lf 811059) (lf 811059)) (lf 837764092583575580))) (node (node (node (lf 9961448974183116652550) (lf 9371765739143089799212) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 846776247694688404) (lf 16643981396) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 104576584825608357357961290) (lf 6493929530858903093260) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3547567) (lf 891820484667686980) (lf 3547567) (lf 3547567))) (node (node (lf 32437539397651) (lf 9371927869829187059758) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916332548268) (lf 1022398488668962828) (lf 103916332548268) (lf 103916332548268)) (node (lf 53332555800609) (lf 7674701296663068655630) (lf 53332555800609) (lf 53332555800609)) (lf 3408183)) (node (node (lf 55528357437477) (lf 113261912113206) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503843527) (lf 124804636852246) (lf 15503843527) (lf 15503843527)) (node (lf 109412288176133264657432618) (lf 720658410059857942) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3506535)) (node (node (lf 103915728511117) (lf 8265123241897275113548) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071971074416623758) (lf 1022431476971077688) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7852564533) (lf 8117423164328507850784) (lf 7852564533) (lf 7852564533)) (lf 102260219002908)))) (node (node (node (node (lf 1597579) (lf 119852807913500) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651750) (lf 8043744299713359953998) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 104460249186366) (lf 14698569875) (lf 14698569875)) (node (lf 16712007896) (lf 7231916401692590342182) (lf 16712007896) (lf 16712007896))) (node (node (lf 1812111379) (lf 119858310889516) (lf 1812111379) (lf 1812111379)) (node (lf 94300641405253634983526424) (lf 9371981935014948159574) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 51133398294557) (lf 7010555458514021908492) (lf 51133398294557) (lf 51133398294557)) (lf 3162391)) (node (node (lf 33537051025421) (lf 8265060178308352278580) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325179) (lf 1022399588314824718) (lf 17114325179) (lf 17114325179)) (node (lf 843875) (lf 8117261028144852451348) (lf 843875) (lf 843875)) (lf 3260743)) (node (node (lf 88859811084653856798556166) (lf 9371981917422762115126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5167996939) (lf 1022420480244023328) (lf 5167996939) (lf 5167996939)) (node (lf 7315497005) (lf 8117288053041151606810) (lf 7315497005) (lf 7315497005)) (lf 3219847))) (node (node (node (lf 335897) (lf 1117012562409111580) (lf 335897) (lf 335897)) (node (lf 3959840787) (lf 9150611994532729618510) (lf 3959840787) (lf 3959840787)) (node (lf 48934106488855) (lf 124808529166416) (lf 48934106488855) (lf 48934106488855)) (node (lf 139105000063196) (lf 828759094768107568) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 83417800140907063963435012) (lf 6863008546213539004462) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916399583387) (lf 139652607492186) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766861) (lf 936825694615896076) (lf 139103053766861) (lf 139103053766861)) (lf 3244321)) (node (node (lf 10805797015) (lf 1144013269855010868) (lf 10805797015) (lf 10805797015)) (node (lf 4094107697) (lf 1022408384810631188) (lf 4094107697) (lf 4094107697)) (node (lf 57731273252903) (lf 6494001592850987663380) (lf 57731273252903) (lf 57731273252903)) (lf 3424597)) (node (node (lf 3288670245) (lf 9371927876426256826426) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939107644646129676) (lf 1022431475628900388) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911055) (lf 990876586725834778) (lf 16040911055) (lf 16040911055)) (lf 11543085063))) (node (node (node (lf 42334217805837) (lf 1144050653250650140) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593337364) (lf 1026940568519524436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426882133) (lf 5682263784414951669772) (lf 66526426882133) (lf 66526426882133)) (node (lf 1024121) (lf 7231970454783723536440) (lf 1024121) (lf 1024121))) (node (node (lf 117659959222418) (lf 9298086850338686091310) (lf 117659959222418) (lf 117659959222418)) (node (lf 4094074909) (lf 138553766936676) (lf 4094074909) (lf 4094074909)) (node (lf 69825364418639) (lf 6789122473134578204686) (lf 69825364418639) (lf 69825364418639)) (lf 3506477)) (node (node (lf 1318945) (lf 126455917625396) (lf 1318945) (lf 1318945)) (node (lf 11953868503918561476612) (lf 1044959918052671508) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 909421) (lf 8560136008302017871892) (lf 909421) (lf 909421)) (lf 3277151)) (node (node (lf 12550758563) (lf 9371873843126332932172) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784527) (lf 1022420481317765168) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056403) (lf 6936804522011184791584) (lf 2056403) (lf 2056403)) (lf 1144008871808172060))) (node (node (node (lf 13892706443) (lf 9371783753541599313964) (lf 13892706443) (lf 13892706443)) (node (lf 34638307581975) (lf 1144052852273938516) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825607806998102042) (lf 6936669403027247153164) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227913) (lf 972891875030270032) (lf 3227913) (lf 3227913))) (node (node (lf 10404368996933625331722) (lf 126455514972206) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1564735) (lf 1022407284762116108) (lf 1564735) (lf 1564735)) (node (lf 6510288977) (lf 7969876223440722624526) (lf 6510288977) (lf 6510288977)) (lf 3178809)) (node (node (lf 88255274378863047984037892) (lf 12214501430) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044291) (lf 1022408385213284378) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941707) (lf 7231916392896497319958) (lf 1941707) (lf 1941707)) (lf 3391851)) (node (node (lf 8707655931444491223180) (lf 123158993305676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523155985) (lf 990893079735795768) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121147479) (lf 7674737335355692335136) (lf 8121147479) (lf 8121147479)) (lf 1144016568389681180)))) (node (node (node (node (lf 106663500726410) (lf 136347495596060) (lf 106663500726410) (lf 106663500726410)) (node (lf 1450033) (lf 117661569302606) (lf 1450033) (lf 1450033)) (node (lf 51133264076821) (lf 1022431477776384068) (lf 51133264076821) (lf 51133264076821)) (node (lf 136904768684216) (lf 7969840207837843128358) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 12013707411) (lf 9298167914032467279916) (lf 12013707411) (lf 12013707411)) (node (lf 16644513974) (lf 9372062999808240975958) (lf 16644513974) (lf 16644513974)) (node (lf 53332555767885) (lf 6936804511016068513804) (lf 53332555767885) (lf 53332555767885)) (lf 3293463)) (node (node (lf 33537319477269) (lf 7896134304032744914996) (lf 33537319477269) (lf 33537319477269)) (node (lf 17114325167) (lf 1022418280012775438) (lf 17114325167) (lf 17114325167)) (node (lf 1892579) (lf 6789122476433113088020) (lf 1892579) (lf 1892579)) (lf 3391821)) (node (node (lf 127005338427555) (lf 9372062982216054931510) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893198019) (lf 1022431475360464928) (lf 13893198019) (lf 13893198019)) (node (lf 16980484301) (lf 6936768489915630878746) (lf 16980484301) (lf 16980484301)) (lf 3441021))) (node (node (node (lf 1812045835) (lf 1035951066443415580) (lf 1812045835) (lf 1812045835)) (node (lf 12148170899) (lf 139651802185806) (lf 12148170899) (lf 12148170899)) (node (lf 103367511405016791359471638) (lf 1044959922616074328) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089087) (lf 8117414165925346115632) (lf 2089087) (lf 2089087))) (node (node (lf 1220754) (lf 9297978763947629002798) (lf 1220754) (lf 1220754)) (node (lf 9224218816401005428890) (lf 9371972933313251541088) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1135030266232520908) (lf 7231790287708884205582) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3227941)) (node (node (lf 12819112087) (lf 9371909858729212428340) (lf 12819112087) (lf 12819112087)) (node (lf 499745) (lf 1022418280415428628) (lf 499745) (lf 499745)) (node (lf 1071984270166999238) (lf 7010555462912068419604) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3424599)) (node (node (lf 7046832169) (lf 8486529196882861523002) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301325) (lf 1044959919126413348) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040714415) (lf 8560027928508030550048) (lf 16040714415) (lf 16040714415)) (lf 1008923970718318597))) (node (node (node (lf 81000834017453136398098436) (lf 95669054717996) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 101716973740197) (lf 1144034160575987796) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691900407449987481624) (lf 6936642381429482881036) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3162371) (lf 882808887366418492) (lf 3162371) (lf 3162371))) (node (node (lf 5972893719) (lf 11677630510) (lf 5972893719) (lf 5972893719)) (node (lf 33538661785629) (lf 139653412798566) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510338141) (lf 6789194530728616263694) (lf 6510338141) (lf 6510338141)) (lf 3457327)) (node (node (lf 1835169) (lf 139650057355316) (lf 1835169) (lf 1835169)) (node (lf 15369609413) (lf 1022413882503069718) (lf 15369609413) (lf 15369609413)) (node (lf 892971) (lf 8117504222524730900500) (lf 892971) (lf 892971)) (lf 3375461)) (node (node (lf 26941055082509) (lf 13690896460) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300559) (lf 1022435874480783408) (lf 114912858300559) (lf 114912858300559)) (node (lf 137454121795762) (lf 828750298675085344) (lf 137454121795762) (lf 137454121795762)) (lf 12080021532))) (node (node (node (lf 1140973581) (lf 9371864818334892130348) (lf 1140973581) (lf 1140973581)) (node (lf 105015777091751) (lf 9298140915524447191126) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126020867820241098) (lf 693631314737446924) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3195149)) (node (node (lf 14698111123) (lf 9372062977818008420398) (lf 14698111123) (lf 14698111123)) (node (lf 4228309039) (lf 1022418279878557708) (lf 4228309039) (lf 4228309039)) (node (lf 106389051217826615441096736) (lf 972855591146553358) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3440955)) (node (node (lf 125906229436579) (lf 9298122883533751631926) (lf 125906229436579) (lf 125906229436579)) (node (lf 1712327) (lf 1022421579353014298) (lf 1712327) (lf 1712327)) (node (lf 1958059) (lf 7969840199041750106134) (lf 1958059) (lf 1958059)) (lf 3285391)) (node (node (lf 26941189316623) (lf 9371972922318135263308) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573325) (lf 1022424880169648188) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800631) (lf 936836689732173856) (lf 8523800631) (lf 8523800631)) (lf 13690830876))))) (node (node (node (node (node (lf 286731) (lf 963883575726948380) (lf 286731) (lf 286731)) (node (lf 105015240155307) (lf 9372062994310682837068) (lf 105015240155307) (lf 105015240155307)) (node (lf 5839167571) (lf 124807186989116) (lf 5839167571) (lf 5839167571)) (node (lf 66528440164409) (lf 6789194542823244169252) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 3288473613) (lf 981879282807242796) (lf 3288473613) (lf 3288473613)) (node (lf 828762948696850582) (lf 8486529212276024311894) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1810525) (lf 7674566187574735667212) (lf 1810525) (lf 1810525)) (lf 3244303)) (node (node (lf 18143888236565) (lf 8264961099116549947444) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705583) (lf 1022431474018287628) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709823844560) (lf 5903651739295679725588) (lf 123709823844560) (lf 123709823844560)) (lf 3547567)) (node (node (lf 1026919682631049378) (lf 123157516910646) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1908933) (lf 1022438072027676698) (lf 1908933) (lf 1908933)) (node (lf 9224444023323630321834) (lf 6051252716781923729434) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473779))) (node (node (node (lf 122887) (lf 14362001436) (lf 122887) (lf 122887)) (node (lf 1450158) (lf 119860592590926) (lf 1450158) (lf 1450158)) (node (lf 102762089264516544363790356) (lf 1022431477910601798) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2072827) (lf 6936804530807277813808) (lf 2072827) (lf 2072827))) (node (node (lf 12013756563) (lf 136350985551916) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 8486529214475047567450) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 8117423153333391573004) (lf 68725987057693) (lf 68725987057693)) (lf 3375389)) (node (node (lf 33537050976269) (lf 9150512901047276126260) (lf 33537050976269) (lf 33537050976269)) (node (lf 516157) (lf 1022438071222370318) (lf 516157) (lf 516157)) (node (lf 107598678076773038304280612) (lf 8117288049742616723476) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457359)) (node (node (lf 126456052375714) (lf 927843783457488954) (lf 126456052375714) (lf 126456052375714)) (node (lf 1679437) (lf 1022408385884373028) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 6936804518712649908250) (lf 8523735143) (lf 8523735143)) (lf 3383707))) (node (node (node (lf 13624254603) (lf 1144039658134208540) (lf 13624254603) (lf 13624254603)) (node (lf 12550824083) (lf 1026938369496236116) (lf 12550824083) (lf 12550824083)) (node (lf 118761685926086) (lf 5903597691702104670220) (lf 118761685926086) (lf 118761685926086)) (node (lf 17114808558) (lf 8117423173124600873008) (lf 17114808558) (lf 17114808558))) (node (node (lf 10256632912558071889926) (lf 8043699246124900122670) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4094124061) (lf 139653010145376) (lf 4094124061) (lf 4094124061)) (node (lf 69825498701915) (lf 7231799294908138962958) (lf 69825498701915) (lf 69825498701915)) (lf 3227943)) (node (node (lf 12819030159) (lf 8486511179185817124916) (lf 12819030159) (lf 12819030159)) (node (lf 4765294659) (lf 1022424877485293588) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 792714904586289172) (lf 66527500755045) (lf 66527500755045)) (lf 3342681)) (node (node (lf 3959808043) (lf 139650460008506) (lf 3959808043) (lf 3959808043)) (node (lf 8707800064226900869260) (lf 1022425978204897318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 6936768493214165762080) (lf 974931) (lf 974931)) (lf 16912449541))) (node (node (node (lf 1171471) (lf 9371756731943835041836) (lf 1171471) (lf 1171471)) (node (lf 846777897163571364) (lf 1135032458745249876) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 136354476007638) (lf 7969660049559096819724) (lf 136354476007638) (lf 136354476007638)) (node (lf 3416479) (lf 936853182406590526) (lf 3416479) (lf 3416479))) (node (node (lf 5972959257) (lf 9371909855430677545006) (lf 5972959257) (lf 5972959257)) (node (lf 139100906021045) (lf 139654889193596) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338081) (lf 8117414147233648443406) (lf 6510338081) (lf 6510338081)) (lf 3506485)) (node (node (lf 12013854883) (lf 9371783759039157452854) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106338197510) (lf 1022431474689376278) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 811083) (lf 7674539171474529533974) (lf 811083) (lf 811083)) (lf 3408231)) (node (node (lf 103915460059277) (lf 9150548943038434689100) (lf 103915460059277) (lf 103915460059277)) (node (lf 936862535504150670) (lf 846777893270290488) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8389566549) (lf 8560136014899087638560) (lf 8389566549) (lf 8389566549)) (lf 12214255644)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135020364117164060) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015240155279) (lf 13825114190) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134467) (lf 1022431477373730878) (lf 14430134467) (lf 14430134467)) (node (lf 66527500640313) (lf 8117423166527531106340) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5436219409) (lf 117659287601196) (lf 5436219409) (lf 5436219409)) (node (lf 3825655849) (lf 9371972927815693402198) (lf 3825655849) (lf 3825655849)) (node (lf 53332555816989) (lf 7231862344203410636812) (lf 53332555816989) (lf 53332555816989)) (lf 3195157)) (node (node (lf 15944730714125) (lf 9297996781644673400884) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866551) (lf 124803965763596) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709555343520) (lf 7010456383720266088468) (lf 123709555343520) (lf 123709555343520)) (lf 3162439)) (node (node (lf 30239724199971) (lf 9150611981338590085174) (lf 30239724199971) (lf 30239724199971)) (node (lf 5302231115) (lf 1022408385615937568) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 7010483408616565243930) (lf 7315693613) (lf 7315693613)) (lf 3408249))) (node (node (node (lf 139271) (lf 1008926169741606940) (lf 139271) (lf 139271)) (node (lf 3959857203) (lf 123159127523406) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1044959921408114758) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 7674674293757002055728) (lf 2072701) (lf 2072701))) (node (node (lf 46731190509587) (lf 8043591159733843034158) (lf 46731190509587) (lf 46731190509587)) (node (lf 105016045559979) (lf 9371981937213971415130) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725718491165) (lf 891789698342109196) (lf 68725718491165) (lf 68725718491165)) (lf 3522845)) (node (node (lf 85837127663781805736280076) (lf 1026919677798547508) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228259873) (lf 1022401787740766228) (lf 4228259873) (lf 4228259873)) (node (lf 1062977070778040484) (lf 7231862348601457147924) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3260753)) (node (node (lf 3288670247) (lf 117660227125306) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140365) (lf 1022421580024102948) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735087) (lf 846761398649716762) (lf 8523735087) (lf 8523735087)) (lf 3506559))) (node (node (node (lf 7453250302387237781643) (lf 16643981340) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 1135024762163740756) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211594469526) (lf 7969633027961332547596) (lf 118211594469526) (lf 118211594469526)) (node (lf 1040509) (lf 8560181059691454447664) (lf 1040509) (lf 1040509))) (node (node (lf 14429642899) (lf 7896134300734210031662) (lf 14429642899) (lf 14429642899)) (node (lf 33539064438813) (lf 126459138850916) (lf 33539064438813) (lf 33539064438813)) (node (lf 52232909938767) (lf 8117261024846317568014) (lf 52232909938767) (lf 52232909938767)) (lf 3391789)) (node (node (lf 104464343318670) (lf 125356405981236) (lf 104464343318670) (lf 104464343318670)) (node (lf 1613893) (lf 1022438071625023508) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 8560117993903508357140) (lf 16712016103) (lf 16712016103)) (lf 3473755)) (node (node (lf 11745452195) (lf 8043708269816829296716) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 124805710594086) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 7969786161343779700768) (lf 679987) (lf 679987)) (lf 1008900880973791260))) (node (node (node (lf 9961593089371192508422) (lf 8264979109117012951084) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1499191) (lf 16912449620) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 5903651734897633214476) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 936856480941473860) (lf 3383707) (lf 3383707))) (node (node (lf 32437539397643) (lf 123156980039726) (lf 32437539397643) (lf 32437539397643)) (node (lf 138551150198964) (lf 1022399588180606988) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510321745) (lf 855762000834707470) (lf 6510321745) (lf 6510321745)) (lf 3424567)) (node (node (lf 55528894308389) (lf 9150512902146787754038) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503909063) (lf 1044959918186889238) (lf 15503909063) (lf 15503909063)) (node (lf 1958125) (lf 6936723451720333836310) (lf 1958125) (lf 1958125)) (lf 3539303)) (node (node (lf 103915460010125) (lf 119860458373196) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071970524325265550) (lf 972878681226281016) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852433461) (lf 855771896439357472) (lf 7852433461) (lf 7852433461)) (lf 981886979388424220)))) (node (node (node (node (lf 1335443) (lf 123151745450012) (lf 1335443) (lf 1335443)) (node (lf 8781442908838841073806) (lf 8265105228598277226574) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 981902380672499858) (lf 124807321206846) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712007864) (lf 7969786164642314584102) (lf 16712007864) (lf 16712007864))) (node (node (lf 1812127763) (lf 9371927868729675431980) (lf 1812127763) (lf 1812127763)) (node (lf 136901614297269) (lf 136353804124246) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718605901) (lf 7305703363693911605260) (lf 68725718605901) (lf 68725718605901)) (lf 3211543)) (node (node (lf 51129237069837) (lf 112162266251316) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819292335) (lf 1022407284896333838) (lf 12819292335) (lf 12819292335)) (node (lf 811075) (lf 693635712783958036) (lf 811075) (lf 811075)) (lf 3293511)) (node (node (lf 88859811120682653817520134) (lf 136351656640566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107553867) (lf 1022421579755667488) (lf 6107553867) (lf 6107553867)) (node (lf 16980484325) (lf 720660609083113498) (lf 16980484325) (lf 16980484325)) (lf 3375485))) (node (node (node (lf 9740061028098951397380) (lf 1135026961187029020) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 12282405043) (lf 126457662455886) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 1044959922079203408) (lf 52232641372183) (lf 52232641372183)) (node (lf 139105000063164) (lf 8560118009296671146032) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 83418980732527781374738436) (lf 8043600166933097791534) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911211163) (lf 9372063002007264231514) (lf 105015911211163) (lf 105015911211163)) (node (lf 139103322218701) (lf 972854491634925580) (lf 139103322218701) (lf 139103322218701)) (lf 3277089)) (node (node (lf 10805797007) (lf 117659824472116) (lf 10805797007) (lf 10805797007)) (node (lf 499769) (lf 792714904921833492) (lf 499769) (lf 499769)) (node (lf 108203214782563847118798918) (lf 7674593213570546450452) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473749)) (node (node (lf 3825541157) (lf 123157785346106) (lf 3825541157) (lf 3825541157)) (node (lf 121509793849541) (lf 1022435873675477028) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 6125057710773940551712) (lf 16040911023) (lf 16040911023)) (lf 12482723845))) (node (node (node (lf 80999653353768227677749252) (lf 1144052852273938460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 93091568025196665124454420) (lf 14630469716) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769429) (lf 5903624713299868942348) (lf 66526963769429) (lf 66526963769429)) (node (lf 1024097) (lf 7969840217733447778360) (lf 1024097) (lf 1024097))) (node (node (lf 1677910037) (lf 9371873826633658515502) (lf 1677910037) (lf 1677910037)) (node (lf 4094009373) (lf 139653278580836) (lf 4094009373) (lf 4094009373)) (node (lf 12913153249393756520526) (lf 7305631307199385174030) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3522861)) (node (node (lf 2214830097) (lf 9371981916323250487348) (lf 2214830097) (lf 2214830097)) (node (lf 11953940565910645915652) (lf 1022401787874983958) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 893027) (lf 8117423157731438084116) (lf 893027) (lf 893027)) (lf 3318163)) (node (node (lf 12550758539) (lf 963882476215369804) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 1022421580829409328) (lf 52232104501263) (lf 52232104501263)) (node (lf 1859795) (lf 7010591498306157215776) (lf 1859795) (lf 1859795)) (lf 819750793317302300))) (node (node (node (lf 113811198697611) (lf 7896125292435443646508) (lf 113811198697611) (lf 113811198697611)) (node (lf 93696104730989123407855654) (lf 8265123247394833252438) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 7010456379322219577356) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260681) (lf 990906273539784784) (lf 3260681) (lf 3260681))) (node (node (lf 10404369013426366930962) (lf 136351119769646) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4228341815) (lf 1022408384273760268) (lf 4228341815) (lf 4228341815)) (node (lf 53332287299617) (lf 882783598598979598) (lf 53332287299617) (lf 53332287299617)) (lf 3277113)) (node (node (lf 88255274414891845003001860) (lf 1116992771199762486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 1022413882771505178) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941675) (lf 792716004097916950) (lf 1941675) (lf 1941675)) (lf 3457387)) (node (node (lf 8707709976289488486540) (lf 9298167931624653324364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396644407632502292496) (lf 1022438074040942648) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147447) (lf 891800693458386976) (lf 8121147447) (lf 8121147447)) (lf 112155823800348)))) (node (node (node (node (lf 106501) (lf 138546787287068) (lf 106501) (lf 106501)) (node (lf 3288719405) (lf 9150548944137946316878) (lf 3288719405) (lf 3288719405)) (node (lf 64327403610181) (lf 1022435875822960708) (lf 64327403610181) (lf 64327403610181)) (node (lf 1024123) (lf 8117414160427787976742) (lf 1024123) (lf 1024123))) (node (node (lf 14161191059) (lf 9371954890327439704108) (lf 14161191059) (lf 14161191059)) (node (lf 16644513972) (lf 9372081014206750490710) (lf 16644513972) (lf 16644513972)) (node (lf 68725987057749) (lf 7969822179145682452492) (lf 68725987057749) (lf 68725987057749)) (lf 3326231)) (node (node (lf 51129505521685) (lf 8043708256622689763380) (lf 51129505521685) (lf 51129505521685)) (node (lf 1144019321196298414) (lf 1022424877082640398) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1859779) (lf 6936696429023057936404) (lf 1859779) (lf 1859779)) (lf 3440973)) (node (node (lf 127005875298467) (lf 9372080996614564446262) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698537163) (lf 1022435873407041568) (lf 14698537163) (lf 14698537163)) (node (lf 16980484269) (lf 7010555466210603302938) (lf 16980484269) (lf 16980484269)) (lf 3473789))) (node (node (node (lf 1812062219) (lf 15033171996) (lf 1812062219) (lf 1812062219)) (node (lf 12550856883) (lf 9372062995410194464846) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038389123694614) (lf 124809334472796) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800671) (lf 846773493277622320) (lf 8523800671) (lf 8523800671))) (node (node (lf 12080816274) (lf 8264979110216524578862) (lf 12080816274) (lf 12080816274)) (node (lf 9224227823600260169882) (lf 126458870415456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553297944780) (lf 7674512145478718750734) (lf 138553297944780) (lf 138553297944780)) (lf 3260709)) (node (node (lf 12819112079) (lf 119858847760436) (lf 12819112079) (lf 12819112079)) (node (lf 3825606689) (lf 846758100450377748) (lf 3825606689) (lf 3825606689)) (node (lf 1071984270166999206) (lf 7305703368091958116372) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3490135)) (node (node (lf 7046897705) (lf 125356808634426) (lf 7046897705) (lf 7046897705)) (node (lf 121509793800333) (lf 1022418281623388198) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712428351662) (lf 6789149504627947126816) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1117010363385823237))) (node (node (node (lf 11543879818) (lf 9371729710346070769708) (lf 11543879818) (lf 11543879818)) (node (lf 103915996995749) (lf 15033172052) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101272279) (lf 7010429357724455305228) (lf 15101272279) (lf 15101272279)) (node (lf 3195139) (lf 972880879913992252) (lf 3195139) (lf 3195139))) (node (node (lf 2214797333) (lf 1144009971320127534) (lf 2214797333) (lf 2214797333)) (node (lf 68723570810925) (lf 9298276032309361573990) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690018385) (lf 7305703364793423233038) (lf 53332690018385) (lf 53332690018385)) (lf 3522863)) (node (node (lf 2617548835) (lf 9372062981116543303732) (lf 2617548835) (lf 2617548835)) (node (lf 125358017388738) (lf 1022420479572934678) (lf 125358017388738) (lf 125358017388738)) (node (lf 909411) (lf 936830092662407188) (lf 909411) (lf 909411)) (lf 3391845)) (node (node (lf 59926403915789) (lf 1117004865827668044) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967751) (lf 1022438073504071728) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389599349) (lf 8560118000500578123808) (lf 8389599349) (lf 8389599349)) (lf 1144013269854748700))) (node (node (node (lf 2214731791) (lf 927836086876094508) (lf 2214731791) (lf 2214731791)) (node (lf 105015777091735) (lf 9371927891819419615318) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126020867820241050) (lf 6493974566855176880140) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3244301)) (node (node (lf 12550627467) (lf 9372080992216517935150) (lf 12550627467) (lf 12550627467)) (node (lf 8523341879) (lf 1022420478901846028) (lf 8523341879) (lf 8523341879)) (node (lf 123709890961617) (lf 5903633724897170210836) (lf 123709890961617) (lf 123709890961617)) (lf 3473723)) (node (node (lf 125906229502117) (lf 9371909859828724056118) (lf 125906229502117) (lf 125906229502117)) (node (lf 1777863) (lf 1022424877887946778) (lf 1777863) (lf 1777863)) (node (lf 1859787) (lf 8117414151631694954518) (lf 1859787) (lf 1859787)) (lf 3482023)) (node (node (lf 34637770711055) (lf 9371981929517390020684) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101206735) (lf 1022425979681292348) (lf 15101206735) (lf 15101206735)) (node (lf 7986798679) (lf 8117540257918819696672) (lf 7986798679) (lf 7986798679)) (lf 1117004865827602460))))))
set_option maxRecDepth 524288 in
private def p24815 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189c31c41698a4205a21a6c51f0699150e28e85428a5f146c29745318a3614c22a0c51d0a8114fe28e853e8a7b147429e42b98c5a0ae215dc62d05750af631682bc8a67146c299463b8c4e18ea31bc6270c6d18d631386349e2718ac78946478ae615bc323465d8cba003a7c2c08f1e4d3e0e31486469f0323e410f88a89eff16040eb81d50bba3df620784110039110607180250881389e7138dd50682371a713c343068a389a7bdc5a70a713de62c7817103c13dde11f830d1df93dd61a18dd09ee70d041a28ddc9edf17e42fd8a929d2b04fc287452d9d2a14b2653cca71aae046c6f649f1874201d402749e186fe0e141a648019ede20044f0849513e131ee083811b18f53dc614c86169ccf399c08f812318d5399e6b1811b1971398e6428d21025237b2677ccef1cce0f4c7314cd199a2330c0878c529edf3dbc255849914b53dbe40f8491106d1be628a85ab0c02064429c466f8cde1be27b6c6e50da71dfc3694f6b821e2dc27b4c36318593d9e6c48d1b021e31fa7b2c1c71e313a260e38e889e8b102c268846e8e4f1dfc3934c838eee320c0878d8c8eef041c08d8c74888310847a243ab888217721d4c58d0bda144c31281c7045e0a9437c86ff0f4e1dfc3ae87770a4a15b41d583a9160d3d8e280815c9ec33c747ae476384a61d8c3bf86e49ebf07141628f189e9f087c7a74f5d845a0a3413b4f5b8dba1bfa7acc2ef03f13ac675885d09eaf08dc7ab46d98f4e1b627abc29704d53d560b88bac9ea706b45e84f518412083c15f4f41806e3d0402e4f4f838608027a6c4610c293d2e3bf87628ceb1e3433a80369e4f0fe479380368ec31d843c8879c9e93082c0d247418e821a563c986949e8f1dac3a747838f361e0c2e84f2f82b63cbc34c4f4588ba02dc7a1c7430d1f1e543474f418cfa19ca4edc48d13b527b652984a913d9276e24b849313b53cfe04980c89e7b3cf426184c5098e288a79ecf3d1462133c5424f3d89a2134c50b4f3b944a135453b4f3994fe13245164f378996133450a49f79e6e3ce44fb849114c13ce6244848b13c13cde55189f1093a296a79ac2fb05f223fa377c7910ddd3cce2f687858f221e142e84f318d621a0e3c986829e5f1e3435a4f259e5e3c9453e4f2f89a21354515467d8f2a19f2796c0d3050d3cae1c486149e5313442698a188cef00dc33b87449e4f19d43c6872c8d7b1a1c3c686bc8ea317ec268840b08de1d443ad87010f5e0aa42b286449e4b134c5104f23855211d4790c7030e0e1d4a39ec7910e791ca63ad87289d6f189407884991d6d3c7e38387029e3b1bc43b5c77f0ed53b7631283051db9080e10f82029e373aac3cb4f198c4a0bdc76e4f178816130c2364f158c5a18da770c5151dc13c4e2bf85d7090514de1b185369e2301541a983b49e1f0e641e14f0d8c5a18e2350c7930d413c2e33b80368cdf19bc3664f098eee15b2783c4b30c713bce31685db048a091c77984848f33104c00e46678cce1e62782c23f1dcd3c0e16b8e3e9e0301e41f543138c5a0c4c78047498f4e1d22780c5bb0c993b7e316823f1dbd3bfe31683150c951b7e31686de9dfb034c144439d87420e7400e453b8a2a14ea77dc51d0b6a0ddc2a14dbd873236f2324c62d0c8d0c6618c86489df3147429081a48ee719bc3b9856c8eeb15b410087750f361b6a77bc6310ada1e5c3d387728cd719ac3a8474b8f361d2a77ac3a51de70e8c00e4ea99d521d2a3b4c7690f553bc628f852100391c863bf87209d2f12dc74b4eef80aa0eca6dec5a11b793bb6204849108d93bae28d85970a5d3ba603c81d106220862773c0d305091b7e0818e848cdb19b436f4ed18c423b42772c33504ed1da63c887689dc7071c1004e839d0615b2770c3630a753b460e18301043e191476882009dbf0c3415c4edd84620a9276dc1c704620ab276cc40708713b5e23683b31dab1d243d3871a9da71d243d387968dbb1dfc36e4ed18dba1dfc3d646778efa19da767c16103093b3613f82989d9707b402f40f9881a11fa07bc0f9000a03da764c09f013a1772763c23905713b1611b82849d73176c2234dd782c2060a6e1c37b06fa0f0a6dec62d039a161a6dbcdb71b8606b46de4db7836606e46db40bb813602ea6ddcdbf1d72375c0da8dba9d8707b41144ec18c52177275fc26d05313af613280ba9d77017c03085a103e51aee3ca86ba9d7305840d34dd79bae37146df820b03511c3e3c9870e8ab7187c37c87010cde19ac3cb875108de11c42e1855b0c613ade15585cf08e519a60b882dd0cd13ad631385970c6d3ace2ab86310f2e157633786f90f020a942b485d08aaf155c2ae85d1054a3ac63c287910df93a3e04c80c08e3f18ac747466989560d4c2f580550a2614a43b086690da21c7c0f2856b07693abe2de83ee9d5b03f4080801c9d571e9c37c4ea98cce1ea273ece7d09093a9e1b8801c83cb16540f24ea5816610a2751c0d308913a8611c826c9d3f0534107814a9d3b146c2964e9b8d321e343434e998c4e3a5e2ce863a9d2b0e1430a4e9386b60072748c62b081a3a3e1cf847c9d0f18ac7434e8d8ca62b72745c7a90df71e6c37d41e580aa0792744c22f05491cae34187930e553a1e1cf8e85881a1212741c79b0ee93a0611f8245034d1e963d387a49cff0b5c02a812e9cfb104c20a801c9cf714742db81a10a85) (q (ReplayFast.packedGroup 6 0x8401280231a5d1d5e20e80b68a9719cc3ab854aa0f3102c2038a5ca0ef41dc4af85ef14e541de2f085e3126941d67be8448a0e7176c22450718396161a837c15f02e507ae0f58182a0db0b0c16982d50f9941ae1078222a0d31abc39d50678ca6214a810c62d204141965448669111d418e5388a0512ba2b5c33488aaa0c301540995041847e410282fc2470579417622980b3080e10a282dc0b520b31a3c34b50578b5e191282ac6e304a9414e17382390c6e15dc15e50518bde413e146822d209b02cc12a504b8ca6196457250498ca62ad2814c2e31f27179c7c95027847e0c3c8139028a08f194c4e350098b1a4022822c22f05860a9a821c2c705ae21c2820c30b03a20afa1dac393076940fe2a68844a07b02cc215503b8b5e23ba353c7490d4d40e64a48abb02e2226a81bc853206b194c41f50339efe0ae2818c59f05d218da815d02b15cd40be3279004a05b0a341168278a02b0a5c80a502b8c9e194c5625029861e1932813c57d057d409632b89b6a047167c31b5021847e17727e0c4511f81407e0b5834f0a6540762da83770a79406e05988528a4f05c42f68526a03315ac15650178b92191280ac23704d1404e73d88f89fb73f6c31b43198b760c62808c5f30f09403e14b8618a01b07242c3500b881211ba804c3530a51401e0bf826ca00b195c563500384723dfc7634fdf85a203c47ef50018ace11b216fc5e90b260b7a7ffc2f50c953ff630085f715b13fee2d788f49ff303c43a842e18bd20b827fbc5910c613f961188fe49feb164c17181e09fe718043018a909fe305fc2974fef8322080278ecf1d04ed0b7e16f86309fdb145430087849d6716c47594feb872e0e4c4e94fe98bbe179c5364fe78cea1a1a7f2c22d12193f8e205840914953f8611882a69fbf156c1534fdd8dd217427edc56f0c993f660c888f89f5b101c7d64fd782fe166c2994fd5858a3f4e0e282a89fa316f42c34fcf847217727e6c1cd1d8d3cfe1cd8f3e9f971ab40974fc98b663e0a7e3c5ef0f091c1e383872c9f8b3d2c2924fc38c2a14f4228836108713f062a286149f7f004c1244fbd8a9a3eda7ddc0b302593ede29e85410ade16dc7db81a29f7316dc29e4fb782c214ba7d9c54f1f6618527dac4b71f213ece2d9837f071a14f27d8c4650a9e1852170c2e10c613ebe1aa8705006d3eb622a84389f57165c31a4fa986fe3e9e1c086148a5b15442964fa5858218c27d1c1d104353e862cb8e9c9e0f0d4c7834f9f8c2e0e3430c4ef7871e3bda7cec4390e7a1d327cdc1d105713b5e2c68ed69e0f1244783875a9f330ff425b850c9f2f1ea43a5875a9f2b3b4c3184f938b2618c27c8c59d0c693e3e2ba86348ee30ff41cc83e48917122c1c987709f1b16ec3264f8b8b763e0a7c4c4250e721d927c2c59d096a18d278dc1c71e353dee1cf84b308f93c6e16886311e360aa27a8c7270e9d3d162ce86369e830e4c2364f3f896211f2791c57b1f053bde30f81c705a23bda78bc4091e130e5c2364f07884a3bb6386874c9db7103423e4ed786a61492768c58b0c613ade0e382ac9d67070c39a43e78af60f9a744c5b91f051d6e1c9875a9cfb00b47c24c7b803e3d023d3c6251e451e6e3118ed68f2b187c759479387263ada3a8c6250ea115663158e7c8aaf15642ab452d8a3614b229bc5ff0a6d1e463158f068f1b16bc768478b8a2a3dea18cc62906311e2608f8c7a8f0f18b47a84777823a1dda3c0c6251d111dfe0148f3e8efb18847a247718c463c5a3afc3031db51d6e3118eec8553189415445258a26149205ac021016905d6011817482ef008c0bb4173804605ca1aac02506a90d5e012835680b7007c02d4057803e015a02cc01f00b1017600f805c819700a406540c980520322063c029018d02e601080b880db009c036406f804e01ba038c02700e106560158194832f00ac0cb41938056064a1acc02506b106660158198816f008405b4367805a0d9a1b4c02d06d10d9601683648a73145429c46cf8f361b3a38ec79b0e391cbe3cd875e8cf71e9c33d46eb8f4e1baa330c77d0cc11c263be87088d931df436446bf8efa1afa344c77d0d111c563be872e8e271df438a46c78f1a1b1a34cc78d0d311a463c686908e0f1e3438946f38e0e1bca374c7070dd11b5e38386d68d5f1c1c357473f8eb61cfa39cc75b0e711c8e3ad87228d5b1d6c35647358efe3c22371c7910dc51c363c887348e0b1c1438647478e0a1d1a398c7050e611c6638287188eaf1d5c3b846cb8eae1b2a360c7570d81197e3ca865e8d471e54351465d8f261972361c7930d8517463c585d08ef71e242e847798f0e174233dc7810ba115b63bd856c8cf31de42b640378cf600da339c679006d19c633980368ccb19c401b400f8cca003a330c661001d198e331800e8cbf197c0074f8786a616342f583b500a207e40b585288e071c0c38387b10c890a9631282a4855b189415642a78c4a0a9a155c625055518c630f86308c8b188432244718c4611c223ac62308e911b6311846c88df188c23744738c4611ca293c5130a4d14a628985288cd3165433449e18a3e2782774c5bd1dd13a5e3138e969d0b18ac74240f98c5603e2763c62d1d8d192e314864a8c9b18a432644818c56120223fc62b08fd0afe31682be890b18ac242447d8c5611f2241c62b09053a6625a8e988c73) (ReplayFast.packedGroup 6 0x2d165a28421181520a62eb893314b229cc14684d112ee3a8c41449e78c32175c062844908661834414c51b0a3e0d7c4148a4d151624e487b89e6935b308c5a98b890c1a108440e8a5901e226b259ec46b16d52546153812d0d5a1c0241ec83b00b6146c28f859f0c6a3ed4280835f0c322fac88e910d14da2b4c1a98a008e0f10c4383483b90762e4c175883d21f607b457e810902362de405d8b3c907b146c28e883d128b3e7c2a9483d97f6185c278c4f1109d20ee41e883b00b60bac7da86170186146c28f835f0c1643f41a181e9171a2e6487f852312a120f641d8343174920ee7cf8387071a0bac88380c306862e7c59890ff0c1a4414499405b80b620ec41e894502ba2e4c5d2838d0c1a2e7a560c291120d251641e883b2216016c175894502ba2e4a4a2c51b0a3a2b042a3829312892b061498946907b0bac893805a9077442c02d82eb0a36444c41d883d22461474302829b0ca20ccc560831b21e920f602d910b222620ec89282eb0a3a030c41e894705262bf408d8b3c907b146c891483b8a36147441e85471075444e88f805b05d6444c893c605053d449688f910b00b607b4892834517c5449628d851d157e448e2a38abaa2433aac370511f80b6181488ec51b0a3a154a88dc65113f144662918b98a22f036406451158e121a6a889c34317f54446016802916c9443e211811f0fb5292628d851d1492151c523510da21a18243058bf0a21b2fec3068c3ca217196402d44f18a3614744248547108913b627684f709e230e2276cc3309da30c25cbd103172d4426155856b08e5441e28d852103093bb67768428a20b2e642108b9ea1ef02cc1a98b46971f13ec61b4acf89f62ed202dc2eb00b643dc0ae8acf1b060e345c78159172f2e7427a8b9e971f0bac2bc90670c9a175c7cf8fa91b060e3414c8ecd08960c64413881b044e114c5cb8b9e959f05745678b8e972f0d1427d8bda971f15e43298f8310a52b3e0ac8653220a2e441988b97174a185c30a851b0a4206147b88b8d04fa2e3c28d851d1f520e145cd8b990a6a148c5675105974a185428d81e9171a089c7b8831915ae148c1c28b98a20713e427d8c309ec3180417e86f903223d8287bc05b21d6412a878c0b314e5298e3d486fb054d016e561805b14c53cae7958b0d02362d3a795c11f02462bb25fbcbfb067e2f8a339cba117ee0cfc5ef419798820434878405ba1ee016c175883f05f643d202dc2f521ee0bac2bc857f1f3e0574766829904de09f40cb805b1f52360c1f286732206083c1134d8387163caa02dc5790afe016c1f5837d07dd065e2eb84630891016e28d8521030a057428e851f06f219cc5d18bbb16da2f3c5948d8300b6008c06c815f035a065c03f86c30cc919ce2bf85d71e7612141d4c10101fa3bc202dc5a70a3614840c2815d058207645d18bbb22062db45e78b29185a360c01181ed01b2057c0d6807f0a6a2c3c33286750ce6310c01d86830cfe1b041c5806d00b605cc1d48174a2072e8c1a28be0a20317b429182529e7718f479e8f3aa1ff2e4c5c6824f166143f687d8b9306822e4287dc343068a2f4a87ccc2d187610d45b650f785d226da87ac15d172e0d145eb81ed1602042408d8b7d01762d12531c2e90af2298c7c189ba94c715e45318f83108543ce1b18c1a94c7298c07580f10afe175c87584851549298e2bc8f8314c543c65c58c41023e048c5aa8b1121df026c876c0431de1298e17582c121da298c0ae8b7094c725341178a62a1db0bac4a6822f058243b4531ca6306664112531c51b157a25342f686fd0dc6298c1a18254a1db0574175894d01762cc4531c0b314c543ae2bc8f82a1d31d4c78f82a6a1cf0e5c23846778cee1162383c4df07a20d9438383f68493059c12450e59d9e437c871c59b1d39111622280d4a1c31acc34780b4a1bf05840c041a38346150a86dc1031de6436a86ec39b0962120286dc10321b20afa779c5db1de543662c281d503ae156286bc0170309192617386368a6f145429b45b98b721922779c485074a3bca86ac40d088d434e36f81030b0a0afa868c103210d433e069844ca19b02a420b42b9847e0ae2865c7730d9943262308618a10b42141168fdca18f118430c8ea3053143167a5874ea1871c8c3b250c1845a19ea85fc5a51f0542f614584510c3142ee11b85dca173071415250b782c2068a787c3fd1e1d42d605e8ea0a1670a5c7624ff18b363fc2801c62d20053a367468abea1633b2405e40a5849e05ca051c0d5014a028c2ee509d873216f484e50af8e321a2a856d0a70cc90f36210809301710f162b7857b078d0f061e6857507890ee61e083b90b0d42ae11d824105311c2e360870aa15314d40ca50a78d2a031a02ec11b00b9429604a8107016d0fb638c869e87cf0f9c1f64d83805a00a46c1470586020be417e896686ab0d543828680a1470e2c1c490a18c2a0a72005c0c70016064a84fc56f0af60f2284ec5a12019426e11b8282a13316dc0d0853ea12f167c31d40cb81c6024c21a80ca814f029c2ee509582c60612849c0b5000a015a848c09b01791d563448754a11f010c030508d807601bc02c867d0d09422e05a9059019142262ec8286a10f0e7c2424ea79efa41d422380cf1d4d4216116828d04a5420e03c831ea1031034224507f882e177283eceb10f0141ee01f806e9a5f))) (q (ReplayFast.packedGroup 6 0x14c62a68fbd06f614c2653cca71cc6047c0918c5e97f32fe44554ca19a9a36ac0878ca0a35346a44af828d1339393e1ba801c842b375c114821499c7338c1eb8e4e97f3087c47d4bf597f22fd433d51ad869617728d5c4ab092a27ca8d4c2930522242a8d3c40908e5469613490ff1d890d2e1a58416a037406c4ae51a387ce0e1409b8508a343188c2048782a33f14bc8cec3870a65466e03c814e9d2705f47494181830214ca8ccc23f061a0afa780c5bd1e01465e0e88311057d46561c9856d0e6a3c7c3a7879288e319ac23851938dfe1c0436986ad03c60d1409751918086018a750d1910136060c7505191830642d2378c1c70462064413b82010dba1bc28c7c1d11d8d46360e7819b02d13bd62ed823d1dea121223fc47f090210548c5c3a5003946260cf8168a30f104c1d1847c82f305e40b451859356206c0788a56a307167c44442d385a6087c0e18f78a303103475142b9839a0ae28bfc40d1e7d45f631085af038e0c1c39a86ff0e9e0ab42e784728f471b5c3d150b9845e0b2c85c513b8a2a44ea819c62d20653dfe3168f7e8f370e4c3cd4f2f812e3cba1f1c03f07c502a606c80a89fbf126c7ef4f078bd63c1a8bbc23122ed27b604189ec93ef020c4fb513581ba44d288ec1ad22390f3606e83cca15306cc85440a5836e0292837c1ad20dd442e084910aa1370a5c84d45378b5214da814c4ad20511e2e2fc878a8eff035c3bf475f8c4a1d7a8bdc04100bd45e62de8079043545de0e28305054945d618782b8a2bf08f48af4f4381c63d0a8b9c4d308e145c67548644a2df26644e2830311f145ae3c186ed04ed1c2e291806100be0e9c0ec83590e1645aa8aec2c322b945b601480dd0ce945ae0d9852302be05d28b4c57507d5459e230844c8eaf025407181130ead459626f83d507ed458e1de908ea2c314140ae483783b208a2026c48d105e205424f8836809701340258586a2bf08ec00e515d845e276c89082549f9f18b47e7515b871e0ec28acc5d706fa111a8abc54d213105ee0bd81689f3708fc7cd409f817a424404f8482903f0b3415348178086017a246c8170912123c246881e94a720bc5299155895a2a8a82cc09320b1454e09c8480902f454c4208493102d454e24d849514c14546785874508b5453e2358822a29b00ec03e8058a22b057c0c949ed807e27b2359c6b302b502a6083815a814f02a4053435787da0da2065c421068e032c88a8356a2971cac1fc50e1a1c2056a0c2c18121c606128a4c3bf00c1447e04483ad00b100f601e80589e5f036479780c8a0b3035c82c911ea28f15d41f7508d80fa0eb41ea908ca28b01f40375143808201828a0c347086e0d9289fc02d0ce944f61e883f6972719f45c9513b8f061d9c29d51399d9202fa7d7c02d068e3eba89bc25d0309429606f90a4808b0114023858693ef0f5403749ed87a601ba1f1c1fd00d90d9e1a3853506cd0f761ee83e30b0d276e16182f90f01200617590968ff31fe44fb89ed093e128c4ec47f993b627da3fbc8010fee44dc25684a90ff144de3fb8815095e27623fbc49b0926125c3fb42098412084c2c35135886a0322899c0950226038c20e8f43816e3d0c22c5131835a057c0bb5059a0b202da897c03f00d91dde3bb8c550216317202dc59f00b618da0fcc06103f144b621a8b6ea2570cbc1928bd4a2533d2414281a680bb021402e512780923bc2892c297220d2c8e03f8b22a247035c88fc093018d43d62ec813f02760a227a9d0f51ea62ef288ec25120dd444e07380df1699442e0429105807a015a87fc099017943ee1a387068cef108433b50f7877a018287ac1b903662e9a863c02500462ec2849d093023a042c59750939682041c5bd4c17810a02345834b938d1e424a5b0c3bf06bd2ca60108025168d20a64148aff02362d02414c11d1051291e132910693cf30dc27b8c3c934f010403d482982422bb20b7c69b0191016e414816f05d6016c232829e8f772e640838b7e82df05bc02d87bb1247360c2874919969210d4596480b8e420eca3ddc2eb053e20a21fac1fd165505be2cf805b107a0bac41489ad220e136417485790afe146c28f86351f6a12cc1af80c31f06202c1fa87bb07ca05bc61a8c1d1696309c2108431148629442698a088f773ea414f43f58bae431c751829a82df146c28f835f1a5e15e47c1857f0bae0f94223891907ea19dc5a48bb301c605bc2198b65027a04ec6068b210c860f54509416f8f7605ba33bc3d1086228221fac51b0a3e0d7c6978b53185a2eec071802d02de10d45b6813d0276305c59483d3134e0bec509416f93ae24ac5238a0902de0fd433b491992462464611842116a524661e884311231248e5a484211835246628d891d139a201c87b8a1890170a7c30a80c3169a146c28f835f183e30ec61885790afe0e041f28c2907a2202c41dc9d306a6283a405c923141a02cc405482980b6167c41d8829107b140431a48299232167c02d883b135a30c441e82e905d618d47da84b3105126b62818634923320f441d805b05d20bac2bc851b0a3e167c31a8fb50c3212cc1af80c31f0620a45a68c1f06822f740f681e916162edc1d6824f1236194448c4829818620a409c8135135a279c1968b60935b0cb460b48298af23e0c061851b0a3e0d7c30c89ad13ce18341968829168a04f4596842116c5) (q (ReplayFast.packedGroup 6 0x1ab491f8131026623c40758155066609e4062831102991fee93d84559136216c4348ac10c0a0a6c7ed82ed0582197492e889908ce20fc541840708aa2fcc5f787fb00aa019464f48998c963e0c158886f8af63a12434c89b10d23f6c42d82ed047e0b0432e925d0bc221bc44c9275223612ac328894d150a23c4059840708aa48fc21487390da9226693d886f9fb6216c92f82ec90d33f6c42d82ed24be496432e8fdb10b60bb492f840d24e2497455e485b9fb60b042f086512502495c1739283161221bc434889f111a17dc14882f70462101c92a86ed04ee3e2c7e4885b03222262584cfdb24ae178494082e725061814233925d107e2a0c4fa89b7130e101c22a8055241e019458452838ca2498456352818ca23f6c32e925705ce4a044c385f70522226c563864b1f063e2c7e489b724ee23bc55f82f50b4a1bc2940d1e90af23e0c563527f820603e24b1c2ff05f6258a7f7c1c3043e3fba93ecf231db549ee3288842a4b3194444f52518f4a1b3255ec65113f22af4421866912993f6e3288fdaa49b1034315844902863bd677a8e84a3d318ac20690ba9fb72b1c92b89698c8e18da32ec6510cb91fee92e85e1122a25a492887fa8f9f1f3c16c82d71081197656392590cba495c44ec2e7062a3f6a3bac5150b5606443ba47cf913a0b6c3e7465d8ca247a211ac17d034908ce11a82330cba1ae40b951e9958e26dc8f4927b24ae4974175924ca4f7495c4db86370b3e15bc75a85e10c4a46d44c3889b15422aec2fb82311ebe10242898eb0a4f3226c93bc21f11dd49d60819196a4e7064429d4f1789a63c5a800c74b2001475616385e1081203c48ea52558c4a1bec92a475181e212543a852718a364082937c4b51db53b1618b8ec4a4db3aa4784525da4ba49ae3288ac6917f0c0445f52698ca219545665155891a4554026526787021132932c9a70295498e17d82f911e1497692e86551f0a2b12930c31b0c95497692e9259a4b217844a48aa1136e20fc16a86230812497c4c3904f0dc2430428a8fc9157d497e187864aa3d3252455091e9107d497632a9259158a26dc92dc59d0c91496692c85e11542261c41f840901e20b1c8eac49523a9496618c8aa1107e23bc07882c7092a481c380866b24423a2451752578caa2b12919d233057d49569168782a3db0e641e351b5863619328bac2e9039a45d48da829b24a947a6163849501e210242f0822f23da47a292acd4901760af215cc2e90571416e04980d720b5475631285f705ee08c48ea91f6a3bb012c8ee4e4f824e31ba0d1ce4f03453f3618a8fcca4a70c6c77352518bee493e1168fdd209d49364fa8aa1113626dc41f84ab01e247943a787530da61abc78f92048877031421d524b8dae1d4a924c8a10a8e228a8bac1cd22e943062fb90c0a48f1224923500d8b3e016c8064f9b9f36467a560c2931581491e2628f169e0f102478351d7880e475a870c10721c107d60b081f4a48b14542d483970e69034606884110155404628a9010a4874664920c0ff01f63bc291fc1c3043e078a91ec4a9092627ca91dd15715ad3bd677a92398afe1772911c2310bce488a91bc30d21b548d608190dca46707341794ef584763bd229ec5b50a7948c68af85dca45f179c30f840723b148b62b485cd0549488e2039222a45711848404e33a41238ca914c4932015469e24991a69917043c64552278b7a0faa912c10323312d165a28c10a35f0ff48d74ef78b2216c477b52238c061e52910c0f123a147c67558749081203c48f8521f83261b26364869a82d305ac0b451d18812474290ec1c303c5486e0759040a4134824723433f9e62056a194c329067e37b282dd05b018d438604a80df21c1476628a91d8a4330cac0965217a3520a6c0618d4ca31b09048c65215873e1202909c7390dcd48461cf8f00a41f18941188f5f0c063ac2906c19b2135482e07892069dfb08dc7738efd04c206848cf8552a4130cac6e8520785f2071c15451e9852647a2902c2c7038a078c16380551faa0cbc09751f785ee3f82861d0c323ed480e16382f9038e47f2900c42523ff1ce43bd51fd81e247948fdcf21055147e620685dca3ef12441da51f581a605321adc01b06b606028f9c243003947c623991ef8ad60aa28f6d1090dc147ae2de839f0b0d47a6117904ca3cf010c08251e581e246da884c7491d5644228f1c011017947868bd821704fa08628efc08d1e5d47760538104a3b743748c38eac8d4f46dc35381309b57041c6d551d5a3aa1bf423985670f0947662ff87848cc71b043314799a1ba3cfc08080fd0f3105e611d8178a3af115421451d58c4a1d343a987851e3e15a415651b7892246da8e9c409092a47461cb847282f3072c0bc51bf873246fa3e9c2c7058a1f4a7f8cfd7070e3fc28e7c3fd239b0e641e44529892214a28dcc5152371078e02a859503c5472e69e8d9f021e32528e4c5950e69471e0888d8aa38b073411c82e50579470e1728fcca3830e5c23a51bf87fa0faa8ded0d91de60af26d1cd451b46043c64c51bb9c9211ac6cf51b9832245aa294c5eb06a614a48dbc409236546d6123823f01820a6c6a451b3872611ca8d8c04500c1463e16a918e8a53431429451af87323c02787c59d1e1d463e0598d489f7b153429f4e938b323a74749852e9f3705f400e430b86163e6a731c311231d) (ReplayFast.packedGroup 6 0xb04426852710060ba436f89b0909b2aac8bf8a8e9007224c8bf88968ef702cc1609217095626944fe82e90a4e21f23bcc22d0966214c55a80c312a518468b2809d0fbe196422a822d0582178414885f704de15143048611090e18cc25b84b30ef62cec40188390c4610243bc88471dd63a740b5884d0a2a421259dc0b3209a1b9c39c8429085a10241a789f31f420d4c555477b8fea26d4059904d08122fcc3734611a2ca02743ef861105d2271a308c8ab0fbe3eac304809d0aae196422a822d05820a442fb885315362b5c3348a0522fe2ad431184950c21155e116809d05821784148877b10a602cc2ab904c8ef71f7c429849509561dec50249538812188c059923f16763f723efc65515cd1b7e8bf89b4813b1f7c2f0826f0c0a0a6c14891650caa27244b0822d10ae0b54059923f17ce2f946a486e1018202ec04e90c1057a1024203858515721b7c54f47dfa2ca47ac4889213074e09bc302829b05221f7c4a9822b2062219c8e482d72311254e8f592130fbe4594488826f0c0a0a6c14885f712a60b5c818886692a70e9c95287df1cb22f9c921845509663ad44a1895308123f12921c4d902b205746ea523f85aa41328f5c26f0c0a0a6c14891eb10a51de628984090c461de47a590311dae05c43ea5213a426196422a8e971005484e13786050536484c48d8e97254d484e14891eb85aa02cc0618d48a3ab0b9c31c51c980c646440eb82bc9fa307447e851b98816133c78451a181d6465a873c0f1091e131487343b589320ed28c4c05519394596328856914e145761c98734a26f19649345101862a436a856c6272175166616b923e86b716641ad47d385921f4a808c62b23d54036041916487c702041f150098bf649c276bc5eb2011399e313900c8f871604921478f8bd63b5a3b1c2412311198e0b191368c8f00ac85645278b1e149c0b887628ad319540764557a426475a077ce671c0634a40948c8c81db4a9c07680ef0a2e21447e485f705220bdc1638adb0a323e2c47c4519846247247b2451789660796323863481df03b42b486510bee08c43128ae7140a214c32c84ab08aa12cc7d58ad71f8a101c31a85751db62a6a076c6550f1e2acc3c780ed0b96468488085690bc2189414889ef1d123e2c7c18a2711d240442d281c71eca4a1494e40eda34245743c791010ad217842fb82310c4a0a4417b925513de1bb425582771f8a03b47c5901081db1f0c11882f70aae189494e81c500aa3d7c37f86fd23261b4c3c280ed01de079428b85190cc54686163915d90661e3e8ea915d220210242f082310c4a3f247c5878f0fb1457616084090bee08c4312915d09223f148ea88451d6a21428aed1d50ad21ff2880c651156a47544294fc58bc2144c90083530b1a3f12808c83311d202cc8ae478f9eca1bf480888488ef73e1455a46118812178428991a10ef619ec3c787390dc2184488084248ad319548dc42ab8e9a1d4c3c28f1f0ad20aaa8dcd1b9254f196422a51b9a5523e2c7da92a71f922acc79f84050c960bd48dc52a79f92102495352a99f6a194457352a785ee46e62f085f70462189414891b8a54b1f7c255891a905729f424a882a90170fc440552a38812101c53f4eaf80f23aba8adc3f322b5422e049908aa37323e48dc8adaa53b4a7444a52a186fa113294fc2c70592215a94ec7fb127d4a362c2928ca5372b142638ab2a51f0b1c94750198df61d2c80c41df8b5a077a331c0230cc644c240fc0f1103d406680c8474a533144c2c686250b5e071c39a5297893a12843fe52598c4e49627cbcf970c8949b694084d324d94a563ad85af22e10b2e1658865059a1f42165c2cb059e1f72949c45514bd4a362de928ca5233c7c3d887010cd6102c26886450ac611d2947c0f11fc14a3603c8216a517225407887d0a5133eac4a7528781e246ce24c91b2a50b077c37f4fc58ef218247e252838b5a2492910c49524414a062d684d30c8949ee7c78480a4e316b426a864491ab16bc46a526f8286113a7e5cfcb0e01497628583890a1923562d688d4a403144c1a99200887b0d8421e486f90de3e0a92cc5bd2019495e755878084ab02cc1668254a3af17848eb50b5847209b404d90b4a44702cc6b151f386e20d3282ac5ad145d3ede82a879c9d3b3a741bd8fb6a393064437e86ef04ed159e24a8566a3171eac3224fdb816619ec7ed5175881a121407c839b0981446e25682d12445400e2af86449fb71b8412a4ec78c4a07140ef4c9f873649ba0efc38f2391076e2e681db03be1cd25f9c73908512fbe1738ec70aee1922584c2e720052b062438faa957b0bb475a4a85859a0b3c43148998f0a1d34236421980f216f47808585043119762a285388acf102405985e1045e03c4166865d08e615ac2b38eb1055521a603c815084d7461c8c5847c846b08d4135465d845e17843a687530cd61c343718f1f0852095415586070ad21dea22ac60508aa21a444c86510cba2b0492b8ac712922a1441f465d88aa22640e692250cb92a1616a80b322e922664db865111323e2c56348438166210a4fcc24123e5226643485e1129223bc149915d016620fa434c4550ff6495a42dc14107cd1fee2cf82eb0c6d115622a925908aa216c4348ac11fb60bb4160925d0bc21fec328894d13f22624116904f0166015425585f70dca1b8437386d30dd6)))) (q (q (ReplayFast.packedGroup 6 0x1d9c3b7871d0e5e199c74186f303823d744868f830ade3fc44d589bf0bce12a47d28f869563192c18a831d11820c6c4b28fc9138206443008517138a3a244d485b105ea03f408087f105b62ac43b3876f0cce19b43798f4f1eba21c448689ab0bce12b431885910b16268c4df8e93070e3f5a558c9650c023b8429d89af06c2207a54bc599115129b6949830a94733bcc90b4a018cb20c2a4e1c6550615256686d89c68a3316c411882f70c06064477087670ede1bec33686f31eca3b94771430b8a32270c1858ab1220225624cbc2cf00aa3f2c18c4959a096030228cc0c10a32412a47bc4d9079e13241f984031ce9213e742857b0c99207e206926e8a330c2c55892611f163f244cb88f715b23ff440f901913b63d7c1648518903f0c0c0c885ab04621bfc37e86dd0dde3b8c1a082768aab08bc40f4319859e3f4a185c0c1209603042aa884f1ffe280447b8319132e0c2c4e180f1251e1c04335895886170c2c500ca011dfe270a4acc0c1109e123c4ac4a018182213c24780f1058e481c380866b12b3402c53648a79e8e3b822aac4c517c914664ac88a70ff62b8a185c31311ed08062d5820081832b0c060884e83ab17ec94840c18182270c91c8ab101e20b1c0ea864f15c60c2c380866b0d5a146424a8a6c8a3348e455880f120be28e428c8a0123ca29b228cc4b70b3a473c028812f02aa3e62185c2fb208a3f544ac87fb114d075657292270182270c91c8ab1063a23dc0ea8a0106163ed4571430b863a23dc078831b132e071c17a82c709363fa47e48f1b15b23ff42aa851883ab48e4558920314d90306060830d24862b940ea88a705724a920eac30b11ee0304186924315ca0c0491c8ab103aa28e426981d9043e089472441d5909e2b4c0609199039a229c0eb830d03aa0c2c47b924315ca48e455882250602087c72491bb09a2391c54b91f50a023a9a569c0c1061a490c57292a5061623dc060830d24862b9418082b9114e089416b821f1c720b9c4ac8a6d017602cc69e430b8182410442780eb06160b04186924315ca48e4558864f15c60ae417388a712b20b7451c84d315a61d4c3578a6d01761254059813100aa280425b90c295a748e455891d314d90b761148ee88183030416e8f8b15c90b7695280c10622213c4cb85fd24722ac45f7903112b2229c11682dd05360bfc1468be914da15b631184090bde3f6a060d25d0c9e2b8c47b8997061216bc2fe92391562188c2b68487096e29b4500884f08123e5c1c9926d09a228e454b80c1114e089410f81c30b2a1dd42cc805515b21b342da83770ee645cc0318af88183213c53689970ff60ba40e6895905360304146918e8adb23dc7d58ad31f6a28042b6929f114d15b62c6923915620e4c2898623038615b436b8599109d4a9e2f7923ea4bb2b9418a922685c7164c1718630a47349742598ae3254e440491c52a7a4ba213c2598ae313860b44327925d09662b8c2588a010b223fa424386310f2e3aac80c8ae4a53f167c174863aa4bb4974572929f1f0a4a927c7cf8f1db54a7e50092a70202213c8c38a6d253e2b8c7d5863506be167c03184ab1f5618d4569859f06a62fd445352a7a4ba2b9493d92a58c9e2b8a94fd25d247149c6255805500c632e2934c28302860a1a92ecf230902192c09c925ca48718f49134f51872e46e47a883daa473193c5725019a4c244044cb89c31f163d9447b42ad89a2102c9489019055a1ea42b2c5650c8948c63cb87492365489e3258ae4a383102c8e052238732489a28cc20106821462770c5ff1dc10e96315857f074a48c290bc62b2472121277ac62b081a3bd2909c38f25321eb28fcc5f90c8947be30085189f8f10247e35173874201d41f74f5b85f613442fd840b058e03c423a929123dd19e62e585c10b8a17343ca453f8a2616341c78678848b150c1c0853e84030c0c7b281911eb608020eac24503aa0afa3bac1c3043e1dd2770c5a91dc10d361d1834ca0bf0e5c8b942578bde02cc12b40c1818202ec82f51eb895e1644170500785ca471411c9091200d46262d783010c8945fe31591f88e07173c2e383070e063ada861c495244543060a69085809205424e4d29f0fea0b6c4e44f399e7a3ce280bc1c523f93f1626184c914553eb64cc856913893cc6253804c856f0adc86c458f8a26163a77bc05107893bb62fa8fac9dbb0834111443d818a10f222bc45708a9163e2c78eb29d630e3c94c4ea58b5e23724efc5b711f11ffe3ff881d095e277a5fac05519551cd624e84070e6912462048353092210aa39ac45308490a9631085ad071e1cd437f87ad202e0a925f9c62104623ac476e4be7895e3bda3ffc4a9095a1ffa5f2ce8914711d86254878f0ec218c259dc39b09092b2e1b8844e959313448b8877c93fb1d6c8628ed6934b0dfc1f2479b89321e6a4a9c39f1d5d1e6e2ca80550f3521362f78ea4908f126c8dc4803a48e02cc2048eec8ef70dac867477986fe0e241f346c786d60f9a34cc013002e0412005c6990d8e002a36fc03b00d918462ee80a708f204122fbc64f10a1178689b8ac90c9e2b2a2abc1ed102d02a603f80a91e6244ba293c78f06a6430a04ec95d045a1f7c04e82c10bc209bc302829b052245942fb865908aa155c30887791f561b7c3fa884705d2149c3ea46df85824134370877b0dbe102424a8bf48dbf) (q (ReplayFast.packedGroup 6 0x47ac46548039752148c5ec478b974e148c5e242858bb2147429082851e9242223b7d1191719094e59c842117b107a628d852103d2060a0f9c1f30f86271a0f9c1f304a617b628d8ad70a3a2b742b886170616151c8868bfb0f6e18d41a18a01174a14045634253871a094a141c283027a0a1a129c1f30a3a146c30c855283e71dbc28d8ad70a3a2b7440181f30f1625720f9c80303e60874145876f0a362b5c2eb82531156016c57388530bda301425384af09362b1c5028f3f156917b628d8ad700b62b9c2c5824b045e17b4145876f090e1784397480383e60874145876f0542146c56b87d5052e25744018253845e17b40e281711ef23db412948419772148c610481f8afe146c2b8851f07060f261e4835e8fab1edc02d822883e70a8428d8ad70a3a2b740f9881f0aa60c2c2a387d4903f07cc150829705da0a843ef47d58a362b5c3ea910712ba2ef40b8880391561f7e02d82ee8fab2f8c2bc8581052e09845de87b700b622ac5fc81dd23c22c423dbc7df061507ce3b7851b15ae147456e81f30f170a5c18585470aa630223b7c2c505921dba0f9c51b15ae16042b8910712ba07cc1618f5511551dbe455805b15cd1b6e050912687eb0fd45e846cf8ca22b0a32eca011135178680d8a7088ab2154878895e8823104427d84f91ce510466ff84f51bf502be18680af1e0a0a7c057830d0c962c24207c40f09b2030432887de881f178432991370cae2ba20ebc1d701fe4662026cf31091a01342508a5a876f115456140af8f860c3411f90d301a618b4859865d076e0ae489c840f01a642cc32786530ec62104551894b22aa12ec05980af2185103e1db830d057219743b1864f0ca629821dbc30d1eee034c85987d5076e08fc3e19021081e3dfc8cc80ff082200740cf819b0ec6437c32e818b090e08947d588428cdb1b3c36d43b78f6e1f54186823f21a63ddc0c587c30cba034c85990df0ec618b48108f7f2332103c07f8411003a066c0cf881f0c66497c25c88671dd614cc2a283b70b0e1694746878b0ede19b43298803113623bc3218f4e90cf0894421c6531006226c81c864324ee382240fcfab01a642cc32988030c8640e4707480391362afc47785f90f191f563db830d01a642cc17947b7847e0c34819465da4be29c4186823f0ec61edc92f87c301a642cc869862d0cba0ae489c896115722b3425d848d10ae02cc0ac815d1a4d19763ea876324be19723eac7d51eee0c3406990b321be1edc92f8ae715ae3bac2cb919c8fab200c7bb830d01a642cc86f823f0ec6497c3e1862d02e23dfc8109199081e104407f801d033608945fc91391a5a1f54059906690070c3406990b324be257232ec65d113d1f56421894c857748cc15d47b98ade45a23dbc30d0ec6192c802476381a61aa68b384611f4d166e25088028a5f166c2a6852e8cbb197432c88ac8cbb3ddc18680d32166437c43387c3047e434c44b8f050516062c8108f7f20661f54202919905820564247888b01d603fc2f780b31efa04b43b1918d0d561aa4452885f0ed61c3437185ab085248fc22885c90cba1852397cfb70c611bce1f384ff0c6a199e2b7914689970ff41f344c786fe0e241f242459e020df475741a18b6e0684122447fa30e3ab423f437588161d9c3b6874b0e7e46e427584388407080c26584d11541080e54184c714f1063e0e1820280d717f417f8f5c80d318ac034806b031e0dd433386f3153217ec26584d5158a28ec081923521b648dc1cf9087242a46f486c82f50622266420285d714de121c16088f910a21cbc172895b0bde02cc116828d209e1b8437386eb0e7209e43bac43308511cbe2d78a031152166436686d91e9e19440c5819106162b6c2da85871f7a168a379c6f30e3b040c8de46f38c4218ac16082e905ce1b9408186f30bf6132c26a883f1136252452f8a2f1de6436c2f780b3080e421c93a830d0bae089493b898722722cdc92746f38ca62a0a372c4b3020649ea333cae710a6040c86d91bd061a0c4453882c105d20b9c4cd88fb115625742f7904f0dca1b4c2cc8f85140912a604e8a7086eb040c2068a3886a319441854169831605a212ec5450f1e2b5a0e0c0551409063e03580690206193c4ac830d062246f44cd88fb205e48d45028a7110a6179c2c882c1095e18c43cf879d0da61b8c2cc88ab05ca2574116828d247d02be3218d5680d701ac03489c70c9e2712035c069138e01ac2599187015e26bc26a89a9242a26ac080818f100207044df835106be167412e435190e21fc478789a323220a3e255835317e909761af837b07fa473c8bd83e6838312cc7bd8415230e165c7cd418f8fe226ac48680bb01663eac4d589bf031e0d7c1bd83fd2345063e78789a309560d4c6ac40af80d612cc7c7406b936e411c034c64b062a3a244d481c1136e13244d784a9138a327c3f889a3080605641f98f23062a26bc64f89a30fe210343dc87b7063a230418d896505ea18ac74283a9027203f408081450286207c4d58cd91ad20dec034806b212237c4691835306a202cc05780b10efe26fc48686970d36165c2998f9b0cbe3c2c2ee825d06ea063c1478dba8953192c18a90250383192c18a8517138a2ac486e81c110de26ba0e0c64b062a187c18e88c11f92270417a831b12ca268c2c88e8913520e3c3ba88710322180428a85b11dc2) (ReplayFast.packedGroup 6 0xac0cc8b9901be19d435a867d0afe15c458183c7023608a40ec805b00ba0ebc61084c109b2056a0ffc1930cfa146c2909107030607ac130824b03b22c0c5fe81271726441406b8b7f0db62d8a0ccc1930d7602945e2808f176206b40cc906b1816008409b813b16fe2d8c04a80d704ea191a0cccbc5176206b40af81d902e6092c87a8298811f307428d8521011e020c0448bd9163e2c0c5c681eb22f62ff45d881d92239029660e8ef9014a023c0418bd9041a2c7a052c1990faa0a045b180d7014a0084785869b0499066677c81fb0a361484126869b0d1206645ec820d163e1b7c0388b0307a607ac60d8bb1070206e461241998faa09f4605851b036a2ec4767826106462ff20c9c697049a064c5b180d701261a5c13880c883270a5460581ff160606640c941ff84d22f640ff80ad0bb2146c29081eb1d863afa0ccc685033201f436f4269852a302c19a808b04d10cd65e281af052a302c01580210ce2037c134c13d1731066614a8c0b03fe1a14766824b21d603b40cc814702862e6458f8c2316fe09a483d84cd21c10c8617f88ba852b0bd458d41ff8af207fc13f828395f2302a0ffc26f0d2e07fa138cc2304cf10cc21b8c1f06fe306a126c51d0a42069c140826f03ff448c5b140a5805600a45e2828116c5000e00180a504de09cc0cc8b62814b09340524199827a04ec60581ff163d0296145818b0bb2029430b8283184a146c28e899315a6263a05fc65301d90296145894480070294133824d036202fc001829507161bd461286c3033214d45a2426781ca036c5cc8b630af2308c7c180ed0c860c82052c0a5036200ac2bf85810a361484139827116c6302c04c8ef11aae051c0a1804f17322c7c5bf81eb01ca09a489790c71fcd000e60e828b0bb2146c29083350496000c044808316062c7c0f58b8d04cd09a603f8193828e2c7a052c0a506862e62052c28b01c2355c05240e18bb207a41349106814b2d1c0708b29036200ac5d8815f03261b0c05243358362441c5d8815f03261b0c863802b066a2d1c07080a5814a199219ad107176202fc0d8815f03261b0c37a8e8f16c6036c1268294817f092c8838bb1049e2d1c0af8e8f017e2d8c048827301b62d0436480c6849b2f941c6860d183d000e0d8802b052a1bd437b86c30326000c78540a583620cd45d8815f06822f641a180a517321b0c5a08c030325029635c8be90dea0cd45d8803103620d0c5cc80a5163e01f4581824d00be00446ab82950496093c05f8b469aaf09cc601c27116c60c8609e8c0a849b07640f6906f049a2ff2052c34317321ae419a8bb102be16042ec832103b2016c83780a5049609345a38bfd14720bbc09f82be86431ae45f486f5066a2ec401881b10b0217648358c0b04e20c8414a8bfd0496093c5a38a39057e0bb25fac1ed04492fa65f4833597ea2f640408087066a2c7c5818bfd03de45ea5fac1e9066e2ff25f4c293176241bc0ec8be9183a0224581917b01062c7a5f4c38b17cb182c6124b8d80823b2a5afc1e9129a2ff40ec812100ad27de01d89f7228a30741eb8b4586fa306a5a0c1b104e6064a59bcc0b163715e457ccc230c9a2b9632180ec916b0bfc45a41ff8a3a14840fd81ff03562f12571c07f01162c6a56cc64f15a92b4e2a3830a959b2d7404c8b38957349042ec91969473148428f8049013600724d8c2b105dd17b62c58ad681db03b44a280ed0bd9251628d851d1289252e08d8af48de32d6c5b7853516c9106630085ab06061bc20f9c51b0a3e3ed41af40ed81da07cc20c83852141200e6138c370a6a2f223eac51d0a42069a3cacc1b0a462eca076c4190a36148407687950305107e13180c281db1064076841f0faa1d862328614883f2b1c28d8ad70832057483381590edd03b620c81f30ae2107c30a829b0f6e412c324862f133603044e380ed14e1107e20c8803068a107c2bf85d70a3615c456b876f12962b9c81785010a0a0f0c23e8a710ec248f4420494b8ae23d8c31a48038a36200a3cac05b0f6e1e5430a480397c6200c56b479580b61edc5738465205d1dbe3b78ba48e0f3dc414d441f83e60b042ec82990ae218dc2c089c9216a0af220cc5810bb215c4383863715721064848894a883328e430983870a3a3ea40f98707157229c46018bfd0836107c20c8bff0ae218dc2eb85810bb2424487f82bd08962d7c21a8a95136225fc54f860104620bdc3ca4ab994721c1c1c3861314e22ae456682db10a52b366018bfd08422d0255cc5710c6e2b9a383c51b07160e1c2a2857f0ae20b0438382291d86016c1e38a710ec32b5c5738a050bd61d82383c387147207cc14c826304c2184c3838ab894c3016c7da80648e0f0e1c51c838b0c2629c41298707186230742108b4a84a7094c5ee4707870e28e43098a710a362b5c5948fa9036a023c1988b4514c22d345a38b49068e0d4c3838b5294c307cc4cd87cb0a3a2b7451c8fa907160e1c53084d90c26181429081a70af216045668bcb032223ec74a8216959b038c2108f2721e6454255ccbb717622ccc2108a7095630d145cc4a6194c22b1a551cc3509ea30ea530ca390c2605741c58b9694b740bc5734a3983e60a7242ac85512b3046c0848b2e929b146c2908182875f2c0c1d78c1c92970af44e447618b161d82456c18304c207da433c655115921567b58b309087))) (q (q (ReplayFast.packedGroup 6 0xe145a58b53169a09f61e9827c86470dec1c285d7088d0a0e582810f1691088e001881f07062e0c0338b8107a6088a13ec43109be0302111cb810afe000c1c1857907d22e0c1c28b850bae088c2238b8908620302111c4df171100fe001837b0332000c1c182230a36147c01f838516c20a0c13e83a700060a5628d851f06bd09f62eb84470bb2485c2bf857900ce0fa414a8c27185209f4395900c852b0a546188c33086211ac50a4295810627b43458731201a44f426d8c388507175c223857f0af2019c1f48b8517022e0c5c3843109b6141c50b403f97120e0c61a80830bb2175c90b857f0af2019c1f482230a36147c1c28b61187630fc274827d0d161cc41fb83a7007d09f6041907a807f30fc61a8c3b09d2141c01f422387060dec01d419984460662138cc3f185610dc5b54269860e03b2133c0ed0bae0dec2278f3d049b3cdc79d422380ce000c2bc857f07060fac1bd8223007700ec61a83d31859088e001838506f6175c223813504362872060c003070a121c50b81f30181086e10d90f88183288416d80c08437086c218843316c9086e614843716d1030628d851d1432286c510858b0bca18c43cf8f4b0a4a15142a386150181066603380030af215fc2eb8ba307060fac5ce837b07aa2e6c1c28b9f172e111c218850f142d02960219148813f0284876409b96622e840948af280a72e945cf8b97043500fe4e88499144900ee1ea83d7184d000e001838900a5000e01f8c2100062d1c04f801101362dfc052811702322c0c5fe841f1d9600ea052cc1f007e175c0018b4721fe2d8c02980a50afe027c04d848316fe30846118449229d029621a8b44813f000c05e8b4680a700fc2b8857f078630840018b47013e18d43fb403f814a2e6459b813d007e2dfc02980a51732140460f85791f0603b461184d916c6099c06e81990d3e1d1c328845a807f029401f8b98814b000c5a380a521222dfa10dc6150c120302052c003168e43fc611821b014a05545b181990d3e1d1c6118b6304ce307c02984d90a1e116c304838b1849086e02984d900062d1c27f90ff017a30745b18011011a099c797810b02122ff458183451d962f62052c003014a2d1a106c3bd098107fe20f863683270264778416da3c6017a047c3bd00c9014e2bf85d71846014c610847d03fe2dfc235808f1606045c26e882e811f308c0298c2103fe2dfc235857f0bae11f40018b470ae2148428f808f008245ec8a1801d00b60f0c04c8b6304ce05b41be844e82db29dc41184a714f9023e0018b4721fe07fc0ae814a80bb016c25e405380a6308c0ae84e71731014e61181930436307c0478003168e175c2ec805308d2485c8b18b031472017458f408f88622d1202ecc230a3a147c02e9159142e0de41eb8c1a80bb308c1e789f70eaa135a029c21b183e064c6118003168e175c28d852121fe12ec1068b630892016c581802904ce037404787bd104a2a04446874500a63c2c0b6805c84370e240c9420d877a12e20ffc00321222d1a0c9c003168e175c2ec9091242e064a0ccc09704ce03220c9c57f0ae202f425d84b90022016c02f83c6814b036487f8b62811f116422b845a80af083477c403b811e2f62001c00300ae2e62001c03b17d61474290800317b200ec047c34117d5000e0018bc51e922cda02bc03b06862faa01dc03b17b22ac4047803f8af2015a01dc08f0af200ec01f8b9900af04e4141403f811e00fc08d811f1606458c610403b811e02b42ec851b0a4200ec58181eb0aae2ec45fe826d04a21f7201dc08f0076021403e8b99026e2c7a01dc08f032619f42bc883700ae00ec58f8c231f0603b432181451815023e047819316fe0294581810f012a00fc34780b501c60e2460f408f832619f45bf80a51606043c0cc808f17b1066604381992209023e0478b990496441c5bf80a51606043c0c9867d0b0215c414c81ff00fa2c7c10d805b044e41047ac421b9dba43d20ffc8372209023e5bf80a51606043c04a803f03261a3c33e80df221607fc05a81d903322ff41258bd90716023a052cb7f014a00fc0c9868f02ba14142818c1f0eae30820ffc09503261a3c08880b5049609448838bb0814b00fc5bf809503261a3c5cc87bb01be02d41259107176209445fe8ab117b20e2c0f6808f84461c1c82082ec807f00fc5ec8ab1166e02945e2803f17b206bc0c986bb011e00ac010813916fe04f409f8b63163e035c7f383e28333146c29081d903ba01760c18bb0807f064c35d80a5178a023c33e802100ba2c7c01f8b03007606645cc8b3703fe453402b83af03b230844a68223176207ec0d6815d027a140436f8b63183e45b434341ff821e04e45bf419980ba2c7c01f8b030076064c35d80a5178a023c0158c1d0cfa008406f8b5f02362ec48a681ad0cea1ad4343806f07e6056a01fc05d163e064c35d80a5178a023c01580210af2160428d852103d62ec40d6819903da155c1118b7f03f6086c01f81ff1732037c33a868700d907fe0ae806506223ed417841998a42146c0f58bb100ba02945e281930d761a3c05685790b0217645fe826d04a244740ec805f00862dfc04a8111016a035c5b182231d9a086a02ec1930d7602945e2808f0d1e07fc5d881991732037c02e80411de202445c68bfd04a2047405a405d804202945e281930d76023c0ff8bb1035a) (ReplayFast.packedGroup 6 0x485c5f08107005a429434686a1006a2f7c23580f7019a051c4b982f717ad00d61de9142805b2d7404f85d90bae485c0208ef1159a02b4001834f0846094c5ef83bd09fe0174032400380060e1400183870076146c290802d006e016401a8c3d007a06f40dc81b317ba2f2c0f5819901521f5201ac00302b6146c28f8b61006e02940d9805900060e0c01d80e1179213dc01a40e18076016401b80a5037200b40de80e5033200cc11180e0833320a40f4894b166503962c0851b0ae214845d488ad220d038628e8521034a07ec3ea826f00ae02a45998af516b22c5c36f8e9b224502a689284f0806b00d4019851b0a422cd457b8f53220e060c12581d902360382052c059006e00d4019802d0006056c1c1803b0a3614844f38b55014a441c0c1824b04c20764604811d01522c44070cb930d6502a602c8b550076056c016803700060e0c4f380a5220e0984604851b0a4207ac19c8be2814b00cc01d80031ea610ac5de87d503f606d4137828117c62dbc02b912316561a6c054868917161b7c0528b1080b300dc016800302b60e0c01d851b0a3e2d84523837b1ea642443ea8281007a01644f38b1109ae0c8a02cca471ea61f5414080330372066457a826716b22dcc27b81091e5d00f661e81b9176d00de001815b070600ec28d851f006e30c4046829500b22d841af8b0b21220e9c5c2803d07ee1a0202cc03701ca30a401683c90076000c0ad83831862023428d851f22262d34010913f0ce219fc347835f074e0efc02c8b0a806f000c1c1803b02aa2e5c001851b0a3e00dc1d3835e806f000c0ad838300760a140ad8003005a03941e4803b01ce0a2c22580e103e6107433880370cfa1cc401e838307f60fd220ec3c90076039c14581f3006e1cc420e40e181c2000a225c15b000600b407283c90076039c28d851f004219c401b867d0d1e1cc402c8b61083b000c1c183fb160d0166016803b0236016400280b50496185414f403d821200f20f9c0210046007c0f98aec879311641119110850b0fa460b8041229103961bd800281c3146c28f8b60805b000c0ad851b0a3e03841e4802d16c22c42016c00302b603841e4861b007603941c1851b0a3e0d7c1bd83a7077e2c145858b0715fa00b430784f7011a0a1487f8aed00421072142cb05005a2c2c2eb844b15de10d43df915081c3176428e8521050a06f40df81b903662f4c5d58bbf01c243fc89442858a3a14845fd81bb036206dc5f18bd1177a069c07090ff05090f2601d80e50792135c01d80850006146c28f835f06f60e9c617802d18f620dc5fb44d78076046c0848b5521222e2a1e4c2950076186c07283c90076021400f800309e204241bd83830a36147c1af83a707ea1074016911121fe2d2220ec03707ef1cc41fd43f5969642445c143c98076186c08d84f0852b00ec00183832205056e001838302b5099e28e8521148e3d4c5d981a7086a0a045ac41f395ea291c57e415b8006146c28f857102b615fc1e44199837e06e45f68a471769056e01d80030bb2146c290838302b6023404583e9186630c45ed804103d63b2c5da8c01024a0e1c0cc8b4b04da107412887da83330e0c8bd805b00ae30cc2bf85d70a3a28e4241837b10060cd20adc03b00060e0c276851d09ae056c14a83a706f606640f98c3d188230dc6178b55083a20641fa826706c6027c1fb8b8b0e5a1a4485243f5883a3d0c899809121da2e2a19ac84b1032124c41841f389ae0cd40ccc00302b60dec26b83830076065c0cc81f307d72e1c0838b4e83e7043408f8b2e83330cfc88985d709da146c28e809f102e112c888805b033207cc1f584ad151a2a4c3e085490a8e45420ccc33f1232047c0cc433f9872047c5a641f394921854526415ba122030c0ad803b04c607cc274810d021630120f9c003070600ec27681550a1220fa0adc0030706135c01d84ed0a361474290851f0c3603940f984db09e202645c5801d00822cac19f815b03f607ac5f181a507e907ce01d84d703e604341f541f389ae186c0f9830a89d32e1c0928b7a89b713c401d800306f60c8a26bc3870005129e045808515f51166016802b178d06660cc8c2a81cb039c0728bf082b7009c01d8003067e056c0fd86b10d6e1a0c1bd842b1e16008c5da89ed176510ae77c8f52867f0cfc89743e9811a2c8a1d7c5790afe0f944d34323971630dc5b791df04cf30f48968c2e83e72e145c5860f16f100fe41584ad0926208a01dc03b000600fc00183e903e60e1c1c283230af218542bf85d70bb20dec09f813b026e1934227821b242e0f94525826715460eda0f9c00307d20e142bc857f0bae146c28f81f31f0603b41c3861506be0dec79f844707ca0eba1f5c6151882014c61c43e98706000a1d7c51b0a3a2b643278f251876310c3048ad315bd0c8e5958615164a014e304830a807700ec029800307060dec1c38323070a0cd630a84f0864730dc1e98c2e85070c14076427d81ae422a029c03b00060e0c00180670af215fc1bd805284470a043ea4199987210d45b540c1880e10aa029c3e9101900ee001803b007f0e0c1c2838700a500ee0cc8067000615e42bf803f103e0e141c1837b07d20c8c11190ff02ba136410d803b0181088e0018067103e0dec11183230afe0e0c2bc83e90506000c1c18385066a043c5858b0704fa2c3a19ac0030706)) (q (ReplayFast.packedGroup 6 0x14d400185790b02176428d851d006607a457a8523001e051c7788b01057e2704066864d0506262a007c031010a00b403f8aeb00ae2bdc57a815f0006305c1c58b1115da0254083837d160a14d41a3802f004a00e400786610e321a941b3836901ea133c587403395e216042ec8aff057a00ca01ac147160100ce02b8af707162c4428e814716020a8c4e0853506fa2c12018c02d011a00d41f48b8d00ae30045e48031006e00cc0a38325181d00de290851b03d62ed48778b4b223a076440b4033811a00d45b3802d0006148428d81eb176a00cc2918c3707d2015c5e48b8d180216042ec8b83057a042c01b8c0f051209d415187e0806f083c1c083ae8063023401a8521005a146c0f58bb507d2015c5e480411de202445c680310b02176435c86bf0d2600dc5b390a7007a09bc607820f028a01ec74482bd210500de02c8c0080670234290802d0a3607ac01a8bb507d2015c5e480411de202445c68c01006200dc60780330d721afc349803d16ce016604f819321262d2c12880b4807b00c413a90a68067057c019817503b2017a01bc02d011a148428d81eb006a2ed41f480571792057c0208ef1012200c4019820f028e41ac1d78b6703b205d461a837f0d7230c434a8433019100d6290802d0a3607ac03f80030a3a0e2c01a8b2b162e148c1be8b21006e0e2459280590faa3d2413780a50446186c58e803d0c1e28d41b180d3151502965928b2102aa000c58a80cb162643bc0a4405980fe00d41c48b2506fa2c84001802d07162cac290851b03d62c5c291851d163214d402c861515a101661c58609165500f65928b2b0a36147430d8b1d0c1e2b4201bc03506fa15e42bf83ee806b0df42b8802d006a155c8b1863b000643bc2eb857f08fa027c0208ef10122015c1c585210a3607ac018851d089e00f41e78059006e02945968b5316662cd45a485230a6a10dc5434037806e2daa052c0310006146c211811f016e1a34349870f0e12029452a8a67092e0d62052c003069e1e541b3878a80b32dbc5de8c4316aa30240cb8c2f086e0944845403d8bae027c2278571005a155c31d800321de15fc23e85d90a42146c0f5826d01d60104778805700f603ec0a28f8b051203b401e8059014a2d5462080a9221d0296001853516922ecc61584230e15016600185d904da2cd45d38bc1179a0944887403d8a4200b428d81eb00060d3c28e89c1007a016442081570669016628e8197066a310201ec51b0a3a262c5438aa7060a17f411882ac806b0104778802d00ae0e2c290851b03d600bc2ec8035007a01ec0fd820f0f0e02941be805901563e2c5dd8ae5175d016604880030afe175c28e8b5716b22d6c5b286f121ee057c1a390a91382120c02c86c48157000c0528523008200f403d802d1de2015c2eb85d90a3614740c980cf242e3e2c1be80ed015a02ac5a98b35018e2d22055c04100f63e2c07685d90bae485c00185231de2024402b851b0a3a02ac1288b8d180e2f045ff80c79e5214d455340ad9d96424a055c0310066146c05a868d0d261a8435f913102ee2dd45e780071e5203d2052c02d008200f403d820f071630647c58ae5188500f601a80411de20244016838b0a42146c0f58579079e0f8401e80a516de051c3268ae5183102a65aa85210a3607ac5de82511d863022052c521005a146c0f58035079e0f840528057000615e42c085d90a3a2dd45b98b5717020d9c0af81470a6a1c5c32682bf16fa270436580ed060e42a2052c521005a146c0f5838b00823bc40488035079e0f8401e85d90bae485c02b80a9028e0292054c0030a3614745ac86f121ee148c59e8aa6814b01e4290802d0a3607ac1c580411de2024401a83cf07c200f42ec85d7242e05542bc85810c9a053415f80ed019a02943218c0c814b01047788091005a015c290851b03d600bc05286431785029600183470a3a14d41b389c10e2201645d78307060a22e202cc003004a146c28e815f0a46197c0798aa6807b17642eb9217005a015c0178003004a160428d851d179e2eec5c48b6d185a310c0af83470a4614d41b38aa70e22051c32f82bf01e626f201ac02d00823bc476585210a3607ac04890f7007a015c018800300b201ec1e783e1014a2f3c5e38347086e00d406440a5818a024405280a9222d0296019869d0d2e1a6c36086a30e26029408680ab185a2ecc5ff846b02be03dc16282c302e502ae0628003068e0d94054c389043502960018b8922822e0202ec34706c9016601680411de2083c02c8091005a015c01880c706fa017413a8c0d226a0e24608405d81222f1c89a838917950166016820f03f6010476580570a42146c0f580330d3a1b2c02c805d17860c945e0405d8a42146c0f5803304ea2ebc0af838b032a30641be8535181901663658059064a2ebc88a8bc280b32f0488a8bac807b00b402b803100662ee45e6815f006e01ec0fd820f182609d401dd21f018d00de062803100060f3c1f08271185603241a380358d361c4c1b2402d8116023457184a717b6010401690f717bd00b6045808d17b6000c016841b07122f72016c08b15c6129c0468bdb005a055c24380411de215fc2eb803517ae05145bb848317c211ac40a4035865644ac5e98035083e2ce201ac0c50bae1764056905901560bdc07d87ec805b010477885d70bb22b345ae809f16ee) (ReplayFast.packedGroup 6 0x14cc130823da4c20a620b9c7fb02e50806328885282e708dc3f381730bf23ed431287d110361ff40e285951ebe1bfc380866b0402214c28b8e89106620349228fc9109108062fc8569061608ec11e85db040220cc259826a84033ed43fe8547104e11847a683811d7105ce41f84a704be17e42f28237049608ac1008f850fce1f443fe8f5f0b2a1bfc37e8f4b0e421dac38686ef10364a5c1f185450c2e3bac30a828b108a11442f5835302e6109439a827d0b8e09e21f1c81b252e1ff43f3878f108a165c2998531069e0dec424915b0df220344a987d88403129c12f85f9046e18943f387d110663d7c0e282c50dfe194c4298e891f1620343ec8397043e163c100884507c62122253ca01107d097e12f87fb1d6a129a2fcc2390fe117962f28239046e1f8417e82ff0fb23e2c3fa45e5846e179417b82f91f161f5a2f2c2f7046e0bec3f5434d820a0d3400e45cf88163e748dc459b88c2143a136cab904d916062f7903c8acf0e2c2834557892648a47698f9280ef01f4004400180524544000807682c7155c43840178a3614cc0c0801702c641fa140c0f105011596259927a8ac73fcc2b1884914d623d44aa821b22423d922b1c2310c4a145407087d911ba238c458821b080e17bc7ee455790ba21ac07088a28a93343c6c7811b18ed151e268875a8a77059c0d34535821a041c6b14529845e08c448545278bfa17e42fd89788a4b043c0848d208a3f147c65c8c6b022631f228fc51f1b6a04a468b451f821e045c6b14471892a08bc20480f122120da21d7c0f1059a11c41d74509814e17747df810489ef18e4278cf45097113b62058409110913a609381211a51137e754928089b71344269880689af13ec27c8e74894f08ec0c14497994a354c08d8de4892339746a984211cbd1236219807681530b3c0544483898e0932237d2670c29008e0128023003e323a13bc5fd04ed11b627384e11bd5093679e824c84eb09d427c84fb1cc909d66f584f51bd109361268275154902a60e285950151116e291854a88b3259c1168910889f17bc2cd444ba136375c7ab442d881a3b021bac60303220d8c1ba8ee088570a5c30b43a5838e0c1c15443a387460e92213c5ab24e50ec6204839306a63b5c4fe841d0eca137c39183b0883b0d4c7c48ed68837015411143fb886e14ea1fbc245062e16141ce819b22f1072e2d38ffa82f7072c0bd407781ba116c3a0807687eb158c2af889886ab447c1d6835480db087c464403ba54e02cc90c400b80de3f047834007835e002c343806d000a001c01d43ef829a420c0a543ed860e415a1f4c393093211b21d7c0f1075d0f8e2a68eea87c303c418c43af8f5e1c0415385cf075d0f062d391f8875f00f415485c90ac90da639986e10bde02cc10d90bd08510d9e8fd91d086cb188c8ae4359833217bc20391fe86af0bfc936434780f20f9a19cc2ff20110c8e184832286571684315839b096241c48ed43298b5e09c2192c8c5043e21da191c19105790c162f28ed0857b3b843b49008855b104c2068378854716ec2d981a4852b0e9c47b4233804608ca142c6231f8d0a0e2678f50850317ec156427589b23ce2138c5fb15910666250819884df1754858426d8c5a3f42134c5af0e05099e2f5849084ab1634293421b8bde086a129c58d0a5102d606b80b4809f0e840274243896e3c3a068c24301a1094616b9192849f17ac9004233845e08ca123c2372349088e24c86a683bf18840ef421b845e0952107c5ef209907ce311856683d712548f841e9865248220e9c0251f5d05be17b928e816b024c05a400981ae024c21b800902dd067682982e7212240520ccc5ef20b9065e86e839b06f60df46e183c10b42205a037c75b218a1e3a004c6890e2601bc0048364832b148c210892e8327099486b8ebc82ef01e42de83111f4500662de83770a863abc8b9819d073a3df4067844e802b005400c810482eb41bc35e83e28193176c8f9801c80ef0374064404f83a601dc0274173885a170c213415f99aa36fc0fe8dc482b716dc8ab8fbd21be14c20abc0af244a105a0a4d28f1e4246ca07bc5e709263e548d340f583860b3c0f1866f1ec903ce2678fde81cb093c6dc40e185ee47ba066c11b020e31c2065c6350b3e0bb2063c1c7040102de6ef83451c6d02b60c88ee0805f00bc6798cf707a233c2055c25b1ee102a63119194814b125478b40919a7a325408d8dc8811b06440354057845a015a039c7a50dc1017e2ca8f1080b317f45f940578a263cca026cd251912043c6c9403da1d211ba01ccd271916365201bcc5d1a3e0424686403581f6091c8cb403388a20fc4283403189822cec25d402f805e39bc1e98e6c805f0f5c1ea8e6a805b01342468a52801f000c042807f005a00c460b8aeb0716015c5888af706fa2c141a38535001e2bbc0178af1012e00cc1b483ed222d00ce1be8b05086e2c3a017c00306fa2c141a38a3915da2c3c21b83570efd003e042803100fe2bac36d8031010a00b403f8aeb00ae2bdc60b838b16220df458285350b02176428e8af1001e2bfc15e89c1054600d2007c00f032600c4042802d00fe2bac02b8af7182e0e2c588837d160a14d400181e915ea148c0a385790b02176428d851d16020afc4e080730c9a09a4479400f810a00c4578802d00fe2bac02b8af7182e0e2c588837d160a))))) (q (q (q (ReplayFast.packedGroup 6 0x277224eca03093a29ba100c201061514ae18589c722ca266a1e2c52b078a47720f4c1e91a5232340878d968ceb245443c90b9134119c650283f3147907a60f48d17021231aa0f4c11b020e31f20b0c1e902c2376a337c9b705f62b1a0b0c1e902c238ca332c29105262402331c57f07523a12330cabb06a627d232fc61321f9196e61984fb174102fe7c180be8c8f03c41b3461b843e4a72307c8d312da24947b08a368bf33dcc71a83431ba517964ed8f21248d171e20684c108f90d5e2fe83568b6f01542ca8250831b034c0c64583a05e40aa2b9c2fb060223020c6c2970856063485943ed9d160fb229ac5b723b914ce1ea83d119ad081e10382110b0d14ae2b98583078d14a68ba84ba80bf12ac02f44db8c46491222cc52908b1065e258819689af0b5482840d981be0362249c46121a9117618b8efc886b0e9c93844258bd21cba1d6c10d02122c320b6c0c305d605b2092c12507aa1092187d26b1585063618b8237031a3d5a04ac62705d20eb4082402b812a00aa159c62d056649042ee418983120c3c256849b1415082e10584db10121354411420b905a20e42678810825715fc2bc89a4824310d4090810d024631f2090cd97022e323208cc45d02560464693810b1a29046609081191a0d04ae22e812b023a082a22ec45d1a3e04846a8445d8256378c0838dac8883110422e8d97022634a222ec535023e345a220cdb51ac6041c7014435997236d40848e02811730140858b868047008c045843518de04a46834435822e044c62b4425998231440878cce865f044c19743f98026059475d43d39f164992187c189142212545154189900a203c249880881970624187408781960bba03ec08700f90f0e2808505213d0c3e1878e26837f06fc084810718b50eb602d80a6825704ac09081131b1900fe01f881285b31f4c3e682d90fe503360668f6686ab0e3430b408b8f12008c086812318a9021e0458086865f04a40958c74864b41b416b8860861f0cf419b8dc48547042c0838d5484ff07b403240ab8452089c2dd8e668073177405586168047008c01c412786660d0c71441259aba32cc0878db28243047c092810d1a19036e06d827f18b2048469d40db9b8e31fc0938d1a800f036c003427f82360474649427d8472472211ec2db05ae21ca0d6c1ad04fa048c08f8c58819b08f4066810918b109f664c811b1a8909ce2b8857f078509ae2b8857f0795097e0c0810113f1082e0888d948133026406a400784e6001a0d7c20b044d05861978e5a806f0584151402b805606bc70381b91c6d008e3c48d15021231a2006c037001a008c7278d06847b033468441bf98e6046c68541bb90aa2bcc4ac8aed020e2bc20dbcba1172a04645b841ad9ba206b468d4115822a36420d8c28d12dd06b60948c7e82cf338c72940e582ce06aa03dcd1b01ca3712010cdfd19b20f5c6fa401f8042009400f8c608083061484a81ac805706bc0154029808201ea013c029004d06be0de81b503760254706402b812a00aa0d6c5210bb902568728094805706dc0df8e0a804f00ac0138cc480ff139c26b407d80fe334c03e8c7e810b351c65d83d71a7d01fe042807f189106361438dd70a9a08d20c4c33b1c4d039e06f80e681af035c6bc40878102021c623407b9f1601ea073c0e301ae35aa06cc0d901ce34120c0c0a101a905d63288a28816b15c42bf83c680bb0f4c4f690af00b9025604a80b5037a06bc70d40b5812a38440d98e36812b06c40df81bb1c31024e13f80d480ef01a41014037801a04843bb402f80360602011c111022a315a006cc83006d001e0fe800680130f5c004400180023ed40ae40018c0a189c04a80010312186430a80b902ea057426c8e891f163e0c3258fa70af204f4858844d027e498409c829904961fec1c3800d004633d46788ccd197a331c67b8431021e09f2011c44d075a008c6708ccb19f233f421b832480470eb4044802321f6337c66484330649008e6688005198500366258c45189a314c33b8c4e800b11042108005001a0d52000c1890c3218540ba80b904be076404a86050c7a18bc7c58f830c9615bc7d38637027a0c3c135824b052e098c11e83870272057426c8023000235dc6ba8c6d1a023594087908c8047020c03383f100da196c3d9871507f200bc1ea83d3075a32ba000c4d90046020c03b8d2d1a7e350c69a80dd086a06b4000407789b2020c01380d7012601dc05a87d920b61a4c785818d1c2e110470a43e38a02079203bc08300ee325c64d83d1001101de0878da500ee36821e6cc911a72043c6cd425f83ca05742808f8b1f063f2430c856f051618dc9308eff05820a643fd8162812b02540c4cf6303c902567d38175012a25a430c8261053206243318ecf04be3b34325425f86360a220c4c6190c2a0624319852b04bd0c3e30c826104d6192a0c4c6351f5618e42cf8261031105d630c806524c21fec14c4095817205d404a423d9f163e0c2d981a882eb3ecc7c59261035102e67c58226812b057404a824b047a186204ac4d90c3218543028f830c9615bc09e8637135a107c74a8139070e02e40ba80951ce232c467d8e751b0a01de1eb807682eb392c735802f1b0233cc7378081001102e669b8d411a62319465f8d1103ba05d204ac0e3084211743a1868f079a02e404a8d6684d70a6418782ec84bf) (q (ReplayFast.packedGroup 6 0x256541809500ed061e301819105fa3c747704077907e01dc563407f83221e3203bc07f0542160c0c382e71cc601dc3fd889b044a49e478141878b0601fc1508a8300ee25242fd834b1542102c52f9031016612541cc859d048e061c4c3822d05fe09b43224187854201dc18687c32042030c0de81d1006a055c00d835b030e40e469941bd91de089493c81bc873312e47d584ea869717ec3108a5f246e101c2f7898705fe135c11686e10f4a400c33d426d8f561ea48008284848f415481d81c9873209b20dec3011a7902662cc866d1fdd01fe4db807f058e06f203fcac715061b3c04c807f0392091c17d900f1136261c7af8f1f0f624024517825792a60df490842478392297c2c18625150a252411780b30bde0bb420385fb0c4e18dc75a857122722cfc2e886e92072095a0e4c0990b06091c4b187fb0b3e016c0e4901120aa17ec33b864514be1ea41098948848f160c2cf805b01320724808807f062e06841a5829705d6091a1a5c2fb20aa17ec33b86350c2a19142438a5f0a8a1eb43d284070ed60da44a385371241084e203825e81331b3c54185831f0a23bc1f6831f042601fc1a5822524f2391452f8e49086210cc7218d7306f6026472084211a790d2e1f682130b061fec8118a5f05820d2c37e86e31292135c4c343ed8b0601fc20e88ef0bf640ec109864507da49e480781c70f521bec3d686d3150a19d43c081e310c5107620e9279044a160c109862700fe403c03f82ed150a38e45ea8e3b227210cc6b88143027a0194006441d91de160c1f6c59f042610741f68634883b016c31382eb216240521f6c48720460b0452f84071292495c1b4414181e205021f5c40b05561df21e2c22f0bc60aaa1dec0f103aa1552155c62505550ee607891c08753021c31c434d81c20d04063434b9eca1e04483423387020e2c1f341b5836a08ca0dfc1bf07890ba614880e080ff01fc2334213842613d215cc2b90216044469542b99a3204746cc42a39b620a8c6f342b385f21e9a12fc5ef09b9093e1f58ba08427498c45f4209a1262e52103c30707da1e0201dc22f007641120f6d18924a216620a0c1d507c103be33e900880ff01fc54180959f1623bc744864b1f9249845178315157e261c28c89b681270bec936407f907e024c03f815d0b0602543138229044e016c74f81c921fe03bc84e824d03d211041dc82110426053a077c4b9004609fc08c4095a122160c313809300fe0574114805b0b3e02540a18181028202841c482b90ef20e148ee8105049a15ec02183c701dd025603f8229044e07242c1805b2122189c049815d012a425c25c909d049a125c1dc82110426054204ac58300fe08a4113809302ba02520deca83158e297c55089b70cde1d4204ac2e90b3e016c313809523ba084486041b997462d4c08d8b0e82db0ac418f412186020ca206fc5490a4a32140838c5e8163037c0dc4093907e01fc0ae8121044e08a474f90ff06fe02c44a9838d0126408c0f6834a81273a7c31580310982175c20a861708ee16840498209029d048603f815d0752089c11485830b3e18d408081030c5611e423d8611040e08240a889e104bd02c678982b280ff20fc127807f02ba160c0908f911e8a02c4309815d09de17e2058c5830b3a057405890ff070a030c1c4816d029a414c8f682f509bd02c624384ef03d20ef43e28a83158e297c55084070bf60dfc0588da51ba6041c6a340b1868a0cc46948e051bfa37dc93680b1037a39f2090c4b9069a18d431c856f0aea05b42418120869b12e42778440849f0204127883e8103175c040424f8c5642c42c1807f02ba49ec2438f8508a20d3420283851f3e184c7d08a83158e297c4fa8abb0bf618842f5824f083a05ac2408077136e07a433fd03100c91206117823112923d5c4c343c59a3a32040878d8a869b057403f8485210e0e6c1a5c67703d10ace011839b090101fe41f85830c4e42440ae834d0d0203bc2ce8f450cfe0e241c2807f078a0f1c053834b056503be25c908f01dd1a061a684ee8cff010c04a8816869b160c848815d020603f408083a90cfe3e1484780ef08f217e4313837f0c220e14855834c89d332d46af811b1bf9125e27484968cff160c848815d1f0a423c1c4867f0c6a06b42cf9279242219da33fcf85071203ac22884870cee48445418a5f00d227d44778407058e481c37f86fd0da61c342cc889b0ff621344a4467d9d160e92290c3411ee900e6215803889d313a4646811d18d5137e41f8a83158e26dc5178aa10bf6137c7ad40818bb20ea490b40078102001a06acda51936043c6a3401181460354290857f0022156233bcac71506135451744f591e20be44dd44e1993a35240878da6873718ac2ba857b073646c205ac0d901ce349203fc003069e02d2017c07f09e9005e017801680ff01fc27044f580fe38042728df881d329c42298a9a81c7037407180e91a0507f671f8ce903fa3882270c4f509c237f2279c7a9201113be1018ac6864b153c1b68fb885970b2c19244eb954227d455d8a5f040640e44fe44e78bd6483a26ec22f05864952251c65114f5127e203824e88231374208445b838a0a9216cc49f08b508f616c87d30479116e25184e109ce37fa0dcc1b908b5137627784f309d637e224fc4dd093d128e73c84f91c05127e27584f31c01127624e849f0946) (ReplayFast.packedGroup 6 0xa0e078849505f609c2123ca09123a287c1238a148457016c31391388427084c3d44141944e287444082fb0281081e5138a1d124a0bec1de40ef81de081c11588d711da237c91080f1092a1d3c3a687530da61b8c3578f1f058e00ec45987fb1f6a217c90288ca845708ac7da8283092a0acc2d688c90ae605244714307858e0bc617d8ff885670b1c17d82b28507238446882c705f617ec2d690090f5a1ea437d8213245a22bc7da87fb118e3b1c42c422b919a236c14188d8840f03bc1038fb5045509b651182f1145908ae13682c70456480c55a42f1947e24a42fa81f284db284c5288a5d04da1d4c3358f1f05e23ed44f142f194ba03c450985b1038e189429f8a691d6a0b0490342079f6a081a134c4950c8d09763288940848f17c40f9420781de081c2438fab048e097424a84ab13dd097618381c704ba03c41cb84d304d20b1c3d3425d860e27645218a5524264022123c247141a272c505858d058e0bc2123c4950956273a103c0ef058e0c1c0e3824704ba191c53c83070bf613548048ff9040e1ea437d922d060e40243d685af13de3b1c94e425d848e0c1c0e3825d0645091e18381c7048e0e644eb8a43071e03c426982690f4d0e6618385fb09aa3fe410389d903da0e62191ca1523fa2732123c30714160c8c50440ef9f0a03bc47d80ef096649ec08083a911ba234c47188c90ff6135421a885c81df091c07781c7096618947d583a924f6281451e8ad70ff603ac90385b10a264a1445540ef89663eac1d4927b058e1fec07583a50dfe1b4c1dc80ef13ca3ac454443b993a616644404399925a1fec44342f181e20e4c24c81e922f90ace4678ff911a10aae441859913a9091e16087908457071c4ea89f313d603c42058397099e0aca0fbc5f5048d07a62e0822a80230aac00889c4829317ec2688f9681e703c40a4401180223a24079401181e602541ff809501e600448d7807924220f9c25f837f0a0d0046008840e82a7190c0f44011812a03cc1ff8095055600442328507090e2b9c79a82c715663fe454c401181e60254155835b0c560e7c1cc8f3503ee0c7c1dc81a90c2a089c17883db210e104c30c80110532054c0bc807506550f6e09b83c587020f9a178cf8105e21f4c71c43b98a02485409b837f07cd07de79a839f08ca141c11384b10ec2403c17780c307020f941f3856f0afa04fc09b914303ee3e048e54399812a0db6232850e86b70db42a7853c829f05440c0814e86573ab42ac428185f60a02156c31700f2053c156815082930bdc0a4432381e20ca2155c0f31d120aac3278a9b138e266c1ad8a708143028408242d1860222d2155c2ab0c9e271a155c2ab057b193c3db42ad81420fda155c2d101e60254155864f057a46bc56e8a9b140a29c42c884af0bce18c43ce922f045e0ab215ec64f05a22a6c47d8add05f214542ff8a71080e066c156c17f12b90aae7d88094850709b433587af05f64022115c5cb0b8a173415584728337189411785ef20f905ee32a8a9c81df0c1c07740f382f603cc0cd419f858e482a0cdc9c5153249847e48f8b14762b6c47c8519133103ce0bd80f3135e0b447c58fc924c22a44471834d12f503ce0bd80f303363e2c7e49261138226cc4d488c112ca126c8dc8191114d066e30f86291f063e2c7e492610b4a15e44e085ff12ca26a403488c113560d8c0c885e7080e44ec11585dd055a06a471240f3812a05ec4e18f8b1f92192c93082f50336067c14182bd046203cc28c88e8857b0b444c088bb093603c4267855b24150a0e5568991046203ca0cfc2d112da28dc1a688d283373e0c2bd864b05ea49847e48f8b05a2067c0d985e7095a446c33c88bb17ce25ac2588465033506ce4ba88dd0a3229aa0cfc96d06b6283a0cdd1530a1505ee0bd8a9b033e05ee15e817b15cd05fe215838d201d05ee04a817f057a1edc4e382d1147a2b741b185a90bfe1f243e5860502f62ad4205849b099e0e5c42382830b9e1d3c3a6866b0e4e1dac39e87a107b214dc770843f060a020c0d980dd0a9505ee4e382d115ba28f430f80ed14e2179c256840706b6266c19190290c6222ac2c885ed140a3cfc3cc832b0bb605ec0cd85be86471e7c3ce876b23b214dc11785450856257215ec17f0c9e0d4451d8adb06c613542d689c50f8e17ec16382fb20120af43d687ab0f521c9c3b5873d0df614dc2a281b3077226641918f1923ee15ac1ed839907b10ee62158a6f0426256a1ccc08314de44bc2038ed90d0e45b421f425d944e283c46983070ea105fe0bf8a9b033f193c54c41978ca229320bfc09502fe2b9c4e387b71392065c51e8ab5093603c426788470ab619ac905816f0f4223ec4cd83052475065e51e8a710bce12b41ad899b032e28142c886310f3e1e5c7a58eab04b9065e79f84b121ba065c3cc85db033e150493486130acd0d6e17b911a84bb179c1ad88fb2132455c12e435b85f248b45f3417f812a193c20789c502fe0b1c17d835b20121ea43a5826d15650d6e5088751145505fe2fd82c705f628ec53790090f5a1eac3d4873d0df6084c916895b02fe280c86e819701d647dc9039013133105fe7a5840709aa16b42fd838f1d8e22a40bf8ad50f1e4a642a289df1f850d2e754826c82fb05f4298417f82fe14ba136c4cf0771091e20580f1099e0f141dc4207859a081a0dec5ab0131))) (q (q (ReplayFast.packedGroup 6 0x7562c88424814324f452889eb014225fa0dac79f12be1dac7d880ad12ad05a64cd84d714e105064948a1313aa25c4050c4ad0166024e2c8822d051a1092041c293012501c60b483e8807700cc74480118076271c01d89af00660254008803b01423ed40a081b500ca01e40fd83cf134626ac43889b3080e0154268879b18a6020c8a58070836b268c46089ab0ae626cc2d78148836713440f64141935601a40a040a1935e0284077c351138d02862cf8fb50c6a1fec24384b3036a03bc0ea9259074206cc4d189ab01420bd410385fb0a8e05243a6855f03d1081e205891112ce02cc2f7860309ae1b8437387490dd61ce41f487752059028643480a1233507563fd831f1356268c0ea85fb09a2151c1688c150e9a07a648689651fca0a120eac31f0b3e18dc16087fb1222259c46184590166180c14687050ada08ac5a140ef836a3ed407789a31356271c46085fb09a215cc94a41b58b3e18d407ac4b3136503be2cf80ef0c6900ee0198e890075019e0e281e30d9a1d247558792807703d404a80110066019c07881b5092a00ec0ea920323ca1d3c3a986d30d5e3c7c0b7920510da217c18b83ff03c308a410c403b858e019c3fd803b03ab3ed4502403b892a03c48f2874d0ea61b8c3578f1f007625720dac0f514e105a6925859881eb03d404a80110066019c0da81691f6a0b1c17d89e5202e223a0dac06702d21fec24a80f1058e0bec0f586e1126e08bc05992a7068625420b4c067058e0bec3a840a9872602a416781e881eb0254008803300ce03d452580f111120bec0ea8fd481eb292c2cf8637058218d424382f100cd03be0d982ac80cf084c0778ab514f2101c2fd82fb0ca20c2c7da89ef095605a449f929d00ce23a403c80f50cce0df43dc40f58b7a01e4328830b1f6a27bc2ca8055038a0bec1638a790bf618d41038981046245dc37f86fd04a21b4c37780eb03c608741a0827704f2062c0628217029616144d68f0080cf3ed44f782fb0bf616bc2cc821f0da21b3407a873d0db226047a7818f201e0a5c11b818b00ce1144143843d0de505a61638625045e17bc2ae836881df12cc90a91871f0a1e447d5863502020d7c16085770b12167c03180ef140a2b5c14788aa81df485408091870e3e105400e835f01d6176c20282fb04ae089407782a90dfe1bf436986dd036a05a446484ab032d05a62d7821f1e9e05a40f041b59e961894447887b10ba1ed445085fb09560d4c94c85130bd63b5c7268391072a06d43c2421394ae12cc90a8f850c6a03ac8c18a7113ba0bec18c86ff04ae1b4c2cc88dc840f403c28082ac83ef005486641b380f214042818fa707cd05d655b85691309024e4a0828d130500ce0088095012605d47c58fc924c227040d989a9135e23044b285a906c60e5c26785ff0816064477087670eda1d2c394873f23720f6421c8487006506ce28b89b282eb024c4e380950022024c1a88175135e3ed44d489ab0bf6102c24a926d05ea02943a6873d0dc61c3426889a306ae0c9c196896503e6002c48689bf016617bc2c08597203e09620bac9ab135e26a426a89b302833ed4259927b0752200408089a3086a21c2049c011012a024c7c59261028205d40d992210ea63c7c078864b1f060bd42b78637058209a47f081c7117506ce7e485170365073e8658598836723a453c8aad0a3226020bacfc90366292a0a0cf8b141e145c7da88d3144e480c4e940ef838a071c42e4093802202540a080ef01263ed43fd8a3d14e246ac55a80f124421d3c3a986d30d5e3c7c45592051409050604980ef028205d40e78a7901e2125420492210ea63c7c16382fb054e172493641cf8b5a0a0c0e741f3a01e42cc228843a839f16b43fd8fb5058e0bec80487ad0f521bec91689ef1d8e22520bac7fb1f6a0bec0ba8a43110a275c0788fd5038a12642db419780aa09420bad0090696295a0a0c7fb028103be04980ef096620040ba81970a560c5c23f8fab0c6a073c8c6856f0429065e1a88175812612cc400918701de3ed47d5927b06be46440ba88ab15ae29c41478a0482eb49ec07586390582461c1af8635100205d454489e514960a3c4474175a30e0d7c400819703e60bec80483230f5208c437d831902ea21aa0f9ca331102274c41d8055095632aa0cbc58914ca277450791830a260bec26a845a82eb11fc18b920c812703bc1598207012641dc0ba8a2314a22a7453f893d254607cc24a922101661d3438686e30852181c10d4175a0ee41e40fb826d058e05d407884952442133c3a687530dc61cf43578f1f0076257c0b78eed12160d841b18e7b12ad05d63128943156e08bc05982930bea4a9c37086e70cf61ce428991d715822aaa049c2b3040e024c1238197094603c424a922102ea194449c41758ea63c7c357874d0dc60b3401d40938566081c2fd81750732101c12e84950126097a0bac2b3040e0b3411782810bde0c1c0ba85fb05f6084c80443078bf603c424a83ea850308bc140865114b1081e1d48487040e257410382c714e211c455a4207874a081c49b8a79059a11c2103c207058e0bec7fc893e84bf0c1c48f4207874a101c2fd820705f6097c27943a5874a2824521892b09a60e5c17d83ae874b0e94183892c874b0b3417d8ff914ad0e6632889328647298c80441f7926a29cc52e8a13059a07da159c4b30751) (ReplayFast.packedGroup 6 0xa6c8d481271b8902ee01d8095013a40c45fc822502f20ac407680bb035a18cc1b6862d07ba053a049c89711da2abc4c28093037a27ca0bdc5b5235a161a0bcc0ed019a18b489c414191d21344471413180460ac465340ff8b3a12dc1fe8243239a0dec8bd84ca81ef12cc0819214813b01fc04e808d8b7200ea03fc057011a01fa060c5950a2a070c2d581ce811b05fc207407f881e025401d809d00ae030404682dd044a3e0407f80f70262436c03f8140826300ec04e809500ae030404682dd01fe03dc09888f900ff149c5598999153222a456d84d100fd04c617a81cb246a26644548adb1406026447c40f7811a0b747c0822501ee436c098814191ca22f447584d105fe3922098c3011c922acc2688a9881ef14747e7808d05ba3e04112862d026203dc47c8141156503de2da851d01ed05064cc8a991152280c30181b2826314747e785b50c5a040c1cf923508260adc03289f10b0e0cac0be85a281ff030457340f7a37e1dc48bd813f028a0dcc0668ec9082d02368e182e5238a02341888103027206a45598ae713322a6456d84d11fb2388419e8dc08183193c02b80c102fe1eda060c64f0f6e193c06040ad85ea436c05640c180ae027401d80c101ee266c45580ff0f3e40a453840ff915623ec36e818706b62b7207bc0950076470c1729007238a0234081814303520b6c55a849b1536266c56b88fb15ba04c418285ab03221e7c6b78e210ed60fea046d1c30622147404640c186223ba48e18228812723b417e8984811b16d48e191c51b7a03ec07f8145011a150c0bc817a811b0b940e690b703f201ae1ff87b880af103c0498095013a00ec5738057061a08fc86d82bb031e03ac47c8ab3060203041948a9880af015c54c806b062205dc8d790db0a76280c4cc8adb15660aec24c82ff0b4e03da035c95b00ae3dbc03588f913322b6c559808d09a21bbc3d5918880d7434420288f90c42266456d814114dd015e310851d0b6a0c9454c895b133223e42fd822d036a2acc20584d123121eac377805700d62b540c58fbc836b256c310862d054201a48688a6f2312101405985ef0f5644e45a88784828317bc0a0418f861a08fc15d80fb07ed05a62f091d68283064418485a70a2a08b42fd81410f0644ec376843704f504c62ff86031329024e04982bc8107020c48282911281024e327809d007602540b4809312ba04c40bb91af153628142058e81234206d2098c095007602740b4809309360b6c076861f0c5a25742f48a9b15ba23ec20585ff031e266c186823f057644e407581b5140a0ff453885e102620bcc1128bf91a7504c62f480ed1b7a168409886310a5a17b2098c79d0f421c34356858102620d3c77b41b5a46247aa0c7c515045a064414682fd22d5024e049895c82f70dcc00e416986b60272049cab5246e0b6c55a9235012502b618082ff116d028677f803a813b00ec77f80a115ce00ec05680a1013a05ec54c8239232e03ac2348f25081617ec51d839708ea1d34335873d0f5e103c0b48339133105ee0508a9901420274060809d014200ec05685fb081628ec8dc926d0ea6256c35782d506ae0ccc4cc904101d63eec5374169861a07ca07bc0eb04e102b60508ae701422a6404e80a1015a030624a8a6e815b17ec04e840b014228ec936830111f1028604e803b0142030432780f70472465c73182c114460c448e1889301d602b207bca3d099e398c1608239232e03ac18891c31156155c53840ad872e164c07b40a1813a00ec04a80c10c9e28f40c780a102f6224c056879f20522942056c59311ce070c10f839701da188c369858f09b63fd45478a9502d606d429840a1947a126c26788470cd61e840568867014205a2056ca3d108e19ac3d080ad10be40a446f40ad947a211c33587a10e9e1dac26780ed0936028416d8305114206d443680ad1f6222920dac2390c5a0c342158297213615348588234831f00ec51e8397200e4714075818f151e0b6c2c580f781ee29420c7c8470cd61e8424d82db060a2b5a0c3c2fd0b563fba0b4c8fd0bbe0b8a050c3970936188c2c982e30142170c3a78f08818302743278a9b12ba126c2f48a3d108e1d3c3a6866b0ed61c343d082df05c21edc2f688ab0bc229c4060834f21c615142a6853715b905062d78309045a3fb48c540a185c61704759409d807602540508ab321b60bd4188830d013a2b9c08191c521b60c3418882f5246a235451d814111ca27a4527897d11220e3c255859900aa16542fe86cd0daa07b436c8723031e0f541d94141a0121eb43698a03152e23e204ec141153e25845208a7511fe267c116828d013a061c5748fb115c10506150814112762394527897d09ae17f437087a500d246220a0ca3b20121eac3718a6f12b6135c4cc40a180760254050864f156a08e430f8103246a49d48e2814105b605a40da85932052278c46f84af071e16c40e185990c621b342e08772836b222c43e85e7095a3fda0b4c2db0f3e1b4c5fc88fb140a487445541419426235c44182ab0f4640a2050c03b012a193c55a923521b60c4418682db014205040b488b3123624d448584af0b2202742f381b50c6105a60a0865503aa05a40f4879d108507568d4899d140e1ffc22a822d03a907a64cd822d051a061c0b4879d23d63ec44ff41698dc605a2049ca71133628142f084ad0125)) (q (ReplayFast.packedGroup 6 0x24244aa893f06ea03de744892481d3000450040b39b5e354c0878ca4815b24fc2618936815719944934073821e354202bc00d00ae280405040719a76324c0878d9c80af003416a8e891f1649847e4864b062a00cc02b80010cae26644e2828d0ac5015e006864b062a49847c5805705de089c14c80ca80af0034744864b062a00cc7c1857924c2015c3148f85029e44e40ac845100e63dc4146861300e207dc2844073930225b4227897480e334746c580b32309015e00680a1140200347c58fc924c2015c0ac84d90c523a240008f83080615ec2bc802f227202ac7b885450c26183c2fc84c909ca292c0598d2280d70a34149897680af0b54006809d0cae015c88092611f923e2c4e2899915b60d3447c4057813a195c0068e89153228ec7e280fe801b01ac006805709b2296a035c00d0ca6015a01ac2c705b6243a006c0e9012a01ac74b801120623ad483180e9012a0044006806b206201c41a88e971d6a189c31b8639250615c42bb91391dbe00d409089171262242417f814880e30d4416a80e9012a01ac74b8eb5001a004481886270c6e02b42b88577090e44e476f803500e63f8c038835701ee25ac334898c81d3194c4ae865302622a6c55a80e9140a122c3a6870d033229c2074c65302622ad42478a9b09860b5408681590b3a40c453885e101d222ac0cc844f0e6e1cec3868a3d0da61abc3ac8141026613f447d805107e20b4c8f6835d15ad05062ce81c8826304c408681590ca6257416a8f852062281406f8a710bc222ac0cc906920c1043608681318ca62a6a097c48f0942295a086c65312ba194c4e38a710c4a08bc0cc810d0e661cec75586e913b6135c47d81a1133504b679090e6824324dc4f290651495047e76a805e821b13647468a710a2a17fc1ac40ff89b203fc1f98a0281ff100c25e87f91ced037e25084a513c502ee71e80071c3d01c6440888f081621ec435849906ad01ae04e807100760b0404a806b015b3eac37290311f6a418c05d8073015a125424c89dc815b0e5c7d580df01ee02943a78721015a279402f8a88815b029433587af0ea61abc3a686e30e9e1c842d683970c424024199832d015a245c02f928881bf134c27688a11e121d34386888910f62194059826680e301c404a809d090e00ec37280d501be0d445388a9b23721d3438681690615037e035807106a228f206ac351156901c604e8095007601ac03840ad8bde02cc107825903b604ca038c633096e121c16086e5206218b406180ad006a03542d6839709a63f8c1ab8f090e9e1d343a9866b0e421c3435787af01be03dc038891713ca25ac05985fb2012462419988c9243604b2038cfe30c5a01542ca8071076a017c1a780ff0166005c4a740ff80aa418411180eb01fe25ec82088e281ff0ccc0a440f789a63f8c784866b0f5e1d4c3578357149627744ba900900aa01c419988dd243604ba06fcfe310ca222443d80b30b02099c1a78017114103564408099141e3f8c49289d30eb601c405980550e9a234c11186e303a203ac26b919912d901ce4408a0f124a274c3348a32806b12dc3728a270176146c44a8a57013224fc53c89ef016617ec02a81ed11d2074401a815b155a0d8c039898103ae408403181570692318a039c4d700e60ce205dc89514ae2aa449f866913dd02b631682c1156a28f483188ab14e24a8c056805512ba2a6c2f091b9099e088c3a6807101d61b8c47d84d72082266a056d2a313d6246c8dc874d0e1a16041a780168133026426984d11439026651384d514f1024e0498099023e043468540999b563532049cd8b1bb6044c68e406b813a00ec04a80f7001a0b9c81890530c923ad407d85711d42006c20b8fce801b025404e803b206201ac06a80df01fe03dc16e8065001a02b404c400d844a024c0618639001a125c24380eb0282087c05d889481bf3b7c2bb863681ab40c407f8eb520c502b609b8f0d0a061ee478a40938186036a035c09500760274818806b01aa0b74056809302620d42049c0ad044a03fc0eb8063056a04840618633012502b607f81d700c60c348cc85770afa161406180df015a0d4206fc15301bd035681882dd01a904c609b82330ec1035681880ff0582035407580f714e222ac55a8a050bc2106a090c0fb047e1f0c18680f70c5a40840bd841700360d240d283ff10b60a2206ac22517f2075c031830d233215dc2be8585018603348e5832d079a0a7c056c9ad0ec20e041f2406b812a00ec04e903101fe0194035809905620d4416e822501fe019407b835b01aa02b40908e4906020c82090c64309a23254447805513c903560e5852702420cc4056806d1f2e32a402a888881330d4407f806506b6030c16e822501ee04c40e580d50c86050405684d1111e2a444f2809912f504c60e58527024202b47f1806d066245c41f4406d80da21ea090c141043e02b4268888e8177048410f888e815b072c55680ad11d2260444a809913dd024e0d68331026101ae04a803b013a40c407f806b0076027481882dd01760ad4157814d1d1e2fe411280cc80d740c416e8bf9044a01ac14d91a90186178469c406b812604dc03581790c69024e07b903105ba0d6c049822517f2030c0bc8da3092a12644f141798a02053e14c8618824f16540e181ce817700ec04e903105ba00ec04e903117f208940bc82b10176) (ReplayFast.packedGroup 6 0x19e04180618bae13642b889230c2a018400686490702111c01d406180060d3c014857f0ae2140c1e384bf00f63ea4249402980ea17642eb80670052424490b846109b215e47c1806100ca016c25f408388c201ee26c85791f0601fa014c02900eb01d4033400980122daa03ac46109b215e42b880739f0618d403f402980ce118426c85791f0601840338461005215e47c184d92322016c03f402980ce15e47c1846109b200a4030cfb500fd00a6033850100c217642eb92170af23e0c076846109fe04ac13f802901320d145d1407187161852035c33f173d019e26c85790bae3e0c30a8a610702111c03f40618412424c5b881111661011e0238af31742045c5b8405d8afe175c24287f7170e2c340878b4e80a70b3c0334047875a2e1c0918af0808710840e940379e56026a014cb391722041c5bb402788c200a200fcf7f057d003600f800d08c6009a01ac4e51ba500ae1c58f4c803f0034013801f005318540a39266804f0a7c00f402182ea26d200fc00d006a02b400f80af004e0bb401480210272052428086388053003400f80ad00520c5c22f81488053003401a80ad003e02bc01382ed0596030c7da806509c208940384027803e02b401a800d0b3e00a40138139107a0522013c0ad006a0034013801f0052167c22f80d30a1e433c1ef8156805302b40068035003e009c06180d10052167c41e800d003e1dec013402981a6167c7cc814d029601d48a1801d04823cb40d781648043003400f80210159009e0068035015a007c2cf8021107a167c06981491d46011c22683170bb63cb40d7836f02ca0692010c0d308be01ca00fc01f015a00348648e8901ad007e01a80ad003e1b94159401f801a008400f81390c96038a00fc01f001a3bfc071401f801a02b401080c3219200a405c8f8b1f923e0c325813d027e007c1e1850122c2044c28f80ab01ba049200fc00d015a030c864842f089a089c1bd83810352007c0158027006d00a60108035015a02ec1f18021001a02ec325813d1f0615bc0148fc91f1600d405680c3219210bc22682271f6a18dc1bd8381035201940f7802b004e34bc01bc043061603dc029803700ba0884785869b0efe35ec3048d7880bb38dc3048e3080a7352c3048d4e808704a41854021806a039c7c1856f0c6a0034073864b015a3e2c06180210086050c02984ff2541014e00680ad08be143a021c1bf0682089c0664021801a039c77f864b015a00840a186990086117c83a4021801a039c01480ad01863bfc3258f831f923e2c86483d3004204640498bf500d6020c24a8520804315e40068035015a030c864802109fe43dc1be83830716089c00981851f42017408e8053016d01760558341068602140b38dcf00f6056c6dc4021815a00d425b800d019e030c8648627085e143c221844500c209fc2ee8249070a0c2c07b85f9004201741a2815e80430d0c01040619d6a154c086830b0c160182073c00d01c702b486480d786a20c2c254899a8177003405690c901730d4429540b39d12015a056c00d02f60c2c050ca012525018608580ac808f49840698627089a05242248fb5062e175c0308065008e408c1b785bf014101ce950850e80af28041874035801a015c86480350172103a02bc0350172160a01ac00d021243240c78034806f038c06b4035832a00d409e8160806b061c0ca803501ce00dc0618141001a03e4039840f24c202ca01bc1950282003407380c3006a03e402b840f1f163f247c18e8924c200a4041806b092a02ec01b817881cf00d40ca800d0212039c06181410331039e073814182720582073c501018605a425f83bf0282039c930840e81cf039c09f816081cf05a407341419b4e352472b8e5508424612073c501018601ac25f83bf0922039c744840e81cf039c7c58fc903520504306830a833301c42704195801a042486480cb031f0bbc0c3ceff081d0586325840e821305740844071868201c2084c10901960bbc4d88103097600b40b04109801a030c2949175012600b4290404d821201320bec9b309a626a208dc11b196d05ee231861882f30fe40d5405d9c5e38b46cd8cdd00ba38aa0abd181089217542eb815682cb05940fa40b385360cbc08980b31a1a11ac041411d9bb236a40838d4a8217042c08e91c682d33a14331839a82af02bc8ee40d9995a046c6ad40b581b202d2098c13102ad04a61488293121102860f381f10b0d007600e8f7d159501ce65180731b5901ae03580a11265044e6508129022e044c62d412998e604a468540e781ce020a0a3c0d3053104be0978a5f092a2a82073c0ab09a646a2010c46101a6033c0a3844507ce0084055c0ab0cca06c206ec083093212540358912804314cc01040079ada374c6ee8dc1000e336a05ac0e7016a037467f410982d2319c0848d1282d3046c0838c7882b706546e541579336271c18188fa8283050471d4153843e22520a7c51d0a69052606990731dcd050672b8d7d19ca001c70e410b9a16042c68e413388120d5a098c2fb05a104863388ac6806b0b5401a40bb99ce02ec6bf410d85720a8a07fcfad14dd03de46088dd0ad222ea056cda71a92041c6ea40a18522240a02bce591b4e044c6a4400d801a02848808f8b1f92498402b890d116224dc48489550a3203da050c00d0142015c0068f8b1f92498445880ad126e)))) (q (q (ReplayFast.packedGroup 6 0x12dc01087e5102a143c0518eff106a15a43f740218a1e3e2c31384d9001a1fec77f80650076192c11280cf0062005c0664011801e00fc25988330022003c01f800d201e12cc06a4011801e00fc2598833007e12cc00780110082295c1a8802080830044006803f096e0b9c73180ca802f054c4744011801e00fc25b84b309b2005c0548010802f00343fd824b05ce414c13e8e63044a424406d861b11d1003e020800f0a1e498477f80a310361fc418585690fcd003e035835100d6005c020803f096e121c04f900f0c2a206c007838b0b35003e3fe87dd0bde209c3f884d10bf60bec117800e813f027c40d40a98b36428c864409f8812027c055406b8082214a007c409001e3e5a00bc041002e080200dc5950fa1005e020803f096e40c400d80af033a18541c387fd007e12cc00b80410a1e0ffc105881b0017002c42240178c4e165c00b401b896e1ff4259801b10a601ac41387e709a20bfc058406b8532432200dd03105ce2fbc82980a901f6050c00d846f00d502ae3f38357101901ae20b806a808300fc25b862709b2003405592610ff6143c0328eff0076192c01880a3019e0c2c14e8040819f050c95040ab807e12dc055800d140a033c06bd00f06a1033e01f84b70156143c4ee8a050812121c1ff89d306ae25aa055c0ab019e1364008850f0172034c95040d187023e82067c4d901560044015c02b0b3502ae01f8487019e02aa065c2e70ff6414c112827d216a0d440658bf904ca036a067c00d05ce0e4c818863720a63ad42c480eb216a46dc287816b0e9e0fc412987211dde228205dc35114e102ae006803f05ce398c25b84872062414c75a822504fa03ac85a850f0196064c06d80ab07fe2fe41a284d3017621fa061c7531e3e067a05fc2f704d102ee1c980550b2a39fc355880b0a1d02de1608636816302b433587af0782206c424800b207e1852056c75b103502a675a80a8815712dc33f849681533a84829403f807e3bfc9308f8b1f9202ac054830b0fb2214442487f10fce0b2417440ab8a1e00fc77f84d900760034325924d080212fa054c03f0a1e4984051d0a30c3101764e18850807f028c01f805c8147143c20084d9014601fa04fc3ff0a1d01762fb8856807f017404f803e814f186412d8074807f00fc051c4bf0a1e103c1be8492813f12c43278ab4813b03646f9400380060eaa01cc0030071026e00190ac8127000c85d408b8006028a044c00323b90216001842c8107000c7604081800609ba03dc00323d101d6001917e80e7000c308404b8006012a035c0031f9d0116001804480cf000c05340618006177202ec50f080211a425f401f8472007a02dc5a715b5013607880a8808f03fc1854041809a18340df403f805200de26c809c8063000c85840298bee214a004c489001100960698ec4801f15841fa40098bd60ec2002c4cf0b9d000e2bc8f8301da0d442bc8f8301da000c2b880468007003c00191610009000e0028463000615e40078501017e016a001c5710c6a000c1a78273001215e47c1812b007d001630a838b0c320094131800f1f52002430280030af215fc0ae8f8309b203b402e83e5010217dc1058a6118762c3c61a800516a500960148298801f15e42b8800f0c6e00247c18036801f00940078003069e00c4761826a807f15fc2eb847d0fee082c61f40318012019a012c061071200fc2b8800f00060d3c13980310c6a009201fc03f0062003c6208003069e146c30b865b0082210455d4025893a009452f403f8cbe0182018c0730062018403585791f06003c2b8863500e64244789846306fe0024309803f0ce501ce030800f08c600242bc806b1f0601ca01fc51d0fee0cd401f83fd04163da40c440738afe175c23e800300ce0ff41058c3f16a6108c40d406b801e0024001834f04e6019e001851b103621141a987fc801f0184007841f06a90096001851b0cc1003e7cf80610712018430980410012146c007805b108a000c1a7876f159e148c5c7400f80c2184c2bc8041001218142308f8306fe04ac07683c9001e082c25985f6801f000c0128ba318862d4c5dd800f01610106001834f0bae174c28d8261008101866c18b971246016e004883e808f18dc00485f6806f17dc07640298f861f7c17640098af200a40048f8301da118c32980948063107c30b4029806e00a48488619008e00a42eb800900c200c2023c029001215c4789841f036e18ec016808a805300a401bc00902b900a600480030afe175c023802908fa00dc035809f102e112402d802d169e30fc5d08b6b0842138c2198a448053360c014800900060d3c2bf8571078e020425c4029808e00242eb8029013e2e5c2248094808f00242eb81bb008e00a45cb86150702111c04a404780123c4c097824e8053083402d808e801315e42b884d900ce1184004850100e500262ec85d70012019c84892170186118401484d900060d3c2bf8571008e13fc1e384bf0c9200ea033c0090c32017403d80618ae207fa02ec5d71f52111a004c02900060d3c2bf85d70ae2018423e83cb006e019c282837f0c6a1fdc02e8137161a2d3c61f8c33185604d459380890011019e0148061006e000c1a7857f0ae20f2c2eb847d0af2141c4d68f830fee01740768c3f0272190c6094061805215e403084610a0213fc7c1812b01da06e403384b30131) (q (ReplayFast.packedGroup 6 0x19243fd8fab096e102405c887510fa480c079885f10da00962cb86491d6a136401d8763004a117403d40b98062102400d8eb5012e165c32487fb05823eac25b848710f621c417d920301e63fe442e886b111e467c13080248063025c3fd88890b2e025c32489ab0b2e3eac00d84b713ba12cc52b804d017629c42d38ea514d615348ab8e9c8037206c04b87fb1f56006c010c22501ba008200dcfab012e214c75a85970c921fec00884b70172068418b81e10fa21fc43fe801b101a21240e28515006102e67d58853002212cc24380b910661f9c099880c817301e41f3837b01a102ae2a88f4c812f04641a885970a5901ee1308eea80df47540064021804202e428082010c2a025c01084b7096601ec100854510361ff4419806f0aa2211203dc021012e080430284b3018e02e428080ab090e1364321863f103620cc204926d101a01ec1e240c78042214a03dc13f026e04ec03d40b98042214c00780ab0042025c25b84b30402166c1c688331036209c26887fd08a23c1c42283851f41025e01480219f923e2c32587d91dfe0c6c0104005801e20cc228880d1092209c2ff800480f7367c72280971ae500863f8884900421f9a011c07b0045008601080c68047008c055927d24fe03e491580b881f3008c055927d01f23b6c2068135016211841d181568047008c08d850d0966047477f814d86161954023411d82361434259811c8237008c08d814d02a612cc0098157801a08020a9c11b029a0476011840e8237008c09a811d0aca103a011c0231dea21bc2b2811a829b4204280927c829343541b881488297029c25c4149881a3a1c08080d8818b0a841a88147058e194c17d8fb5096626044f782310bfa0034125929d1ebe071437f86fd0da61bbc0f1803b068209e406286a8828f004c1d440cb86162224438856910d500ce006803b006603ec065414184b60182094c65317f10496829813917dd03be2a29099249103b62b4896a801305c400440458b7a011204fc37701da0f9c226813b013d037e058802f012902b600687dc81530f541e88cea8103020451384c31439020626484c514f1018e054803a80af196441f4023a45604d42cd40138c6a18e417380130ade015c7c180ee8027018c31a856f1002004c7c188aa8027004c01186350ade18e41738f911f56189c02b8f830a56281456b809307261014538805f1daa4a1a009c0230026136431a85750ade18e4173806300763b6c7c18ab480ef22ac28b929c80c70d4402bc0230026136431c82e7007611842b38f4c804718e41738f9110023eac3fe87f1108a1f4428980230fce3d7c37f8057101a3a2410080631066029c38f88271036101427340638c6a18e41738fab108a20043e880230fce16247c887fd0fe23d7c37f8057101a3a2442987010cd6071428983650c8202b202bc1c50a2618941c781df0b1e013c42940238c720b9c31a87f110021f440e28fab108a144c7c887fd0b1215bc011880d006246d4429403185820d4417d82a5052e13540bd882680473a2442983510026119480740138c6a15bc0098f83206d004e31c82e71f22189c0098a6d012a118c0bd80a7201e04a2009ca010c6a15bc7c180310c720b9c7c888011f56189c02b8077046e0a5c04980811eae060c6eb8013050e49a4031813d004501de82386530c4a266c5028ad7153629c406f82310c06114c24f405788c605ec053900f04b6018420290490ca60232018c6350ade20047d5862700ee00c4326805681bb03743ec40778c6a15bc3268057024a118c03b906700ae049423180771f2205740a081590ca6037c6f6414180ae18e4092846300ee0b9c329812b93360bdc4e34125824a20fc31a80570aea18e41738f910c4e025476d817b0253096c0308405130e27d455080f3136d049616c84d902b9023650289c710a603cc4cd40318062112a025c06902f900ce0468032808b012c02240098b1a0022016c02d0129004627f8010815713fc05540c9873a0322091c6270061042627884ba8157140c007402d9f1623bc055802d136e20fc0068109130e3f241a68abe805b20fc00681091f160c548e1898724f20bf401640ab907e0b6c1638123015626da091c2c1107e00344dc8fcd0f9d042611b925314be0a5c1db402d907e00347c580ab062a440411c91c3021200b41128e46823b04d409e884e812f025c24640118a06004208dc00d005104660068852815f0464829811b02320b9c73188dd0602295c075881b015e292c194812f09323a5c4ee40af90360b9c85a8e6311ba0c040578975216e1fec1128889043e0b5c7098e390322051453581fd1df6134c507411b823222745384119801a206a08bc7fb0019044e161819a803300644e0411189b2080c55a84c31535043e7c1856f08c200040078634821b10341d185c68217119c2084109810a12ea083ce0102363582019c315006503fe2628f0881ef180421340ed871a4072073c8c110e216644d140e381e2265a06ec21f0fa103668af8060809f3e2c3ec4045808a013a053c463014d013624c804c81ab00ec03f8bef0019033e03391e68197414c03f40b781ee0c2a058c00f0a1502ae18a800d16120252054c2e70019027e007851080d749e403683f31102087c4694041816e08f201fc62f005100161b1800480430cdc20c400f807e003c00892610966) (ReplayFast.packedGroup 6 0x6e00180272085005e018805106620d041a28027002e006c4384017843e00cc19883450676004400984870006005c0788fcb07c1005e10f8331000a005a018c0110006001401882c7068a0d04198801b043e00f407880178042005c824403d9b1a31bc6c581dd04c2361a00bc003004e00147448f8b002e234c09683e08037000c16380110026121c1258027000a0004313801b253a4a2c44d86531b1a362c455825b052e3a24435888100c208c42628405007900c6018821f0067230400089b70ca63e2c4e34031804e21c2010c00500022a8200dc02700021972008c00d0005002e18580010141000e00180270fa1000e00880030062009c00280010c4e20fc4098a57015e1fb44108033103a3a240a384f7100a121c176817b098a0a5c0a087e3080a3d7c7908f088007000c2ce80210062002c413817b051618dc01382ed08c6403c160801b1f163f243ec88490fe203843f3400b9dfe006a001c003000a20ca001c0030013000400280408007000c32987dd00061ff4004800b10a5010625c8012806b009c11440318036192c0088005006220ca019c00100ad00c6429831b062a102c000883f004e051c2438e89063a1f643e887e70fe220341628f651e4203fa013c117000220fc83387fb001a00043fd87dd206220fc00288330fe2206c7448f8b101a17943ec40218002129a008c001206900160088653000900460008021136e0004008889b0002045c41f4011800220fc0068095000a0bec64f8a6d1dea01d4075823b08fe121c05386370b1227d418c81c5032d00160008005005a0042010c001107e009c006401180022b1c002c02110a600cc02780e9220200440028fc924c200bc42487e7101a1fc428c8463104d00160748011000200c440d830b000a115c056880d02e61ff4042882708ce0a52018c001096a327c0854021804203a400687fb1f0a00c40ac801100023e2c112806b006900ce7c280110002100a018d10102b200440008f8b1f0a08942018fc924c237341a0904300da058c02a8065190d00860ac8011000200c474c8403024200846f0811700ca00cc6438103022900ce16b82c710e900c67c2800d05d60194010800d0022000409082eb02b200042018c87038222aa012c25b0c310086000815c802300043138011015a00840a48095006600c4744804102ba0df44a98131063e0092020c0010c4e004405680210292025401980311d120e7c7808131063e057413a402180420e7c31b856f098d00962368def09f239a2010c021004a000425a8011015a189c0a5803300623a2402086190282022c23c815d07dd01060108001004a12d400880ad0c4e052c01980311d120e7c0ae808b07de11e408089e101b100ce012801102fe02b2018c011015a009e173871c804b000405940218022004c056401b800240da008c24b001a000441f86531d12214a007ccef015233b41eb8e6080170764125800b001e2af44df400f801e44040084019806a3732008c00109723eac0378844801f092c0ec8f451dfe0bb2005c2a103b2092c1768eb5001a2112002c65904960034001c83f0003002c0018517001e121c7e4801100023a2408780048023000c0078fc90016145c7c5864b00421f6417a881b10661fec77f84090fba212418587f10a2a17cc089400f83ca000a005c0030a2e18f4005800d04961fec7da807713de22747e489b3155a189428a8e891f06289c2d285bb071e049c474400b9f6a00343fd800f0016000c7e484d90022043c01d40118c460c2c9308e891f16032c7f580b70022270406089a28023480c076400f80062274006400b8006145c05789dd1356002c08b88888017000c85f804c8007000c0ab800b001e3ed43fe400b801e000c00880190232209c012801b09a2002a00cc003004e4322008c81b001f0034001c0310026004400785010176000c009800f0a0200c40088fb50ff6009423484d90076018c06a80330c92414c13e8145017a1ee404c84968007003c2288031002600447da87fb004a006c313881b004221140b987fd1e0e13442698827101a000c1a3400f810e13640208013001e049401d81550062121c7da87fb004a006c82180591356268c43884090726015402f82550e361c942a287490dae3d347a080e715a60064025405985f6016443d88890812480c0f580f310ba1d74435878f201e03bc18540598a26071403d89dd081217ac02c80d712d5021e009800f024a01040aa8031090e3ed43fd8025003622844fd89bf00f70bec07140418036211401280310ff6004c40d84090042144c2f580410c66398c3f887d1058a01ea020c81b0bd6144c32480410fa201ee3f881c500b2035c3f3403190a600c44e38fb50ff62fbc173905304fa0c4409c822517f2424406d40319f6a28143fd8025003622ac1c98a7115ae047c8f24025804a1b9425987910026021a012cab5004a1b9401886e500261fec7da8bef05ce414c13e831101f604e40108225002e02f406d40258ca201ec012830b002612cc26c80b9106501ee1598031801a20ca012c025001a0acc3f7402581ea004a00dc0ab00f600c400d80970b2e19243fd8fab096612dc4e38ab5140a014c204808d004a2fe205dc59b06a102ae04b801b06a2165c32484d9015600ea05cc0c5201e118401d407b812e1fec7d584b3112a00c400d80970b2e))) (q (q (ReplayFast.packedGroup 5 0xd601a805480af015c01c82f9002d015e32b88ef05f226da01ac0570c9600a401b8461006a02c202bc64b00050156325800680a74984003403b80320c0400d40398036195c4774035826a1aa2019c4d9001a008c024400b9dfe00ec0058053005201543f88009104e00cc930803880673a240198f8b1f921f6428c803480ab00a43f882c900a900263258461001101567c592611f921f643f3834d1091014e41f86570061014626c800280130024058404f862a470c0064047802e08c401240018002011a026c0010219012e000805a806f000401b4029800200a2024c00100fd0116000929a808700048b7404180023e0201ec001158900e600087e8806b000442540338002203a018c00110a100be00084ba804f000454c402580022662010c0011475006e00088f88033000457340178002271200ac0011565004e0008ada80230004537400b80020172004c0010012498409e831508de0532004c00108c2498418a814c800f0004207400588be0dac363813b0899000e2c180018002002400840018022496c000815d0022002c00183890c32403c8514003802e000c00280110c4e002c0098067020a012401380011f1608940678e89005a1a643258f83005e3f2493081430ade42442318033035618dc0a08081000e13ec27440138022004c00b9091002e009c40b8021002a006c0018019092d005600a83890042005400b863300160044019809b0062189c0128038806700140fb4025802e060400580050c4e184c0338089004a0412018c01b0006009c1128032804b005c024801b000a000c34c80010c4e00d402281a7049a0544274821109f6001a00ac02101be002c008900f0c66008400d8005002e005434c8027004a05140a1816d016a00d41c5861d04c2069c114807d00624a34122403180060014000824d08060de40184035802e0014313814e804b00840124031820e0e9c1dd84f9013a36dc69480431bed0096008800b004a403c00b862700e6022c8424021801600440138021031a18648518030806704c418f8129012100c6010802f00350086231800a8037002c0088001000a005c04a84630c32185480780130c4e019c0828049019e12e4084859d0282101400d838b23da0dec1f3401b8022004c0018005000204241608a5f004e006c518889f154a26ec4c481c5017d006e0088013090e0004010898706ae28ba00cc0050221005e01a80110036004c24380170006009c00280010032226c4db8aa114da071402980f113ea3624199834314be00b404a8d9f1b360d9c2318297145e185418f80790716488a00cc0110026005c001802702b2048c066808f0031) (ReplayFast.packedGroup 4 0x1dac37d86f90a7205bc00d818b02ee005a003c0270002002400c802505fe17f4006801525021ea43a58031001a005405280108003001c77f8000803b003400a8027003a008426984c5003200f4325831506360024000401d9d12001c00e800d1d120064022802708c200ac354813b01461b1a00ec00d1d120064022802701a61aa4003400d8062008c01e800d005218ac013840d012600748808f8b1dea020c00b804700ce006c02180eb020208ec75b86ff0ed600cc2d981a28067006c0128027002603940c880f71c460d849374023804e008c01a401d806201a4013801d1f16006c0e38e89004216c4150840d0c56003477a809301d60094021875f0dfe1b743b58fc90026064407b83d704090076013840d0c560064019803d099a00847438e91020203f4018800d00ea036411d80c9009a0dc400e83bb10b500a63298018804f009c012802924c2006201bc22500823942013c02700523bfc00c4029805218f426c8036806700cc0184035801a00c2013c027006a00de0248030806b0144013ce890042005c0138f8b003614647e480128053194c01e401f806a192c00f864f05fe0bec012803b2082005a00fc0390c96015401a8029001a00dc230900f003e04aa01cc03500063e3402b90270072195c47782fd130d00e601c82fd0049)) (q (ReplayFast.packedGroup 2 0xe01680028003000400180070626001c0188001001a04bc00e804f005e00da003c031000200f40068015002e3a247c580210036030c8734001800e014c00040078002009c230900f0069000601380010012006401282ff0bfa118400e800d002a3d340388545000e008404f80310026012c1e087ad0f52) (ReplayFast.packedGroup 1 0x86570002000c0058049007d000e00089c3000600043278461000a02c430a8009147a1aa40388381027a04ec00f800e800b118401580710009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24815 : (runProg 6 (evenMask 217) (s24815,get4 s24815 0) p24815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h32 h56 h64 h78 h79 h96 h100 h106 h111 h120 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u15 := (R u79 Z705 79)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24815 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4847 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1151,(R (R Z5702 u56 56) u120 120),Z1151,Z1151⟩,⟨(R u100 Z2067 100),Z6546,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z3014 57),(R Z7480 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z5144 u56 56) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1375,Z5796,Z1375,Z1375⟩,⟨(R Z2345 u111 111),Z6782,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3380⟩,⟨⟨(R u79 Z640 79),Z5316,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1562 32),Z5994,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2493,Z7041,Z2493,Z2493⟩,Z3595⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R (R Z5484 u56 56) u120 120),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1854 68) 100),Z6266,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R u117 Z2748 117),Z7266,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4867 u78 78) u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u32 Z1190 32),Z5723,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2151,Z6614,Z2151,Z2151⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7594 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5179 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R (R Z5819 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2361,Z6835,Z2361,Z2361⟩,Z3441⟩,⟨⟨Z666,Z5366,Z666,Z666⟩,⟨(R u32 Z1607 32),Z6074,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7073,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3675⟩,⟨⟨Z961,Z5525,Z961,Z961⟩,⟨(R u117 Z1913 117),Z6334,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2789 117),Z7336,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4887 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1276 121),Z5752,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2217,Z6694,Z2217,Z2217⟩,⟨(R u64 Z3219 64),Z7652,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R (R Z5231 u56 56) u120 120),(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨Z1500,Z5846,Z1500,Z1500⟩,⟨(R (R Z2400 u78 78) u106 106),Z6897,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3495⟩,⟨⟨(R u79 Z742 79),Z5394,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6130,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R Z2663 u123 123),Z7112,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3725⟩,⟨⟨Z1023,(R (R Z5577 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1970,Z6410,Z1970,Z1970⟩,⟨(R u57 Z2916 57),(R Z7420 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4613⟩⟩,⟨⟨⟨(R (R (R Z276 u66 66) u72 72) u78 78),Z5074,(R (R (R Z276 u66 66) u72 72) u78 78),(R (R (R Z276 u66 66) u72 72) u78 78)⟩,⟨Z1325,(R Z5772 u106 106),Z1325,Z1325⟩,⟨Z2274,Z6740,Z2274,Z2274⟩,⟨Z3323,Z7776,Z3323,Z3323⟩⟩,⟨⟨(R u4 Z560 4),Z5277,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1519,Z5868,Z1519,Z1519⟩,⟨(R u64 Z2460 64),Z6977,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3563⟩,⟨⟨(R u65 Z840 65),Z5417,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z6198,Z1765,Z1765⟩,⟨(R u53 Z2727 53),(R Z7164 u111 111),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3778⟩,⟨⟨Z1098,(R Z5670 u106 106),Z1098,Z1098⟩,⟨Z2010,(R Z6482 u111 111),Z2010,Z2010⟩,⟨(R u57 Z2949 57),Z7447,(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4799 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4851 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1158,(R Z5708 u106 106),Z1158,Z1158⟩,⟨(R u57 Z2089 57),Z6562,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3069 64),Z7503,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5153 u56 56) u106 106) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1393 u123 123),(R (R Z5803 u56 56) u120 120),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2349,Z6788,Z2349,Z2349⟩,Z3386⟩,⟨⟨Z654,(R (R Z5323 u56 56) u120 120),Z654,Z654⟩,⟨Z1571,Z6009,Z1571,Z1571⟩,⟨(R Z2502 u111 111),Z7056,(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3637⟩,⟨⟨(R (R Z916 u66 66) u84 84),Z5493,(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1862 68) 100),(R Z6282 u111 111),(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨Z2753,Z7295,Z2753,Z2753⟩,Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4873 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),Z5729,(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z2159,Z6634,Z2159,Z2159⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7634,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5188 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1471,(R (R Z5824 u56 56) u120 120),Z1471,Z1471⟩,⟨Z2365,(R Z6853 u111 111),Z2365,Z2365⟩,Z3454⟩,⟨⟨Z670,Z5372,Z670,Z670⟩,⟨(R u32 Z1611 32),(R Z6090 u111 111),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2585,(R Z7079 u111 111),Z2585,Z2585⟩,Z3686⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5538 u56 56) u120 120),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1925,Z6354,Z1925,Z1925⟩,⟨(R u53 Z2818 53),Z7348,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z4894 u56 56) u78 78) u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1282,(R Z5756 u106 106),Z1282,Z1282⟩,⟨(R (R Z2238 u111 111) u123 123),Z6719,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z7657 u111 111),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z5254 u56 56) u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1504 32),Z5850,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2406,Z6910,Z2406,Z2406⟩,Z3503⟩,⟨⟨(R u79 Z752 79),(R (R Z5399 u56 56) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u65 Z1700 65),Z6142,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2670,Z7118,Z2670,Z2670⟩,Z3733⟩,⟨⟨(R u117 Z1053 117),Z5586,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1974,Z6426,Z1974,Z1974⟩,⟨(R u57 Z2922 57),Z7425,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4717 u56 56) u120 120)⟩⟩,⟨⟨⟨Z291,Z5095,Z291,Z291⟩,⟨(R Z1337 u122 122),(R Z5778 u106 106),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2295,Z6744,Z2295,Z2295⟩,⟨Z3333,(R Z7788 u111 111),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5288 u56 56) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1535,Z5872,Z1535,Z1535⟩,⟨Z2465,(R Z6998 u111 111),Z2465,Z2465⟩,Z3570⟩,⟨⟨Z859,Z5447,Z859,Z859⟩,⟨(R Z1789 u36 36),Z6214,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u53 Z2732 53),Z7196,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3787⟩,⟨⟨Z1113,Z5678,Z1113,Z1113⟩,⟨Z2026,Z6497,Z2026,Z2026⟩,⟨(R u57 Z2953 57),Z7455,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4811 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4858 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1164,(R Z5715 u106 106),Z1164,Z1164⟩,⟨(R u121 Z2125 121),Z6582,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3076,Z7567,Z3076,Z3076⟩⟩,⟨⟨Z387,Z5163,Z387,Z387⟩,⟨(R u32 Z1401 32),(R (R Z5807 u56 56) u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2353,Z6818,Z2353,Z2353⟩,Z3415⟩,⟨⟨Z658,Z5339,Z658,Z658⟩,⟨(R u79 Z1593 79),Z6022,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2506 u128 128),Z7062,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3644⟩,⟨⟨Z935,(R (R Z5499 u56 56) u120 120),Z935,Z935⟩,⟨(R u53 Z1877 53),Z6302,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2761 53),Z7301,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4878 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u57 Z1248 57),Z5737,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z6654,Z2194,Z2194⟩,⟨Z3183,Z7638,Z3183,Z3183⟩⟩,⟨⟨Z453,(R (R Z5204 u56 56) u120 120),Z453,Z453⟩,⟨Z1476,(R (R Z5832 u56 56) u120 120),Z1476,Z1476⟩,⟨Z2376,Z6869,Z2376,Z2376⟩,Z3469⟩,⟨⟨Z677,(R (R (R Z5378 u56 56) u106 106) u120 120),Z677,Z677⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6110,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R Z2610 u122 122),Z7089,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3696⟩,⟨⟨(R u4 Z978 4),Z5558,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1945,Z6370,Z1945,Z1945⟩,⟨(R u53 Z2822 53),Z7360,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3886⟩⟩,⟨⟨⟨Z228,(R (R (R Z4899 u56 56) u78 78) u120 120),Z228,Z228⟩,⟨Z1305,(R Z5760 u106 106),Z1305,Z1305⟩,⟨Z2242,Z6727,Z2242,Z2242⟩,⟨(R u64 (R u32 Z3271 32) 64),(R Z7682 u111 111),(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩,⟨⟨Z535,Z5260,Z535,Z535⟩,⟨Z1510,Z5854,Z1510,Z1510⟩,⟨Z2413,(R Z6929 u111 111),Z2413,Z2413⟩,Z3530⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z5405,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1717,(R Z6157 u111 111),Z1717,Z1717⟩,⟨(R u100 Z2706 100),Z7133,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3739⟩,⟨⟨(R u117 Z1064 117),Z5656,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1982,Z6442,Z1982,Z1982⟩,⟨(R u57 Z2929 57),Z7430,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R (R Z4764 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R Z306 u15 15),(R (R Z5111 u56 56) u120 120),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1346,(R (R (R Z5785 u56 56) u106 106) u120 120),Z1346,Z1346⟩,⟨Z2319,Z6767,Z2319,Z2319⟩,⟨Z3351,Z7818,Z3351,Z3351⟩⟩,⟨⟨Z609,Z5297,Z609,Z609⟩,⟨(R (R Z1550 u78 78) u96 96),Z5966,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2469,Z7009,Z2469,Z2469⟩,Z3577⟩,⟨⟨Z882,Z5463,Z882,Z882⟩,⟨Z1802,Z6234,Z1802,Z1802⟩,⟨(R u117 Z2738 117),Z7228,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3799⟩,⟨⟨Z1122,Z5685,Z1122,Z1122⟩,⟨Z2030,Z6514,Z2030,Z2030⟩,⟨(R u57 Z3000 57),Z7462,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R (R Z4822 u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4863 u78 78) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1179,Z5719,Z1179,Z1179⟩,⟨Z2138,Z6594,Z2138,Z2138⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),Z7576,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z5173,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5812 u56 56) u120 120),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2357,Z6825,Z2357,Z2357⟩,Z3425⟩,⟨⟨Z662,Z5360,Z662,Z662⟩,⟨Z1597,Z6050,Z1597,Z1597⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7066,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3651⟩,⟨⟨Z942,(R (R Z5504 u56 56) u120 120),Z942,Z942⟩,⟨(R u117 Z1900 117),Z6318,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2785 117),Z7305,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3874⟩⟩,⟨⟨⟨Z175,(R Z4882 u78 78),Z175,Z175⟩,⟨(R u121 Z1268 121),(R (R Z5747 u56 56) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,Z6674,Z2210,Z2210⟩,⟨(R (R Z3207 u122 122) u128 128),Z7643,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z464,Z5217,Z464,Z464⟩,⟨Z1495,Z5837,Z1495,Z1495⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6878 u111 111),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3488⟩,⟨⟨(R u79 Z734 79),Z5387,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1620 32),Z6122,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2635,Z7107,Z2635,Z2635⟩,Z3713⟩,⟨⟨(R u4 Z986 4),Z5570,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1959,Z6386,Z1959,Z1959⟩,⟨(R u117 Z2846 117),Z7399,(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R (R Z4407 u56 56) u120 120)⟩⟩,⟨⟨⟨Z250,Z5065,Z250,Z250⟩,⟨Z1314,(R Z5765 u106 106),Z1314,Z1314⟩,⟨(R Z2264 u36 36),Z6736,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u64 (R u32 Z3283 32) 64),Z7693,(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z5268 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1515 32),(R (R Z5863 u56 56) u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2454,Z6940,Z2454,Z2454⟩,Z3536⟩,⟨⟨(R u32 Z774 32),(R (R Z5412 u56 56) u120 120),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1738 u36 36),Z6178,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u53 Z2723 53),Z7148,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3760⟩,⟨⟨Z1076,(R Z5664 u106 106),Z1076,Z1076⟩,⟨Z1998,Z6462,Z1998,Z1998⟩,⟨(R u121 Z2943 121),Z7439,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R (R Z4780 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u79 Z327 79),Z5131,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1364,(R (R Z5792 u56 56) u120 120),Z1364,Z1364⟩,⟨Z2328,Z6774,Z2328,Z2328⟩,⟨Z3357,(R Z7843 u111 111),Z3357,Z3357⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z5308 u56 56) u120 120),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u32 Z1555 32),Z5981,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u64 Z2473 64),Z7017,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3589⟩,⟨⟨Z895,Z5476,Z895,Z895⟩,⟨(R Z1817 u67 67),Z6250,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u117 Z2742 117),Z7243,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3808⟩,⟨⟨Z1127,Z5692,Z1127,Z1127⟩,⟨(R (R Z2055 u36 36) u56 56),Z6519,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u57 Z3010 57),Z7474,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4841 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4848 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1153,(R (R Z5703 u56 56) u120 120),Z1153,Z1153⟩,⟨(R (R Z2080 u72 72) u120 120),Z6550,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u57 Z3015 57),(R Z7483 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z341 4),Z5147,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1389 u123 123),(R (R Z5798 u56 56) u120 120),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2346,Z6783,Z2346,Z2346⟩,Z3382⟩,⟨⟨(R u79 Z641 79),(R Z5317 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1564,Z5998,Z1564,Z1564⟩,⟨Z2495,Z7042,Z2495,Z2495⟩,Z3596⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z5485,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1857 68) 100),Z6270,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨(R u117 Z2749 117),(R Z7275 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4868 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u96 96),Z5724,(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨Z2154,(R Z6618 u111 111),Z2154,Z2154⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7602 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5183 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1450,Z5821,Z1450,Z1450⟩,⟨Z2362,Z6844,Z2362,Z2362⟩,Z3443⟩,⟨⟨Z667,Z5367,Z667,Z667⟩,⟨(R u32 Z1608 32),Z6078,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2576,Z7076,Z2576,Z2576⟩,Z3677⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5528 u56 56) u120 120),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u117 Z1914 117),(R Z6338 u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2805 u120 120),Z7339,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4888 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1277 121),(R Z5753 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,(R Z6702 u111 111),Z2219,Z2219⟩,⟨(R u64 Z3221 64),Z7653,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R (R (R Z492 u66 66) u76 76) u78 78) u106 106),Z5234,(R (R (R (R Z492 u66 66) u76 76) u78 78) u106 106),(R (R (R (R Z492 u66 66) u76 76) u78 78) u106 106)⟩,⟨(R u32 Z1501 32),(R (R Z5847 u56 56) u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2402,(R Z6898 u111 111),Z2402,Z2402⟩,Z3498⟩,⟨⟨(R u79 Z743 79),Z5396,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6133,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R Z2665 u123 123),Z7113,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3726⟩,⟨⟨(R u53 Z1027 53),(R (R Z5581 u56 56) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1971,Z6414,Z1971,Z1971⟩,⟨(R u57 Z2917 57),Z7421,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4635 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z5081,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1326,(R Z5773 u106 106),Z1326,Z1326⟩,⟨(R u100 Z2276 100),Z6741,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3325,(R Z7779 u111 111),Z3325,Z3325⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5281 u56 56) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1520,(R (R Z5869 u56 56) u120 120),Z1520,Z1520⟩,⟨Z2461,Z6980,Z2461,Z2461⟩,Z3566⟩,⟨⟨(R u65 Z845 65),Z5424,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,Z6202,Z1782,Z1782⟩,⟨(R u53 Z2728 53),(R Z7167 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3780⟩,⟨⟨Z1100,(R Z5671 u106 106),Z1100,Z1100⟩,⟨Z2013,Z6486,Z2013,Z2013⟩,⟨(R u57 Z2950 57),Z7449,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4803 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4853 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1160,(R Z5709 u106 106),Z1160,Z1160⟩,⟨(R u57 Z2095 57),Z6570,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3070 64),Z7510,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z5156 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1394,Z5804,Z1394,Z1394⟩,⟨Z2350,Z6789,Z2350,Z2350⟩,Z3390⟩,⟨⟨Z655,Z5326,Z655,Z655⟩,⟨Z1590,Z6010,Z1590,Z1590⟩,⟨(R (R Z2503 u111 111) u128 128),Z7057,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3639⟩,⟨⟨Z917,Z5494,Z917,Z917⟩,⟨(R u100 (R u68 Z1863 68) 100),Z6286,(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨(R u53 Z2758 53),Z7296,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4874 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1235,Z5730,Z1235,Z1235⟩,⟨Z2161,Z6638,Z2161,Z2161⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7635,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z436,(R (R Z5189 u56 56) u120 120),Z436,Z436⟩,⟨Z1472,Z5827,Z1472,Z1472⟩,⟨Z2366,Z6859,Z2366,Z2366⟩,Z3455⟩,⟨⟨Z671,(R Z5373 u106 106),Z671,Z671⟩,⟨(R u32 Z1612 32),Z6094,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2602,Z7080,Z2602,Z2602⟩,Z3689⟩,⟨⟨(R Z969 u67 67),(R (R (R Z5547 u56 56) u106 106) u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1931,Z6358,Z1931,Z1931⟩,⟨(R u53 Z2819 53),Z7349,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4896 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1288,(R (R (R Z5757 u56 56) u106 106) u120 120),Z1288,Z1288⟩,⟨(R Z2239 u123 123),Z6723,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),Z7661,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩,⟨⟨Z517,Z5257,Z517,Z517⟩,⟨Z1505,Z5851,Z1505,Z1505⟩,⟨Z2407,Z6912,Z2407,Z2407⟩,Z3505⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z5401,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u65 Z1703 65),Z6146,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2692 u36 36) u56 56),Z7123,(R (R Z2692 u36 36) u56 56),(R (R Z2692 u36 36) u56 56)⟩,Z3735⟩,⟨⟨(R u117 Z1056 117),(R Z5653 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1975,Z6430,Z1975,Z1975⟩,⟨(R u57 Z2926 57),Z7426,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4719 u56 56) u120 120)⟩⟩,⟨⟨⟨Z297,(R (R Z5098 u56 56) u120 120),Z297,Z297⟩,⟨(R Z1338 u122 122),(R (R (R Z5779 u56 56) u106 106) u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2299,(R Z6745 u111 111),Z2299,Z2299⟩,⟨Z3337,Z7797,Z3337,Z3337⟩⟩,⟨⟨Z599,Z5290,Z599,Z599⟩,⟨Z1544,Z5954,Z1544,Z1544⟩,⟨(R u64 Z2466 64),Z7002,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3572⟩,⟨⟨Z864,(R (R Z5450 u56 56) u120 120),Z864,Z864⟩,⟨(R u100 Z1796 100),Z6218,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u53 Z2735 53),Z7197,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3789⟩,⟨⟨Z1114,Z5679,Z1114,Z1114⟩,⟨(R Z2027 u111 111),Z6502,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2954 57),Z7456,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4812 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4859 u78 78) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1165,(R Z5716 u106 106),Z1165,Z1165⟩,⟨(R u121 Z2126 121),Z6586,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3098,Z7568,Z3098,Z3098⟩⟩,⟨⟨(R u1 Z389 1),Z5164,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1407 32),Z5809,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2354,Z6819,Z2354,Z2354⟩,Z3417⟩,⟨⟨Z659,(R Z5353 u106 106),Z659,Z659⟩,⟨Z1594,Z6030,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7063,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3645⟩,⟨⟨Z938,Z5500,Z938,Z938⟩,⟨(R u53 Z1879 53),Z6306,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2762 53),Z7302,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4879 u56 56) u78 78) u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u57 Z1253 57),(R (R Z5739 u56 56) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2196,Z6658,Z2196,Z2196⟩,⟨Z3204,Z7639,Z3204,Z3204⟩⟩,⟨⟨Z459,Z5207,Z459,Z459⟩,⟨Z1479,(R (R Z5833 u56 56) u120 120),Z1479,Z1479⟩,⟨Z2377,Z6870,Z2377,Z2377⟩,Z3470⟩,⟨⟨Z678,(R Z5379 u106 106),Z678,Z678⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6114,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R Z2611 u122 122),(R Z7092 u111 111),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3707⟩,⟨⟨(R u4 Z980 4),(R (R Z5562 u56 56) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1948,Z6374,Z1948,Z1948⟩,⟨(R u117 Z2843 117),Z7384,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3890⟩⟩,⟨⟨⟨Z242,(R (R (R Z4900 u56 56) u78 78) u120 120),Z242,Z242⟩,⟨Z1310,(R Z5761 u106 106),Z1310,Z1310⟩,⟨Z2243,(R Z6728 u111 111),Z2243,Z2243⟩,⟨(R u64 (R u32 Z3274 32) 64),(R Z7685 u111 111),(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z5264 u56 56) u120 120),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u32 Z1511 32),(R (R Z5857 u56 56) u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2415,Z6934,Z2415,Z2415⟩,Z3531⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5407,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1729,(R Z6158 u111 111),Z1729,Z1729⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7134 u111 111),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3741⟩,⟨⟨(R u117 Z1065 117),(R (R Z5659 u56 56) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1984,Z6450,Z1984,Z1984⟩,⟨(R u121 Z2939 121),(R Z7431 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u79 Z321 79),Z5113,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1349,(R Z5787 u106 106),Z1349,Z1349⟩,⟨Z2320,Z6768,Z2320,Z2320⟩,⟨Z3352,Z7833,Z3352,Z3352⟩⟩,⟨⟨Z619,Z5298,Z619,Z619⟩,⟨(R (R Z1552 u78 78) u96 96),Z5970,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u64 Z2470 64),Z7010,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3579⟩,⟨⟨Z885,(R Z5465 u106 106),Z885,Z885⟩,⟨Z1803,Z6238,Z1803,Z1803⟩,⟨(R u117 Z2739 117),Z7229,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3801⟩,⟨⟨Z1124,Z5686,Z1124,Z1124⟩,⟨Z2032,Z6515,Z2032,Z2032⟩,⟨(R u57 Z3001 57),(R Z7465 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4824 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4864 u56 56) u78 78) u106 106) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1181,Z5720,Z1181,Z1181⟩,⟨Z2147,Z6602,Z2147,Z2147⟩,⟨(R (R Z3102 u122 122) u123 123),Z7586,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5174 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5813 u56 56) u120 120),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2358,(R Z6826 u111 111),Z2358,Z2358⟩,Z3427⟩,⟨⟨Z663,Z5362,Z663,Z663⟩,⟨(R u79 Z1598 79),Z6054,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7070,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3671⟩,⟨⟨Z954,(R (R Z5505 u56 56) u120 120),Z954,Z954⟩,⟨(R u117 Z1905 117),Z6322,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2786 117),Z7332,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4883 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1270 121),(R (R Z5748 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,(R Z6678 u111 111),Z2212,Z2212⟩,⟨(R Z3208 u128 128),Z7647,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R (R Z487 u66 66) u76 76) u78 78),(R (R Z5218 u56 56) u120 120),(R (R (R Z487 u66 66) u76 76) u78 78),(R (R (R Z487 u66 66) u76 76) u78 78)⟩,⟨Z1496,(R (R Z5839 u56 56) u120 120),Z1496,Z1496⟩,⟨(R (R Z2397 u78 78) u106 106),Z6889,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3489⟩,⟨⟨(R u79 Z736 79),Z5388,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6125,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2639,Z7108,Z2639,Z2639⟩,Z3715⟩,⟨⟨(R u4 Z987 4),Z5571,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1961,(R Z6390 u111 111),Z1961,Z1961⟩,⟨(R u117 Z2847 117),Z7400,(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4555 u106 106)⟩⟩,⟨⟨⟨Z251,Z5066,Z251,Z251⟩,⟨Z1315,(R Z5766 u106 106),Z1315,Z1315⟩,⟨(R Z2267 u36 36),Z6737,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u64 (R Z3285 u56 56) 64),Z7701,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z5269 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1516 32),(R (R Z5864 u56 56) u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2456,(R Z6943 u111 111),Z2456,Z2456⟩,Z3538⟩,⟨⟨(R Z780 u15 15),(R (R Z5413 u56 56) u120 120),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1744,Z6182,Z1744,Z1744⟩,⟨(R u53 Z2724 53),(R Z7149 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3763⟩,⟨⟨Z1082,(R Z5665 u106 106),Z1082,Z1082⟩,⟨Z2003,Z6470,Z2003,Z2003⟩,⟨(R u121 Z2944 121),Z7440,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4789 u78 78) u106 106)⟩⟩,⟨⟨⟨(R (R Z330 u67 67) u72 72),(R (R Z5134 u56 56) u120 120),(R (R Z330 u67 67) u72 72),(R (R Z330 u67 67) u72 72)⟩,⟨Z1367,Z5793,Z1367,Z1367⟩,⟨Z2330,Z6775,Z2330,Z2330⟩,Z3359⟩,⟨⟨(R u79 Z637 79),(R (R Z5309 u56 56) u120 120),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1557 32),Z5982,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u64 Z2474 64),Z7022,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3591⟩,⟨⟨Z897,(R (R Z5477 u56 56) u120 120),Z897,Z897⟩,⟨(R u100 (R u68 Z1848 68) 100),Z6254,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R u117 Z2744 117),Z7246,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3809⟩,⟨⟨Z1129,(R (R Z5694 u56 56) u120 120),Z1129,Z1129⟩,⟨(R (R Z2056 u36 36) u56 56),Z6526,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u57 Z3011 57),Z7475,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4842 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4849 u78 78) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1155,(R (R Z5704 u56 56) u120 120),Z1155,Z1155⟩,⟨Z2083,Z6554,Z2083,Z2083⟩,⟨Z3052,(R Z7486 u111 111),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z345 4),(R Z5148 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1390 u123 123),Z5801,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2347 u111 111),Z6784,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3384⟩,⟨⟨(R Z650 u78 78),Z5319,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1566,Z6002,Z1566,Z1566⟩,⟨Z2498,Z7048,Z2498,Z2498⟩,Z3613⟩,⟨⟨(R (R Z914 u66 66) u84 84),Z5487,(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1859 68) 100),Z6274,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨(R u117 Z2751 117),Z7278,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4869 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),Z5725,(R (R (R Z1232 u72 72) u96 96) u120 120),(R (R (R Z1232 u72 72) u96 96) u120 120)⟩,⟨Z2157,Z6622,Z2157,Z2157⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7615 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),Z5186,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1469,Z5822,Z1469,Z1469⟩,⟨Z2363,(R Z6845 u111 111),Z2363,Z2363⟩,Z3446⟩,⟨⟨Z668,(R (R Z5369 u56 56) u120 120),Z668,Z668⟩,⟨(R u32 Z1609 32),Z6082,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2581,Z7077,Z2581,Z2581⟩,Z3679⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5531,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u117 Z1917 117),Z6342,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,(R Z7340 u111 111),Z2806,Z2806⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z4890 u56 56) u78 78) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1279 121),(R Z5754 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z6713,Z2224,Z2224⟩,⟨Z3237,Z7655,Z3237,Z3237⟩⟩,⟨⟨Z493,Z5249,Z493,Z493⟩,⟨(R u32 Z1502 32),(R (R Z5848 u56 56) u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2403,Z6904,Z2403,Z2403⟩,Z3500⟩,⟨⟨(R u79 Z745 79),Z5397,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6134,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2666,Z7114,Z2666,Z2666⟩,Z3729⟩,⟨⟨(R u53 Z1032 53),(R (R Z5582 u56 56) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1972,Z6418,Z1972,Z1972⟩,⟨(R u57 Z2920 57),Z7423,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4657 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z280 u66 66) u72 72) u78 78),(R (R Z5084 u56 56) u120 120),(R (R (R Z280 u66 66) u72 72) u78 78),(R (R (R Z280 u66 66) u72 72) u78 78)⟩,⟨Z1328,(R (R (R Z5775 u56 56) u106 106) u120 120),Z1328,Z1328⟩,⟨(R u100 Z2285 100),Z6742,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3327,Z7782,Z3327,Z3327⟩⟩,⟨⟨(R u4 Z563 4),Z5283,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1531,(R (R Z5870 u56 56) u120 120),Z1531,Z1531⟩,⟨(R u64 Z2462 64),Z6996,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3568⟩,⟨⟨(R u65 Z849 65),(R (R Z5427 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u36 36),Z6206,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u53 Z2729 53),Z7176,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3782⟩,⟨⟨Z1101,(R (R Z5676 u56 56) u120 120),Z1101,Z1101⟩,⟨(R Z2024 u111 111),Z6493,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2951 57),(R Z7450 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4805 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4855 u56 56) u78 78) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1161,(R Z5711 u106 106),Z1161,Z1161⟩,⟨(R u121 Z2121 121),Z6574,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3071 64),Z7520,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u4 Z352 4),Z5158,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1395 32),Z5805,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2351,(R Z6790 u111 111),Z2351,Z2351⟩,Z3412⟩,⟨⟨Z656,(R (R Z5336 u56 56) u120 120),Z656,Z656⟩,⟨(R u79 Z1591 79),Z6014,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R (R Z2504 u111 111) u128 128),Z7058,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3641⟩,⟨⟨Z922,(R (R Z5495 u56 56) u120 120),Z922,Z922⟩,⟨(R u100 (R u68 Z1864 68) 100),Z6294,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨(R u53 Z2759 53),Z7297,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4875 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1239 57),Z5731,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2162,(R Z6642 u111 111),Z2162,Z2162⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7636,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z440,Z5191,Z440,Z440⟩,⟨Z1473,(R (R Z5828 u56 56) u120 120),Z1473,Z1473⟩,⟨Z2367,(R Z6860 u111 111),Z2367,Z2367⟩,Z3456⟩,⟨⟨Z675,(R Z5374 u106 106),Z675,Z675⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6102,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R Z2607 u122 122),Z7083,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3691⟩,⟨⟨(R u4 Z973 4),(R Z5548 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1937,Z6362,Z1937,Z1937⟩,⟨(R u53 Z2820 53),Z7358,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4897 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1299,(R Z5758 u106 106),Z1299,Z1299⟩,⟨(R (R Z2240 u111 111) u123 123),Z6724,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R (R Z3263 u111 111) u123 123),Z7663,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨(R u79 Z531 79),(R Z5258 u106 106),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1506,Z5852,Z1506,Z1506⟩,⟨Z2409,Z6924,Z2409,Z2409⟩,Z3527⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z5402,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1706,Z6150,Z1706,Z1706⟩,⟨Z2694,Z7124,Z2694,Z2694⟩,Z3737⟩,⟨⟨(R u117 Z1058 117),Z5654,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1976,Z6434,Z1976,Z1976⟩,⟨(R u57 Z2927 57),Z7428,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4754 u78 78)⟩⟩,⟨⟨⟨(R Z302 u15 15),Z5101,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1339 u122 122),(R (R (R Z5783 u56 56) u106 106) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2316,Z6752,Z2316,Z2316⟩,⟨Z3339,(R Z7800 u111 111),Z3339,Z3339⟩⟩,⟨⟨Z605,Z5291,Z605,Z605⟩,⟨(R (R Z1547 u78 78) u96 96),Z5958,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2467,Z7003,Z2467,Z2467⟩,Z3574⟩,⟨⟨Z877,(R (R Z5460 u56 56) u120 120),Z877,Z877⟩,⟨(R u100 Z1797 100),(R Z6222 u111 111),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u53 Z2736 53),(R Z7199 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3791⟩,⟨⟨Z1116,Z5680,Z1116,Z1116⟩,⟨(R Z2028 u111 111),Z6510,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2955 57),Z7457,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4816 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4860 u78 78) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1177,Z5717,Z1177,Z1177⟩,⟨(R u121 Z2128 121),(R Z6589 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z7570,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5168 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1418,Z5810,Z1418,Z1418⟩,⟨Z2355,Z6820,Z2355,Z2355⟩,Z3422⟩,⟨⟨Z660,Z5356,Z660,Z660⟩,⟨(R u79 Z1595 79),Z6034,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7064,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3647⟩,⟨⟨Z940,Z5502,Z940,Z940⟩,⟨(R u53 Z1881 53),Z6310,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2763 53),Z7303,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4880 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u57 Z1254 57),Z5740,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2198,(R Z6662 u111 111),Z2198,Z2198⟩,⟨(R (R Z3205 u122 122) u128 128),(R Z7640 u111 111),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z461,Z5208,Z461,Z461⟩,⟨Z1481,(R (R Z5834 u56 56) u120 120),Z1481,Z1481⟩,⟨Z2382,(R Z6871 u111 111),Z2382,Z2382⟩,Z3471⟩,⟨⟨(R u79 Z732 79),(R Z5381 u106 106),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1617 32),Z6118,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2623,Z7095,Z2623,Z2623⟩,Z3710⟩,⟨⟨(R u4 Z982 4),Z5565,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1949,Z6378,Z1949,Z1949⟩,⟨(R u117 Z2844 117),(R Z7392 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨Z248,(R Z4902 u78 78),Z248,Z248⟩,⟨Z1311,(R Z5762 u106 106),Z1311,Z1311⟩,⟨Z2245,Z6732,Z2245,Z2245⟩,⟨(R u64 (R u32 Z3277 32) 64),Z7689,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5266,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u32 Z1512 32),(R (R Z5858 u56 56) u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2418,Z6935,Z2418,Z2418⟩,Z3533⟩,⟨⟨Z758,(R (R Z5408 u56 56) u120 120),Z758,Z758⟩,⟨(R Z1734 u36 36),Z6162,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u53 Z2721 53),Z7135,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3754⟩,⟨⟨(R u117 Z1067 117),Z5662,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1986,Z6454,Z1986,Z1986⟩,⟨(R u121 Z2940 121),Z7434,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u79 Z322 79),Z5114,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1358,(R Z5788 u106 106),Z1358,Z1358⟩,⟨Z2321,Z6769,Z2321,Z2321⟩,⟨Z3353,(R Z7834 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z5303 u56 56) u120 120),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1553,Z5974,Z1553,Z1553⟩,⟨(R u64 Z2471 64),Z7011,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3581⟩,⟨⟨Z887,(R (R (R Z5469 u56 56) u106 106) u120 120),Z887,Z887⟩,⟨Z1805,Z6242,Z1805,Z1805⟩,⟨(R u117 Z2740 117),Z7230,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3803⟩,⟨⟨Z1125,(R (R Z5689 u56 56) u120 120),Z1125,Z1125⟩,⟨Z2034,Z6517,Z2034,Z2034⟩,⟨(R u57 Z3002 57),Z7468,(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4825 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z4865 u78 78) u106 106),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1182,(R (R Z5721 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2149,Z6606,Z2149,Z2149⟩,⟨(R (R Z3103 u123 123) u128 128),Z7592,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z5176,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5815,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2359,Z6829,Z2359,Z2359⟩,Z3428⟩,⟨⟨Z664,Z5364,Z664,Z664⟩,⟨(R u79 Z1599 79),Z6058,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7071,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3672⟩,⟨⟨Z956,Z5507,Z956,Z956⟩,⟨(R u117 Z1909 117),Z6326,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2787 117),Z7333,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4884 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1271 121),(R (R Z5749 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2213,Z6682,Z2213,Z2213⟩,⟨Z3211,Z7648,Z3211,Z3211⟩⟩,⟨⟨(R (R (R (R Z488 u66 66) u76 76) u78 78) u106 106),Z5220,(R (R (R (R Z488 u66 66) u76 76) u78 78) u106 106),(R (R (R (R Z488 u66 66) u76 76) u78 78) u106 106)⟩,⟨Z1498,Z5842,Z1498,Z1498⟩,⟨(R Z2398 u78 78),Z6893,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3491⟩,⟨⟨(R u79 Z737 79),Z5389,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z6126,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R Z2660 u123 123),Z7109,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3719⟩,⟨⟨(R u4 Z989 4),Z5572,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1965,Z6394,Z1965,Z1965⟩,⟨(R u117 Z2848 117),Z7409,(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z4593⟩⟩,⟨⟨⟨Z254,(R (R Z5069 u56 56) u120 120),Z254,Z254⟩,⟨Z1316,(R Z5767 u106 106),Z1316,Z1316⟩,⟨(R Z2268 u36 36),Z6738,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3317,(R Z7745 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5273 u56 56) u106 106) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1517,(R (R Z5865 u56 56) u120 120),Z1517,Z1517⟩,⟨(R u64 Z2457 64),Z6971,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3540⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u78 78) u96 96),(R (R Z5414 u56 56) u120 120),(R (R (R (R Z810 u72 72) u76 76) u78 78) u96 96),(R (R (R (R Z810 u72 72) u76 76) u78 78) u96 96)⟩,⟨(R u100 Z1750 100),Z6186,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u53 Z2725 53),Z7159,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3775⟩,⟨⟨Z1088,(R (R (R Z5668 u56 56) u106 106) u120 120),Z1088,Z1088⟩,⟨Z2007,Z6474,Z2007,Z2007⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z7441 u111 111),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,(R (R (R Z4795 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z5137,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1372,Z5794,Z1372,Z1372⟩,⟨(R Z2342 u111 111),(R Z6776 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3373⟩,⟨⟨(R u79 Z638 79),Z5311,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1558 32),Z5986,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2476,(R Z7028 u111 111),Z2476,Z2476⟩,Z3593⟩,⟨⟨Z899,Z5479,Z899,Z899⟩,⟨(R u100 (R u68 Z1851 68) 100),Z6258,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R u117 Z2745 117),Z7252,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3823⟩,⟨⟨Z1135,Z5697,Z1135,Z1135⟩,⟨Z2058,Z6538,Z2058,Z2058⟩,⟨(R u57 Z3012 57),(R Z7476 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R (R (R Z4845 u56 56) u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4850 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1157,Z5706,Z1157,Z1157⟩,⟨(R u57 Z2086 57),(R Z6558 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3062,Z7501,Z3062,Z3062⟩⟩,⟨⟨(R u4 Z346 4),(R Z5149 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1391 u123 123),Z5802,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2348,Z6787,Z2348,Z2348⟩,Z3385⟩,⟨⟨Z653,Z5320,Z653,Z653⟩,⟨Z1568,Z6006,Z1568,Z1568⟩,⟨(R (R Z2501 u111 111) u128 128),Z7053,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3620⟩,⟨⟨(R Z915 u66 66),(R (R Z5490 u56 56) u120 120),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u100 (R u68 Z1860 68) 100),Z6278,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R u117 Z2752 117),Z7293,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4872 u56 56) u78 78) u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),(R (R Z5728 u56 56) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z2158,Z6630,Z2158,Z2158⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7633,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5187 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1470,Z5823,Z1470,Z1470⟩,⟨Z2364,Z6852,Z2364,Z2364⟩,Z3451⟩,⟨⟨Z669,Z5370,Z669,Z669⟩,⟨(R u64 (R u32 Z1610 32) 64),Z6086,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨Z2582,Z7078,Z2582,Z2582⟩,Z3684⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5532 u106 106),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,⟨(R u53 Z2817 53),Z7343,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4893 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1280 121),(R Z5755 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6716,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),Z7656,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩,⟨⟨(R Z514 u15 15),Z5250,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1503 32),(R (R Z5849 u56 56) u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2404,Z6909,Z2404,Z2404⟩,Z3501⟩,⟨⟨(R u79 Z748 79),Z5398,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u1 Z1663 1),Z6138,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,(R Z7115 u111 111),Z2668,Z2668⟩,Z3732⟩,⟨⟨(R u53 Z1038 53),(R (R Z5583 u56 56) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1973,Z6422,Z1973,Z1973⟩,⟨(R u57 Z2921 57),Z7424,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4713 u56 56) u120 120)⟩⟩,⟨⟨⟨Z281,Z5087,Z281,Z281⟩,⟨(R Z1336 u122 122),(R Z5777 u106 106),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6743,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3331,(R Z7784 u111 111),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z564 4),Z5284,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1533,(R (R Z5871 u56 56) u120 120),Z1533,Z1533⟩,⟨(R u64 Z2464 64),Z6997,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3569⟩,⟨⟨(R u65 Z851 65),Z5430,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1788 u36 36),Z6210,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u53 Z2731 53),Z7182,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3786⟩,⟨⟨Z1110,Z5677,Z1110,Z1110⟩,⟨(R Z2025 u111 111),Z6495,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2952 57),Z7451,(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R (R Z4809 u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4857 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1163,(R (R (R Z5713 u56 56) u106 106) u120 120),Z1163,Z1163⟩,⟨(R u121 Z2123 121),Z6578,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3072,Z7535,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z5161 u56 56) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1399 32),Z5806,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2352,Z6798,Z2352,Z2352⟩,Z3413⟩,⟨⟨Z657,Z5338,Z657,Z657⟩,⟨Z1592,(R Z6018 u111 111),Z1592,Z1592⟩,⟨(R (R Z2505 u111 111) u128 128),Z7059,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3642⟩,⟨⟨Z928,Z5496,Z928,Z928⟩,⟨(R u53 Z1874 53),Z6298,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),Z7298,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4876 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u57 Z1242 57),(R (R Z5734 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6646,Z2189,Z2189⟩,⟨Z3158,Z7637,Z3158,Z3158⟩⟩,⟨⟨Z447,Z5200,Z447,Z447⟩,⟨Z1475,Z5831,Z1475,Z1475⟩,⟨Z2368,(R Z6866 u111 111),Z2368,Z2368⟩,Z3458⟩,⟨⟨Z676,(R Z5376 u106 106),Z676,Z676⟩,⟨(R u32 Z1614 32),Z6106,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2608 u122 122),Z7087,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3692⟩,⟨⟨(R u4 Z976 4),(R (R Z5555 u56 56) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1939,Z6366,Z1939,Z1939⟩,⟨(R u53 Z2821 53),(R Z7359 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3885⟩⟩,⟨⟨⟨Z225,(R (R (R Z4898 u56 56) u78 78) u120 120),Z225,Z225⟩,⟨Z1302,(R Z5759 u106 106),Z1302,Z1302⟩,⟨(R (R Z2241 u111 111) u123 123),Z6726,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u64 (R u32 Z3268 32) 64),Z7671,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨(R u79 Z532 79),Z5259,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1508,(R (R Z5853 u56 56) u120 120),Z1508,Z1508⟩,⟨Z2412,Z6928,Z2412,Z2412⟩,Z3528⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z5404 u56 56) u120 120),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1712,Z6154,Z1712,Z1712⟩,⟨(R u100 Z2700 100),Z7126,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3738⟩,⟨⟨(R u117 Z1062 117),Z5655,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,(R Z6438 u111 111),Z1977,Z1977⟩,⟨(R u57 Z2928 57),Z7429,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4761 u78 78)⟩⟩,⟨⟨⟨(R Z303 u15 15),Z5108,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1341,(R (R (R Z5784 u56 56) u106 106) u120 120),Z1341,Z1341⟩,⟨Z2318,Z6764,Z2318,Z2318⟩,⟨Z3341,(R Z7805 u111 111),Z3341,Z3341⟩⟩,⟨⟨Z607,(R (R Z5294 u56 56) u120 120),Z607,Z607⟩,⟨(R (R Z1549 u78 78) u96 96),Z5962,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u64 Z2468 64),(R Z7006 u111 111),(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3575⟩,⟨⟨Z879,Z5461,Z879,Z879⟩,⟨(R u100 Z1799 100),Z6226,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u117 Z2737 117),Z7217,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3792⟩,⟨⟨Z1119,(R (R Z5683 u56 56) u120 120),Z1119,Z1119⟩,⟨(R Z2029 u111 111),Z6513,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2956 57),(R Z7458 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4818 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4861 u78 78) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1178,Z5718,Z1178,Z1178⟩,⟨(R Z2131 u106 106),(R Z6590 u111 111),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z7573,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z5171,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1424,(R (R Z5811 u56 56) u120 120),Z1424,Z1424⟩,⟨Z2356,Z6822,Z2356,Z2356⟩,Z3424⟩,⟨⟨Z661,(R (R Z5359 u56 56) u120 120),Z661,Z661⟩,⟨(R u79 Z1596 79),Z6046,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7065 u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3649⟩,⟨⟨Z941,(R (R Z5503 u56 56) u120 120),Z941,Z941⟩,⟨(R u53 Z1885 53),Z6314,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2784 117),(R Z7304 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3873⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),(R Z4881 u78 78),(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨(R u121 Z1265 121),(R (R Z5743 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,Z6666,Z2207,Z2207⟩,⟨(R (R Z3206 u122 122) u128 128),Z7641,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z462,Z5214,Z462,Z462⟩,⟨Z1487,Z5836,Z1487,Z1487⟩,⟨Z2388,(R Z6875 u111 111),Z2388,Z2388⟩,Z3472⟩,⟨⟨(R u79 Z733 79),(R (R Z5386 u56 56) u120 120),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6121,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2634,Z7101,Z2634,Z2634⟩,Z3712⟩,⟨⟨(R u4 Z984 4),(R (R Z5568 u56 56) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1955,Z6382,Z1955,Z1955⟩,⟨(R u117 Z2845 117),Z7398,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4405 u56 56) u120 120)⟩⟩,⟨⟨⟨Z249,(R Z4903 u78 78),Z249,Z249⟩,⟨Z1313,(R (R (R Z5764 u56 56) u106 106) u120 120),Z1313,Z1313⟩,⟨Z2254,Z6733,Z2254,Z2254⟩,⟨(R u64 (R u32 Z3280 32) 64),Z7692,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨(R u4 Z548 4),Z5267,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1514 32),(R (R Z5859 u56 56) u120 120),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2423 u15 15),Z6939,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3534⟩,⟨⟨(R u32 Z772 32),Z5411,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1736 u36 36),Z6170,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u53 Z2722 53),Z7141,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3756⟩,⟨⟨(R u117 Z1069 117),(R Z5663 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,Z6458,Z1995,Z1995⟩,⟨(R u121 Z2942 121),Z7435,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4769 u78 78)⟩⟩,⟨⟨⟨Z323,Z5129,Z323,Z323⟩,⟨Z1363,Z5789,Z1363,Z1363⟩,⟨Z2326,Z6770,Z2326,Z2326⟩,⟨Z3355,(R Z7837 u111 111),Z3355,Z3355⟩⟩,⟨⟨(R Z622 u15 15),(R (R Z5307 u56 56) u120 120),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R u32 Z1554 32),Z5978,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2472,(R Z7013 u111 111),Z2472,Z2472⟩,Z3585⟩,⟨⟨Z888,(R Z5470 u106 106),Z888,Z888⟩,⟨Z1808,Z6246,Z1808,Z1808⟩,⟨(R u117 Z2741 117),(R Z7235 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3806⟩,⟨⟨Z1126,Z5691,Z1126,Z1126⟩,⟨(R Z2052 u36 36),Z6518,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3003 57),(R Z7471 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R (R Z4839 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4866 u78 78) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 Z1184 32),Z5722,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2150,Z6610,Z2150,Z2150⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7593,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),Z5177,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5816,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2360,Z6834,Z2360,Z2360⟩,Z3430⟩,⟨⟨Z665,Z5365,Z665,Z665⟩,⟨(R Z1601 u96 96),Z6070,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7072,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3674⟩,⟨⟨Z958,Z5508,Z958,Z958⟩,⟨(R u117 Z1911 117),Z6330,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2788 117),Z7334,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4885 u56 56) u78 78) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1274 121),Z5751,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2215,(R Z6690 u111 111),Z2215,Z2215⟩,⟨(R u64 Z3217 64),(R Z7649 u111 111),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R (R (R Z490 u66 66) u76 76) u106 106),Z5228,(R (R (R Z490 u66 66) u76 76) u106 106),(R (R (R Z490 u66 66) u76 76) u106 106)⟩,⟨Z1499,(R (R Z5843 u56 56) u120 120),Z1499,Z1499⟩,⟨(R (R Z2399 u78 78) u106 106),Z6895,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3493⟩,⟨⟨(R u79 Z739 79),(R (R Z5393 u56 56) u120 120),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u32 Z1623 32),Z6129,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2661 u123 123),Z7111,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3722⟩,⟨⟨(R u4 Z990 4),(R (R Z5573 u56 56) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1968,Z6406,Z1968,Z1968⟩,⟨(R Z2857 u120 120),Z7412,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z4609⟩⟩,⟨⟨⟨(R (R (R Z275 u66 66) u72 72) u78 78),Z5072,(R (R (R Z275 u66 66) u72 72) u78 78),(R (R (R Z275 u66 66) u72 72) u78 78)⟩,⟨Z1319,(R (R (R Z5770 u56 56) u106 106) u120 120),Z1319,Z1319⟩,⟨(R u100 Z2273 100),Z6739,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3319,(R Z7760 u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z557 4),(R Z5276 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1518,Z5866,Z1518,Z1518⟩,⟨Z2459,Z6975,Z2459,Z2459⟩,Z3543⟩,⟨⟨(R u1 Z814 1),Z5416,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1763 u66 66) u106 106),Z6194,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨(R u53 Z2726 53),(R Z7160 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3776⟩,⟨⟨Z1095,(R Z5669 u106 106),Z1095,Z1095⟩,⟨Z2009,Z6478,Z2009,Z2009⟩,⟨(R u57 Z2947 57),Z7442,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4798 u78 78)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R Z5138 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1373,Z5795,Z1373,Z1373⟩,⟨(R Z2344 u111 111),Z6781,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3375⟩,⟨⟨(R u79 Z639 79),Z5312,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1560 32),Z5990,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2491,Z7038,Z2491,Z2491⟩,Z3594⟩,⟨⟨Z908,Z5480,Z908,Z908⟩,⟨(R u100 (R u68 Z1853 68) 100),Z6262,(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R u117 Z2747 117),Z7253,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3830⟩,⟨⟨Z1146,Z5701,Z1146,Z1146⟩,⟨(R u100 Z2061 100),Z6542,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3013 57),Z7479,(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4846 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24815 ok24815)
