import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s37324 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391803) (lf 7231970434992514236436) (lf 286725)) (node (lf 123705863954585) (lf 963870381587218460) (lf 123705863954585) (lf 123705863954585)) (node (lf 140200551833775) (lf 1144014369366638646) (lf 140200551833775) (lf 140200551833775)) (node (lf 16712016041) (lf 1022408385884373028) (lf 16712016041) (lf 16712016041))) (node (node (lf 11476787339) (lf 3391859) (lf 103364428267546) (lf 11476787339)) (node (lf 8560118009301034123428) (lf 774706002963824670) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698504331) (lf 15301640276) (lf 14698504331) (lf 14698504331)) (node (lf 1941681) (lf 12751495230) (lf 1941681) (lf 1941681))) (node (node (lf 46732801187861) (lf 1135001673023848492) (lf 120957419880486) (lf 46732801187861)) (node (lf 1450033) (lf 102266124582956) (lf 1450033) (lf 1450033)) (node (lf 1108004270019068054) (lf 9298185947122674466894) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577781943) (lf 7010483400919983849484) (lf 16577781943) (lf 16577781943))) (node (node (lf 981886983952621706) (lf 126452763508812) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 136901614297241) (lf 1116994970222805044) (lf 136901614297241) (lf 136901614297241)) (node (lf 138553499295962) (lf 1044959917650018318) (lf 138553499295962) (lf 138553499295962)) (node (lf 3449251) (lf 8117288046444081840142) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3440975) (lf 118757188632596) (lf 1597587)) (node (lf 55528894308389) (lf 14630469660) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530505150531) (lf 126456320278586) (lf 55530505150531) (lf 55530505150531)) (node (lf 2056429) (lf 1130507971215212582) (lf 2056429) (lf 2056429))) (node (node (lf 43433863667727) (lf 3506557) (lf 96767761055776) (lf 43433863667727)) (node (lf 6862972516324592599178) (lf 7896026205547059920926) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714439) (lf 138553095848026) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 14496325720) (lf 2007267) (lf 2007267))) (node (node (lf 118209782161559) (lf 1089588) (lf 8117540271112959230008) (lf 118209782161559)) (node (lf 12550856883) (lf 1144008871808499756) (lf 12550856883) (lf 12550856883)) (node (lf 136903762043033) (lf 1117018059967332436) (lf 136903762043033) (lf 136903762043033)) (node (lf 136904835801273) (lf 6936804511016068513804) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51129505521677) (lf 139646433132551) (lf 51129505521677) (lf 51129505521677)) (node (lf 105016045559963) (lf 139646433067060) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892579) (lf 1022435872601735188) (lf 1892579) (lf 1892579)) (node (lf 3227927) (lf 103363622961166) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1171591) (lf 3227993) (lf 7010591492808599076886) (lf 1171591)) (node (lf 100616656707747) (lf 139646433067036) (lf 100616656707747) (lf 100616656707747)) (node (lf 127007486173379) (lf 1144016568389894202) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315693613) (lf 16845766704) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731789) (lf 95666571690012) (lf 104464342564896) (lf 2214731789)) (node (lf 6936768500368374268044) (lf 123155906297886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704933443) (lf 139654889193596) (lf 5704933443) (lf 5704933443)) (node (lf 8121131109) (lf 7010402336126691033100) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972893717) (lf 1135009369605242938) (lf 7969876249829001691198) (lf 5972893717)) (node (lf 93091568025196665124454420) (lf 7600896323561772761134) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510733439131) (lf 9371981937213971415130) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 107761535320076) (lf 2072701) (lf 2072701))) (node (node (lf 34636831121423) (lf 1117019160351539302) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860077) (lf 1135030259721961524) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 10067140630) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 7969687075554907602964) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253521) (lf 3359079) (lf 7010483408616565243930) (lf 1253521)) (node (lf 3288670245) (lf 1117010363385823260) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 15435874380) (lf 14564270279) (lf 14564270279)) (node (lf 7449731119) (lf 1044959920468590648) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812127763) (lf 125353386082332) (lf 7969822192339821985828) (lf 1812127763)) (node (lf 105015240155307) (lf 9150548917749667250206) (lf 105015240155307) (lf 105015240155307)) (node (lf 102762974726248130400632900) (lf 1135026961187029068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147479) (lf 8117243009348296425484) (lf 8121147479) (lf 8121147479))) (node (node (lf 32437673631771) (lf 15436128358) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015642841255) (lf 8265069182209072152622) (lf 105015642841255) (lf 105015642841255)) (node (lf 51133398229021) (lf 1022421578413490188) (lf 51133398229021) (lf 51133398229021)) (node (lf 140204310388927) (lf 6124994650483552600078) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 105014032031895) (lf 94561490010140) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576082975) (lf 123157516910646) (lf 34638576082975) (lf 34638576082975)) (node (lf 1908841) (lf 16845586458) (lf 1908841) (lf 1908841)) (node (lf 3375413) (lf 7969732111551181389844) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 8560136008302017871892) (lf 77978150488493595035746308)) (node (lf 123156108132496) (lf 1144014369366392860) (lf 123156108132496) (lf 123156108132496)) (node (lf 1144019321196298414) (lf 9371927874227233570870) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 893003) (lf 1022421580024102948) (lf 893003) (lf 893003))) (node (node (lf 7453250302387237781643) (lf 3539315) (lf 8117540254620284813338) (lf 7453250302387237781643)) (node (lf 3959808043) (lf 95668115193886) (lf 3959808043) (lf 3959808043)) (node (lf 12249124504285601153092) (lf 17046683732) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 958547) (lf 1130522266879852612) (lf 958547) (lf 958547))) (node (node (lf 83572884127876) (lf 11678031918) (lf 120958090969136) (lf 83572884127876)) (node (lf 11879702701) (lf 117659287601196) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 9372062995410194464846) (lf 1777753) (lf 1777753)) (node (lf 66528440295513) (lf 8560009903114404757516) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 33537319477275) (lf 139647037456460) (lf 33537319477275) (lf 33537319477275)) (node (lf 1116994424628641944) (lf 688180) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6510321753) (lf 1130491477332590612) (lf 6510321753) (lf 6510321753)) (node (lf 3178761) (lf 7305649321597894688782) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3391829) (lf 6936669408524805292054) (lf 106501)) (node (lf 125905424130211) (lf 16643981340) (lf 125905424130211) (lf 125905424130211)) (node (lf 55531042086981) (lf 927843783054819386) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056431) (lf 1022438072832983078) (lf 2056431) (lf 2056431))) (node (node (lf 113810124955787) (lf 3408255) (lf 8117396142730743578656) (lf 113810124955787)) (node (lf 90671650296583557193433100) (lf 102265185058846) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 131405532684431) (lf 136354475212896) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023651) (lf 1044959922616074328) (lf 2023651) (lf 2023651))) (node (node (lf 6715326495144419672198) (lf 119855827861556) (lf 127555697705016) (lf 6715326495144419672198)) (node (lf 12550824083) (lf 819750793317351470) (lf 12550824083) (lf 12550824083)) (node (lf 1008925627905540248) (lf 9298140915524447191126) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9187586568371679461560) (lf 101164465455116) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 51131384569877) (lf 1026938371845161046) (lf 51131384569877) (lf 51131384569877)) (node (lf 105015911211163) (lf 119852807913524) (lf 105015911211163) (lf 105015911211163)) (node (lf 59930430971941) (lf 15234924564) (lf 59930430971941) (lf 59930430971941)) (node (lf 3391773) (lf 120955809267726) (lf 3391773) (lf 3391773)))) (node (node (node (lf 598033) (lf 3391835) (lf 103364159832086) (lf 598033)) (node (lf 127005338427555) (lf 1117005965339246620) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486430125394151096454) (lf 8412724206189379584058) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941733) (lf 1022424879901212728) (lf 1941733) (lf 1941733))) (node (node (lf 10805715087) (lf 1089564) (lf 8117459193125526880288) (lf 10805715087)) (node (lf 8707709974640019669132) (lf 138549069316126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134467) (lf 1144027563506122828) (lf 14430134467) (lf 14430134467)) (node (lf 8389566549) (lf 5903624713299868942348) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893333) (lf 13825515598) (lf 118760007204926) (lf 10268893333)) (node (lf 34638441930775) (lf 11677564974) (lf 34638441930775) (lf 34638441930775)) (node (lf 1126020867820175514) (lf 9371972933313251541088) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 139104664527037) (lf 118756651761676) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 34636696838159) (lf 1144050653720461432) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570810909) (lf 1135033558256894004) (lf 68723570810909) (lf 68723570810909)) (node (lf 108203214782563297027211302) (lf 1022405086678351898) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440941) (lf 6051252713483388846100) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646745) (lf 3506535) (lf 87971265249306) (lf 1646745)) (node (lf 7046832169) (lf 1026943867054456860) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 13825114190) (lf 15638012101) (lf 15638012101)) (node (lf 1958063) (lf 972880880249536572) (lf 1958063) (lf 1958063))) (node (node (lf 12013707411) (lf 10603446279) (lf 104464611000356) (lf 12013707411)) (node (lf 105015240155279) (lf 9298185920734395400222) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 1144039658134208588) (lf 1761367) (lf 1761367)) (node (lf 8523800631) (lf 6789095450437302304780) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738724379) (lf 16643981319) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925158) (lf 9298140893534214635566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555767837) (lf 1022438071088152588) (lf 53332555767837) (lf 53332555767837)) (node (lf 140204511707326) (lf 82472901722126) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 720663361889681550) (lf 963864884028997660) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 69823216672815) (lf 138550679928886) (lf 69823216672815) (lf 69823216672815)) (node (lf 15638257893) (lf 1022413883174158368) (lf 15638257893) (lf 15638257893)) (node (lf 3506485) (lf 6936723450620822208532) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 104463537258516) (lf 1597573)) (node (lf 11476967587) (lf 102260219002908) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 9372062982216054931510) (lf 13356277955) (lf 13356277955)) (node (lf 909387) (lf 1022435873675477028) (lf 909387) (lf 909387))) (node (node (lf 42334217805837) (lf 3539321) (lf 7010501426313609642016) (lf 42334217805837)) (node (lf 11611234467) (lf 9371729702649489375262) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 126458199326806) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1044942873944719428) (lf 974931) (lf 974931))) (node (node (lf 47832447049751) (lf 963865986695086126) (lf 103366441533496) (lf 47832447049751)) (node (lf 11879686289) (lf 126455380754476) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 1144031961552699476) (lf 66526963769431) (lf 66526963769431)) (node (lf 8120901689) (lf 8117306059743079727116) (lf 8120901689) (lf 8120901689))) (node (node (lf 51129237069845) (lf 1144027564110495822) (lf 51129237069845) (lf 51129237069845)) (node (lf 34638576115755) (lf 15301640244) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709890961569) (lf 828743701940862996) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293449) (lf 8117315068041846112270) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3539285) (lf 6936696430122569564182) (lf 1155205)) (node (lf 1026913085091496068) (lf 5637767196) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125357547602052) (lf 1144016568389828666) (lf 125357547602052) (lf 125357547602052)) (node (lf 1859755) (lf 1022418282294476848) (lf 1859755) (lf 1859755))) (node (node (lf 7600770206283894702214) (lf 3539327) (lf 7969840204539308245024) (lf 7600770206283894702214)) (node (lf 103915728511147) (lf 9150422816960100646942) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101190289) (lf 136354743648356) (lf 15101190289) (lf 15101190289)) (node (lf 2056403) (lf 15571116136) (lf 2056403) (lf 2056403))) (node (node (lf 7896026205551422750854) (lf 12214902838) (lf 7969876248729490063420) (lf 7896026205551422750854)) (node (lf 29140480991253) (lf 6863008546213539004462) (lf 29140480991253) (lf 29140480991253)) (node (lf 1117015867454455960) (lf 9371954913417183887446) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1024123) (lf 8117414146134136815628) (lf 1024123) (lf 1024123))) (node (node (lf 85837127663780156267462668) (lf 1144031962157006934) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150619963546) (lf 139646433132596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076773038304280612) (lf 1022408384944848918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490079) (lf 7969669061156398088212) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1187975) (lf 3539291) (lf 107762206408726) (lf 1187975)) (node (lf 8486285992611741450374) (lf 123151745450012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 9372062984415078187066) (lf 4899528773) (lf 4899528773)) (node (lf 15906676909) (lf 972878682836893752) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456909) (lf 113258757996572) (lf 120957017227296) (lf 11879456909)) (node (lf 26941189316623) (lf 1144001175227039774) (lf 26941189316623) (lf 26941189316623)) (node (lf 981902380672499858) (lf 136347495596108) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852433461) (lf 7231790286609372577804) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805780629) (lf 14362386518) (lf 118760409858116) (lf 10805780629)) (node (lf 93696104730989123407855638) (lf 119858445107246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817045) (lf 9372063007504822370404) (lf 53332555817045) (lf 53332555817045)) (node (lf 1139548161054703804) (lf 6124985643284297842702) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10551816850382935736334) (lf 837756396002066460) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 138551150198956) (lf 837769591886659638) (lf 138551150198956) (lf 138551150198956)) (node (lf 128108608413863) (lf 1022418280818081818) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457327) (lf 7231844334202947633172) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006739467) (lf 3391851) (lf 8117360110635189665818) (lf 1006739467)) (node (lf 12416524455) (lf 1117019159478976540) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 125358150811726) (lf 1663051) (lf 1663051)) (node (lf 17114718415) (lf 1130524465366270012) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161207443) (lf 1035914784774340638) (lf 120957285662756) (lf 14161207443)) (node (lf 131403384938639) (lf 9372080983420424912926) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104419557713788950) (lf 1135020364117213262) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114800375) (lf 7969687071156861091852) (lf 17114800375) (lf 17114800375))) (node (node (lf 102815008776331) (lf 17046683653) (lf 102815008776331) (lf 102815008776331)) (node (lf 9076653868811560468630) (lf 9372062977818008420398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556749) (lf 1022398488803180558) (lf 68725718556749) (lf 68725718556749)) (node (lf 8523817057) (lf 8117261024846317568014) (lf 8523817057) (lf 8523817057))) (node (node (lf 855771350710796430) (lf 426012) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11732696719070832541726) (lf 1144014369366573110) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15638257833) (lf 1022424878290599968) (lf 15638257833) (lf 15638257833)) (node (lf 3424567) (lf 6936804515414115024916) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 107762072190996) (lf 1204363)) (node (lf 12013887651) (lf 622620) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 117660227125306) (lf 14161600707) (lf 14161600707)) (node (lf 614443) (lf 1022418281623388198) (lf 614443) (lf 614443))) (node (node (lf 79174300680324) (lf 3391869) (lf 8117315077937450762272) (lf 79174300680324)) (node (lf 12550791339) (lf 1144001175226843166) (lf 12550791339) (lf 12550791339)) (node (lf 1504262753983447054) (lf 123159932829786) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 679987) (lf 15235334214) (lf 679987) (lf 679987))) (node (node (lf 100615582834835) (lf 1116988374025961518) (lf 104465953177656) (lf 100615582834835)) (node (lf 3959857203) (lf 94563637755948) (lf 3959857203) (lf 3959857203)) (node (lf 123709622509769) (lf 1144034160575987796) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775456441) (lf 8117315066942334484492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143888187405) (lf 126452763508820) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178115550791936065562) (lf 17046683700) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859683) (lf 1022424877485293588) (lf 1859683) (lf 1859683)) (node (lf 3244303) (lf 8117396132835138928654) (lf 3244303) (lf 3244303)))) (node (node (node (lf 122887) (lf 3473751) (lf 87970996813846) (lf 122887)) (node (lf 56628540203047) (lf 125351037075484) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687948871) (lf 9371873833230728282170) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023323630321834) (lf 1022435874480783408) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1187857) (lf 1089543) (lf 7231979448788838760480) (lf 1187857)) (node (lf 130304812916909) (lf 113260301500446) (lf 130304812916909) (lf 130304812916909)) (node (lf 123159128375440) (lf 138553901154406) (lf 123159128375440) (lf 123159128375440)) (node (lf 1728691) (lf 6051171644292049518604) (lf 1728691) (lf 1728691))) (node (node (lf 3825410071) (lf 12483338298) (lf 8117540273311982485564) (lf 3825410071)) (node (lf 33538661720085) (lf 9150404811357684154414) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696388745191309338) (lf 9298194958719975735382) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2072827) (lf 8117423153333391573004) (lf 2072827) (lf 2072827))) (node (node (lf 18144022454287) (lf 1026943869403299936) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064504365) (lf 1026940568519524404) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074085041039229092) (lf 972859989528608790) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244321) (lf 6936669407425293664276) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187973) (lf 3391845) (lf 127553416003606) (lf 1187973)) (node (lf 1384489) (lf 138546787287068) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 14362001484) (lf 7047028805) (lf 7047028805)) (node (lf 7449927759) (lf 1130524465097834552) (lf 7449927759) (lf 7449927759))) (node (node (lf 1450129) (lf 117656804573212) (lf 7010555471708161441828) (lf 1450129)) (node (lf 34637770743823) (lf 1026907583170641950) (lf 34637770743823) (lf 34637770743823)) (node (lf 51133264076821) (lf 1008923970718318668) (lf 51133264076821) (lf 51133264076821)) (node (lf 138555110105316) (lf 81373255860236) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14563942553) (lf 15033475168) (lf 120960775323736) (lf 14563942553)) (node (lf 105015777091751) (lf 136351119769646) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133398294605) (lf 1022405085738827788) (lf 51133398294605) (lf 51133398294605)) (node (lf 2089087) (lf 8117234003248553295886) (lf 2089087) (lf 2089087))) (node (node (lf 88521357582479) (lf 963857187447488540) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564735) (lf 113261912113206) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394278) (lf 972862188551864346) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244337) (lf 8560009907512451268628) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10403029131) (lf 3539307) (lf 8117396139432208695322) (lf 10403029131)) (node (lf 15637749925) (lf 1144050653250650140) (lf 15637749925) (lf 15637749925)) (node (lf 13893198019) (lf 139651802185806) (lf 13893198019) (lf 13893198019)) (node (lf 16040927409) (lf 1044959920737026108) (lf 16040927409) (lf 16040927409))) (node (node (lf 1220629) (lf 11543830572) (lf 8560118003799113007142) (lf 1220629)) (node (lf 8781442908838841073806) (lf 981879282806980652) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441649815) (lf 9371909873022863589454) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 6051252709085342334988) (lf 17114783975) (lf 17114783975))) (node (node (lf 120409073868939) (lf 113258623778892) (lf 120409073868939) (lf 120409073868939)) (node (lf 66524279136309) (lf 1144014369366392884) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218715) (lf 1022420479036063758) (lf 139103322218715) (lf 139103322218715)) (node (lf 211114555015264) (lf 6493974567954688507918) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 10625473221738958618640) (lf 139646432870428) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105015911243935) (lf 963870381587464246) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638241449) (lf 1022438072430329888) (lf 15638241449) (lf 15638241449)) (node (lf 3227961) (lf 8117396136133673811988) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 155659) (lf 3440955) (lf 7969840197942238478356) (lf 155659)) (node (lf 123705863954577) (lf 1026920777309929500) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200551833759) (lf 8265105215404137693238) (lf 140200551833759) (lf 140200551833759)) (node (lf 9150634525732254580904) (lf 1022413883442593828) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624270987) (lf 3424627) (lf 8117423161029972967450) (lf 13624270987)) (node (lf 1400875) (lf 9150359766565317345310) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 15435874388) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1908913) (lf 15235268670) (lf 1908913) (lf 1908913))) (node (node (lf 83418980732527781374738436) (lf 1144008872278605868) (lf 8117396151526836600880) (lf 83418980732527781374738436)) (node (lf 1369121227842846736) (lf 11543347244) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9076770979996205891734) (lf 9371972923417646891086) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577650871) (lf 7969714092754625363980) (lf 16577650871) (lf 16577650871))) (node (node (lf 981886983751221386) (lf 136348368306252) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 101717040758936) (lf 1144016568389681204) (lf 101717040758936) (lf 101717040758936)) (node (lf 16913244378) (lf 1022399588717477908) (lf 16913244378) (lf 16913244378)) (node (lf 3482023) (lf 87970459942926) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 3457359) (lf 8560262109091584475156) (lf 1597603)) (node (lf 55528894341157) (lf 15033171996) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 136351925076026) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941707) (lf 1022424878693253158) (lf 1941707) (lf 1941707))) (node (node (lf 81604190059559036492267526) (lf 3539325) (lf 6936804522011184791584) (lf 81604190059559036492267526)) (node (lf 1417261) (lf 9150404802561591132190) (lf 1417261) (lf 1417261)) (node (lf 13893165199) (lf 139652607492186) (lf 13893165199) (lf 13893165199)) (node (lf 2007251) (lf 15235481688) (lf 2007251) (lf 2007251))) (node (node (lf 118208171532435) (lf 1105972) (lf 118759604551736) (lf 118208171532435)) (node (lf 12282388643) (lf 9150548925446248644652) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930377) (lf 1144039658134208596) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531563521933528) (lf 7010591487311040937996) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 51131384602653) (lf 139647037456468) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916399648939) (lf 963883575726948404) (lf 103916399648939) (lf 103916399648939)) (node (lf 1859779) (lf 990873288526495764) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 8117423154432903200782) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1237127) (lf 3277145) (lf 7969822184643240591382) (lf 1237127)) (node (lf 100617059377319) (lf 113255335444508) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044291) (lf 8265105217603160948794) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389501005) (lf 846777891659677752) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473613) (lf 8925904924) (lf 8560145022098342395936) (lf 3288473613)) (node (lf 8707709976289488486564) (lf 125354929586206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933395) (lf 981897974504865868) (lf 5704933395) (lf 5704933395)) (node (lf 8121131093) (lf 8117206980551277395980) (lf 8121131093) (lf 8121131093))) (node (node (lf 3825475609) (lf 1135009369739460666) (lf 8117450202418946539582) (lf 3825475609)) (node (lf 93091568025198314593222676) (lf 837765193840148526) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510733373595) (lf 9372063002007264231514) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389500989) (lf 8117459182130410602508) (lf 8389500989) (lf 8389500989))) (node (node (lf 17044242358287) (lf 1135033558861054054) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860061) (lf 1144037459110920244) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731273252903) (lf 15234940950) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227943) (lf 8117261028144852451348) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384593) (lf 3408231) (lf 7305631313796454940698) (lf 1384593)) (node (lf 3825541157) (lf 1144031961552699420) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 16643981388) (lf 15638012103) (lf 15638012103)) (node (lf 1958119) (lf 1022421581634715708) (lf 1958119) (lf 1958119))) (node (node (lf 5570224147) (lf 126452897726492) (lf 7010609514903689986084) (lf 5570224147)) (node (lf 97318524510351) (lf 9298122870339612098590) (lf 97318524510351) (lf 97318524510351)) (node (lf 102762974726248130400632852) (lf 1144034160575987788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 82472767504396) (lf 8121147447) (lf 8121147447))) (node (node (lf 50029859676187) (lf 15436144742) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015642841239) (lf 9298086850338686091310) (lf 105015642841239) (lf 105015642841239)) (node (lf 68725718605853) (lf 1022424876948422668) (lf 68725718605853) (lf 68725718605853)) (node (lf 140204511772910) (lf 6936651389728249266190) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 105014032031887) (lf 837764092583575580) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705583) (lf 125356540198966) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500755045) (lf 1044959918455324698) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391797) (lf 90169885884436) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3162431) (lf 7231979442191768993812) (lf 1138821)) (node (lf 1008894837821472912) (lf 12482723868) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1144019321196298398) (lf 9371972910223507357750) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 892971) (lf 1022424878559035428) (lf 892971) (lf 892971))) (node (node (lf 1155085) (lf 3252619) (lf 118757591285786) (lf 1155085)) (node (lf 3959775267) (lf 783713201681711134) (lf 3959775267) (lf 3959775267)) (node (lf 12249124504285601153036) (lf 119861129461846) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 958515) (lf 1130524465903140932) (lf 958515) (lf 958515))) (node (node (lf 10000416900) (lf 11678048302) (lf 7010609525898806263864) (lf 10000416900)) (node (lf 11879702697) (lf 119858310889516) (lf 11879702697) (lf 11879702697)) (node (lf 53332287348821) (lf 981902372551442516) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440164409) (lf 6789140486433576091660) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 51129505521691) (lf 1008919575289135182) (lf 51129505521691) (lf 51129505521691)) (node (lf 1116994424628641944) (lf 14362001460) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6510321697) (lf 1022407285298987028) (lf 6510321697) (lf 6510321697)) (node (lf 3211529) (lf 8560027918612425900046) (lf 3211529) (lf 3211529)))) (node (node (node (lf 172037) (lf 3424597) (lf 7010456384819777716246) (lf 172037)) (node (lf 125905692598437) (lf 16912449564) (lf 125905692598437) (lf 125905692598437)) (node (lf 109964384813188) (lf 102260219150394) (lf 109964384813188) (lf 109964384813188)) (node (lf 1958091) (lf 1130524463889874982) (lf 1958091) (lf 1958091))) (node (node (lf 113811198697611) (lf 3441023) (lf 101165807632416) (lf 113811198697611)) (node (lf 90673421238059478307651620) (lf 837756397747126302) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071970524325265550) (lf 138553498501216) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023635) (lf 14764761180) (lf 2023635) (lf 2023635))) (node (node (lf 7895918115861830975622) (lf 123154228576308) (lf 8117423179721670639676) (lf 7895918115861830975622)) (node (lf 837769598262853778) (lf 11677368366) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1117015867454570648) (lf 9371927891819419615318) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531562716496056) (lf 7010609501709550452748) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 51131384569869) (lf 1035945571099918422) (lf 51131384569869) (lf 51131384569869)) (node (lf 102816351084699) (lf 123151745450036) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731139018789) (lf 1044959918052671508) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490077) (lf 127552879132686) (lf 3490077) (lf 3490077)))) (node (node (node (lf 598057) (lf 3440987) (lf 7231979443291280621590) (lf 598057)) (node (lf 127005875298467) (lf 1144027563506122780) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466154191170060422) (lf 9150611983537613340730) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2072813) (lf 1022425979412856888) (lf 2072813) (lf 2072813))) (node (node (lf 11879456911) (lf 229383) (lf 108862389141536) (lf 11879456911)) (node (lf 8707709976289488437388) (lf 139648580960286) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 117653516222540) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 6789068428839538032652) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780631) (lf 1089620) (lf 120959030493246) (lf 10805780631)) (node (lf 31339772698647) (lf 113261375242286) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224362949183415074970) (lf 9371981940512506298464) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 139104664395965) (lf 120955675049996) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10551816850933027127318) (lf 1144052852743716988) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 68723570745373) (lf 1144040757645852724) (lf 68723570745373) (lf 68723570745373)) (node (lf 131407277777095) (lf 1022407285701640218) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457325) (lf 6789122476433113088020) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646761) (lf 3539303) (lf 8560009910810986151962) (lf 1646761)) (node (lf 7046897705) (lf 1144037459110920220) (lf 7046897705) (lf 7046897705)) (node (lf 1777865) (lf 117661569302606) (lf 1777865) (lf 1777865)) (node (lf 17114718439) (lf 1022435875286089788) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 10604306462) (lf 8117450188125295378468) (lf 14161191059)) (node (lf 131404458762415) (lf 9371972897029367824414) (lf 131404458762415) (lf 131404458762415)) (node (lf 48934106488855) (lf 1144040757645852748) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 6936669403027247153164) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738740763) (lf 16644104312) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925142) (lf 9371927869829187059758) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057741) (lf 9396051980) (lf 68725987057741) (lf 68725987057741)) (node (lf 1148555360443678910) (lf 5903651735997144842254) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 855771900802187414) (lf 1116987273641295900) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 69823216672799) (lf 139650191573046) (lf 69823216672799) (lf 69823216672799)) (node (lf 136904835916005) (lf 1022418281220735008) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522869) (lf 7010510426915794632724) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 8560145015501272629268) (lf 1138823)) (node (lf 12013838499) (lf 963872580610506780) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 12482871354) (lf 13624713411) (lf 13624713411)) (node (lf 909355) (lf 1130524463755657252) (lf 909355) (lf 909355))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 8117306070738196004896) (lf 80999653353768227677749252)) (node (lf 12550774955) (lf 10603626526) (lf 12550774955) (lf 12550774955)) (node (lf 43435743043599) (lf 136353804124246) (lf 43435743043599) (lf 43435743043599)) (node (lf 974899) (lf 1022435875957178438) (lf 974899) (lf 974899))) (node (node (lf 84022336846697872777953286) (lf 981880385204600878) (lf 8560136028093227171896) (lf 84022336846697872777953286)) (node (lf 797232803100295312) (lf 136350985551916) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 66526963769429) (lf 1008926169741606996) (lf 66526963769429) (lf 66526963769429)) (node (lf 66527500640313) (lf 90169349013516) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537051025421) (lf 119855693643860) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665770) (lf 15435874356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101304993) (lf 1022418280415428628) (lf 15101304993) (lf 15101304993)) (node (lf 3195149) (lf 7969786151448175050766) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1220741) (lf 3359063) (lf 7010483406417541988374) (lf 1220741)) (node (lf 1026915284114751620) (lf 117653516156956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125357748953220) (lf 927843783457488954) (lf 125357748953220) (lf 125357748953220)) (node (lf 2056395) (lf 1022420481317765168) (lf 2056395) (lf 2056395))) (node (node (lf 7600842263877932630150) (lf 3178881) (lf 8117414157129253093408) (lf 7600842263877932630150)) (node (lf 103915460059277) (lf 9297996769550045495326) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695889) (lf 138553766936676) (lf 1695889) (lf 1695889)) (node (lf 2056371) (lf 5460875833932270125068) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 1116992772072472630) (lf 8117450201319434911804) (lf 1253401)) (node (lf 33538930286629) (lf 100067235512366) (lf 33538930286629) (lf 33538930286629)) (node (lf 1794139) (lf 9150611998930776129622) (lf 1794139) (lf 1794139)) (node (lf 1040507) (lf 103363488743436) (lf 1040507) (lf 1040507))) (node (node (lf 85837127663781805736230924) (lf 1135026961791287386) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224218816401005428890) (lf 1008923970718318644) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076771388835266596) (lf 1022420479572934678) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522847) (lf 82473304375316) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1253511) (lf 3318163) (lf 8117540252421261557782) (lf 1253511)) (node (lf 8486322021408760414342) (lf 125351037141020) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286983) (lf 9372080998813587701818) (lf 5973286983) (lf 5973286983)) (node (lf 16980484269) (lf 990893079735795768) (lf 16980484269) (lf 16980484269))) (node (node (lf 1187981) (lf 8926167068) (lf 127554087092256) (lf 1187981)) (node (lf 34637904994319) (lf 9298086841542593069086) (lf 34637904994319) (lf 34637904994319)) (node (lf 48933972369429) (lf 138546787287116) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980582645) (lf 7305577262904345001996) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416393365) (lf 14362402902) (lf 8560262135479863541828) (lf 12416393365)) (node (lf 93696104730988573316399126) (lf 123156980039726) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332555817037) (lf 124807187226684) (lf 53332555817037) (lf 53332555817037)) (node (lf 1139548161054572732) (lf 6493920524759159963662) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88521357615255) (lf 10603446300) (lf 88521357615255) (lf 88521357615255)) (node (lf 16912982202) (lf 9150422830154240180278) (lf 16912982202) (lf 16912982202)) (node (lf 131407143297191) (lf 1022420479841370138) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506479) (lf 7969714097152671875092) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1812045835) (lf 3441003) (lf 6936804518712649908250) (lf 1812045835)) (node (lf 15637749927) (lf 1135033558256893980) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 126457662455886) (lf 5302231115) (lf 5302231115)) (node (lf 17114718383) (lf 12617277500) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013756563) (lf 1116979578067157022) (lf 8117360117232259432486) (lf 12013756563)) (node (lf 131404458745999) (lf 95669054717996) (lf 131404458745999) (lf 131404458745999)) (node (lf 103367511405016791359471638) (lf 1144027563506171982) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130791) (lf 8117261023746805940236) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407194820747) (lf 17046741118) (lf 120407194820747) (lf 120407194820747)) (node (lf 1515577) (lf 12214255668) (lf 1515577) (lf 1515577)) (node (lf 51132995575837) (lf 1022399588314824718) (lf 51132995575837) (lf 51132995575837)) (node (lf 8389599329) (lf 84671925010446) (lf 8389599329) (lf 8389599329))) (node (node (lf 1318945) (lf 5637570588) (lf 1318945) (lf 1318945)) (node (lf 105015911309487) (lf 9150512902146787754038) (lf 105015911309487) (lf 105015911309487)) (node (lf 136904835915977) (lf 1130511269347491872) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473719) (lf 7010591491709087449108) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335435) (lf 3539277) (lf 8560172037099036901396) (lf 1335435)) (node (lf 8338730055520019054755) (lf 13825064988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 119859250413626) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176133264657432618) (lf 1022420480646676518) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 94567463469188) (lf 3416479) (lf 91270202834976) (lf 94567463469188)) (node (lf 11745452171) (lf 6863008537417445982238) (lf 11745452171) (lf 11745452171)) (node (lf 12322920480632667160590) (lf 125358956118106) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 111830139851395718072385586) (lf 16845946950) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118207768879251) (lf 1135002772669693998) (lf 7969876246530466807864) (lf 118207768879251)) (node (lf 3557187603) (lf 9371873825534146887724) (lf 3557187603) (lf 3557187603)) (node (lf 136904298930391) (lf 1035951066443415636) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641238745) (lf 6936768482219049484300) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537319477269) (lf 136348368306260) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124557991190806554) (lf 5637767220) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827491) (lf 1130511268542185492) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 101164599672846) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3490135) (lf 7305658333195195957270) (lf 188423)) (node (lf 88858040197222780681601030) (lf 126450682920988) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118211393167559) (lf 963872580610719802) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 1022438073504071728) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 86870478536732) (lf 7305766425083811184672) (lf 1140973581)) (node (lf 130304007577741) (lf 10603888670) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 139653412798566) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 6124958620587021942796) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972893719) (lf 12483354682) (lf 118759872987196) (lf 5972893719)) (node (lf 93091568025198314593337380) (lf 9297978763947629002798) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584816600607743361050) (lf 9372062999808240975958) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089211) (lf 104463000387596) (lf 2089211) (lf 2089211))) (node (node (lf 34636831121435) (lf 1035951068658057312) (lf 34636831121435) (lf 34636831121435)) (node (lf 33539064504349) (lf 1117012562409111604) (lf 33539064504349) (lf 33539064504349)) (node (lf 8707908163813707907236) (lf 1022435872735952918) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277089) (lf 7010456383720266088468) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253509) (lf 3424613) (lf 6493974574551758274586) (lf 1253509)) (node (lf 2751782949) (lf 139646433132572) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 14630469708) (lf 7047159881) (lf 7047159881)) (node (lf 7449927727) (lf 12348842040) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 119855693643804) (lf 6936804524210208047140) (lf 1543675923)) (node (lf 34637770711055) (lf 1116979577060229150) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972254741) (lf 1117010363385823308) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 8559955859918876213260) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 15033491552) (lf 127557845188696) (lf 14564139161)) (node (lf 105015777091735) (lf 138550143057966) (lf 105015777091735) (lf 105015777091735)) (node (lf 68725718605909) (lf 1022407284762116108) (lf 68725718605909) (lf 68725718605909)) (node (lf 8523800687) (lf 81373390077966) (lf 8523800687) (lf 8523800687))) (node (node (lf 105014166282391) (lf 1035914782559158300) (lf 105014166282391) (lf 105014166282391)) (node (lf 34638576148527) (lf 12214501430) (lf 34638576148527) (lf 34638576148527)) (node (lf 8781695141208057757862) (lf 1022435873004388378) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260721) (lf 6936714443421567451156) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11476770955) (lf 3285391) (lf 101165404979226) (lf 11476770955)) (node (lf 12416589993) (lf 1144052852273938460) (lf 12416589993) (lf 12416589993)) (node (lf 14698537163) (lf 14362001492) (lf 14698537163) (lf 14698537163)) (node (lf 1958065) (lf 1130531062436134972) (lf 1958065) (lf 1958065))) (node (node (lf 29139004465171) (lf 94566926090284) (lf 8117423167627042734118) (lf 29139004465171)) (node (lf 8781505959783715651726) (lf 1144008871808237612) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804250415255) (lf 9371927887421373104206) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 6493974566855176880140) (lf 17114783959) (lf 17114783959))) (node (node (lf 837756402512576650) (lf 8926167116) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11511308765289750265880) (lf 12482723892) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 138553499295962) (lf 972855591482097678) (lf 138553499295962) (lf 138553499295962)) (node (lf 3162371) (lf 6936696425724523053070) (lf 3162371) (lf 3162371))) (node (node (lf 87046200935750735069642768) (lf 12214255644) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 140200551866543) (lf 1008906378532257846) (lf 140200551866543) (lf 140200551866543)) (node (lf 136904835899593) (lf 1130524463487221792) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277113) (lf 101165002326036) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 286731) (lf 3473723) (lf 8117414150532183326740) (lf 286731)) (node (lf 88521290481808) (lf 1035927976698888220) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551768223) (lf 8486466144289054965814) (lf 140200551768223) (lf 140200551768223)) (node (lf 909421) (lf 1022418281489170468) (lf 909421) (lf 909421))) (node (node (lf 11476885643) (lf 3473779) (lf 104463939911706) (lf 11476885643)) (node (lf 3154485291) (lf 6715398556030482104350) (lf 3154485291) (lf 3154485291)) (node (lf 51132458688581) (lf 16643981396) (lf 51132458688581) (lf 51132458688581)) (node (lf 130857723297968) (lf 1022425980218163268) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 83418980840614172431630340) (lf 819750798753185838) (lf 8117414165925346115632) (lf 83418980840614172431630340)) (node (lf 1369121227708629008) (lf 113261241024556) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1108004270018969750) (lf 9298194954321929224270) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2039929) (lf 8117288045344570212364) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236565) (lf 138547391594572) (lf 18143888236565) (lf 18143888236565)) (node (lf 136351858475176) (lf 622644) (lf 136351858475176) (lf 136351858475176)) (node (lf 16913268957) (lf 1022401787740766228) (lf 16913268957) (lf 16913268957)) (node (lf 3514795) (lf 6125057700878335901710) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 120956211920916) (lf 7158066364012550996100)) (node (lf 88255274414894044227608580) (lf 15301640220) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55530505183301) (lf 138550948364346) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941675) (lf 1022425978204897318) (lf 1941675) (lf 1941675))) (node (node (lf 96217938927759) (lf 3359103) (lf 7010591498306157215776) (lf 96217938927759)) (node (lf 26941055082509) (lf 9297978755151535980574) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714383) (lf 125359358771296) (lf 16040714383) (lf 16040714383)) (node (lf 2007219) (lf 14496522328) (lf 2007219) (lf 2007219))) (node (node (lf 118209782145171) (lf 117656670355508) (lf 120958627840056) (lf 118209782145171)) (node (lf 12282388627) (lf 9298167914032467279916) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930329) (lf 1144040757645852756) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121531563521933496) (lf 7969822179145682452492) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33537050976269) (lf 981902375437156438) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399648923) (lf 1144027563506122804) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859747) (lf 1022438071625023508) (lf 1859747) (lf 1859747)) (node (lf 3293463) (lf 104463134605326) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1368199) (lf 3293529) (lf 101165136543766) (lf 1368199)) (node (lf 127005875314855) (lf 981897974504865820) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023109831) (lf 9371909862027747311674) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389500973) (lf 1022420481854636088) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288604689) (lf 9060122652) (lf 8117450185926272122912) (lf 3288604689)) (node (lf 8707655931444491223180) (lf 126454441230366) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 1117005965339246668) (lf 6107619411) (lf 6107619411)) (node (lf 8121131061) (lf 78074720927756) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972959257) (lf 1089612) (lf 107764890763326) (lf 5972959257)) (node (lf 1499191) (lf 9150422825756193669166) (lf 1499191) (lf 1499191)) (node (lf 1126020867820241098) (lf 9372081016405773746266) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8389369917) (lf 108861046964236) (lf 8389369917) (lf 8389369917))) (node (node (lf 34636696870935) (lf 1135033558995271782) (lf 34636696870935) (lf 34636696870935)) (node (lf 33538661785629) (lf 1135032458745249844) (lf 33538661785629) (lf 33538661785629)) (node (lf 108203214782563847118798918) (lf 16845553686) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260711) (lf 84672327663636) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1646737) (lf 3424615) (lf 7969714100451206758426) (lf 1646737)) (node (lf 7046766629) (lf 1135026961187029020) (lf 7046766629) (lf 7046766629)) (node (lf 1646789) (lf 16912449612) (lf 1646789) (lf 1646789)) (node (lf 2089199) (lf 1022425979681292348) (lf 2089199) (lf 2089199))) (node (node (lf 10134659219) (lf 139646903238684) (lf 103365099356196) (lf 10134659219)) (node (lf 105015240155303) (lf 9371927861033094037534) (lf 105015240155303) (lf 105015240155303)) (node (lf 102762974726246480931749908) (lf 1135030259721961548) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800679) (lf 5903651734897633214476) (lf 8523800679) (lf 8523800679))) (node (node (lf 32437539397651) (lf 16643981317) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015642742935) (lf 9150548926545760272430) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332555767885) (lf 1130511268005314572) (lf 53332555767885) (lf 53332555767885)) (node (lf 1148555360443678910) (lf 7010438366023221690382) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 105014031999119) (lf 11543085084) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705567) (lf 126456051843126) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731273498697) (lf 1022407286104293408) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424565) (lf 6494001592850987663380) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 7969849205141493235732) (lf 1204357)) (node (lf 123156108083344) (lf 102259682131996) (lf 123156108083344) (lf 123156108083344)) (node (lf 1144019321196232862) (lf 9298194941127789690934) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 909411) (lf 1130511269615927332) (lf 909411) (lf 909411))) (node (node (lf 42333143932939) (lf 3424633) (lf 120956614574106) (lf 42333143932939)) (node (lf 3959775243) (lf 783713202218582046) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939107644646129676) (lf 123159664394326) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007735) (lf 15235317828) (lf 1007735) (lf 1007735))) (node (node (lf 10201768068) (lf 95666437718062) (lf 7231970454783723536440) (lf 10201768068)) (node (lf 11879702673) (lf 123156845821996) (lf 11879702673) (lf 11879702673)) (node (lf 66526426882133) (lf 1026938369496236116) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121032793) (lf 6936714439023520940044) (lf 8121032793) (lf 8121032793))) (node (node (lf 15944730714125) (lf 1035941172919189582) (lf 15944730714125) (lf 15944730714125)) (node (lf 136351858360472) (lf 14630469684) (lf 136351858360472) (lf 136351858360472)) (node (lf 6510288929) (lf 1022408384810631188) (lf 6510288929) (lf 6510288929)) (node (lf 3227913) (lf 6789149494732342476814) (lf 3227913) (lf 3227913)))) (node (node (node (lf 303109) (lf 3473749) (lf 8117261029244364079126) (lf 303109)) (node (lf 774711505958748292) (lf 17046683676) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1026930679425286276) (lf 1008908577555447866) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958059) (lf 16845684774) (lf 1958059) (lf 1958059))) (node (node (lf 113811198828687) (lf 3473791) (lf 7010609512704666730528) (lf 113811198828687)) (node (lf 90673421238057828838834188) (lf 7896044219945569435678) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695945) (lf 139653010145376) (lf 1695945) (lf 1695945)) (node (lf 2023603) (lf 15235514460) (lf 2023603) (lf 2023603))) (node (node (lf 7896026202252887867526) (lf 125353251864628) (lf 104466221613116) (lf 7896026202252887867526)) (node (lf 33538661834789) (lf 1116988373152989230) (lf 33538661834789) (lf 33538661834789)) (node (lf 1117012018962432152) (lf 8412724221582542372950) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121530463204868280) (lf 7231970430594467725324) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 85837127663781805736280084) (lf 1117010364392734806) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150620029098) (lf 125351037141044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 59930162274341) (lf 1022401787874983958) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522845) (lf 5903633724897170210836) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760605869320014184452) (lf 3473755) (lf 8117423158830949711894) (lf 79791760605869320014184452)) (node (lf 127005875364007) (lf 117653516222492) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489772093574) (lf 9371972912422530613306) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941677) (lf 972878681226281016) (lf 1941677) (lf 1941677))) (node (node (lf 1187983) (lf 1105948) (lf 8117540257918819696672) (lf 1187983)) (node (lf 1433647) (lf 981871586225782814) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 119852807913548) (lf 14698569923) (lf 14698569923)) (node (lf 7852564565) (lf 6936642381429482881036) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393367) (lf 688135) (lf 8560280146579838173246) (lf 12416393367)) (node (lf 34638307581975) (lf 11677630510) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020317460381850) (lf 9150621013826612281444) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 139104127525053) (lf 5682263785514463297550) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10551816850933027127310) (lf 1144052852877934716) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 139100906021037) (lf 1144050653250650164) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407277777063) (lf 1022408385213284378) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522861) (lf 6936696429023057936404) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7379454317793767374980) (lf 3309929) (lf 8117306067439661121562) (lf 7379454317793767374980)) (node (lf 11342766245) (lf 1035953265466703900) (lf 11342766245) (lf 11342766245)) (node (lf 1908937) (lf 119860592590926) (lf 1908937) (lf 1908937)) (node (lf 16040911055) (lf 990895278759051324) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 927828393717252126) (lf 8560172045895129923620) (lf 10403111059)) (node (lf 105015105904783) (lf 9298275992726942973982) (lf 105015105904783) (lf 105015105904783)) (node (lf 47834326425623) (lf 963883575726997582) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 7010456379322219577356) (lf 7986798647) (lf 7986798647))) (node (node (lf 102815008776339) (lf 16912523388) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076626847213796245654) (lf 9298167915131978907694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332555702301) (lf 15234859020) (lf 53332555702301) (lf 53332555702301)) (node (lf 8523849849) (lf 7010456380421731205134) (lf 8523849849) (lf 8523849849))) (node (node (lf 855771900802187406) (lf 11677319196) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 69823216607263) (lf 1008906378532192310) (lf 69823216607263) (lf 69823216607263)) (node (lf 16712016103) (lf 1022420480244023328) (lf 16712016103) (lf 16712016103)) (node (lf 3359031) (lf 6936768486617095995412) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 7969876226739257507860) (lf 1204359)) (node (lf 11476983971) (lf 1116994970222805020) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 113262180548666) (lf 14161584323) (lf 14161584323)) (node (lf 811083) (lf 15235055652) (lf 811083) (lf 811083))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 6936723457217891975200) (lf 81000833945388945089052676)) (node (lf 11611234443) (lf 1026907583170379806) (lf 11611234443) (lf 11611234443)) (node (lf 1504262753983479878) (lf 138552827412566) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 811091) (lf 1022438074980466758) (lf 811091) (lf 811091))) (node (node (lf 84023517438318590189256710) (lf 1008901982968873006) (lf 7231979461982978293816) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 138550008840236) (lf 1466419) (lf 1466419)) (node (lf 103972048137830297584074776) (lf 1026940568519524436) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 113643491687329514818043960) (lf 6936723446222775697420) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51129237069837) (lf 123154228576340) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124558541550665754) (lf 16643981364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272225) (lf 1022420479438716948) (lf 15101272225) (lf 15101272225)) (node (lf 3162383) (lf 8117360104038119899150) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1351813) (lf 3408215) (lf 7969714098252183502870) (lf 1351813)) (node (lf 1026915284316102788) (lf 119852807847964) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1630279) (lf 8412643141396086767674) (lf 1630279) (lf 1630279)) (node (lf 2056363) (lf 1022424879364341808) (lf 2056363) (lf 2056363))) (node (node (lf 7600842271574581174406) (lf 3309953) (lf 103364830920736) (lf 7600842271574581174406)) (node (lf 103915728511141) (lf 9371783745845017919518) (lf 103915728511141) (lf 103915728511141)) (node (lf 1843401) (lf 139653278580836) (lf 1843401) (lf 1843401)) (node (lf 1859795) (lf 5682236762817187397644) (lf 1859795) (lf 1859795))) (node (node (lf 1677910037) (lf 1135007170716205110) (lf 107764756545596) (lf 1677910037)) (node (lf 33538930286613) (lf 819750794793762862) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696388745191374922) (lf 9371972927815693402198) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1007707) (lf 8560136003903971360780) (lf 1007707) (lf 1007707))) (node (node (lf 1302559) (lf 1144034161046044762) (lf 1302559) (lf 1302559)) (node (lf 9224227823600260169882) (lf 1117010363385823284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134705812644005) (lf 1022424877619511318) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178785) (lf 5903651739295679725588) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384583) (lf 3514795) (lf 118757322850326) (lf 1384583)) (node (lf 8486322024707362447494) (lf 126450682986524) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047028807) (lf 13825065036) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 1022438074040942648) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 5637373959) (lf 6789149506826970382372) (lf 11879587985)) (node (lf 34637770743847) (lf 963857187447930910) (lf 34637770743847) (lf 34637770743847)) (node (lf 46734814781461) (lf 139646433132620) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114405) (lf 7969660049559096819724) (lf 16712114405) (lf 16712114405))) (node (node (lf 14563877013) (lf 14630821978) (lf 120959433146436) (lf 14563877013)) (node (lf 105015777091763) (lf 125356003328046) (lf 105015777091763) (lf 105015777091763)) (node (lf 68725987057755) (lf 1022398488668962828) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548160517701820) (lf 6936642382528994508814) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88521357615247) (lf 927828389891653660) (lf 88521357615247) (lf 88521357615247)) (node (lf 138551150198956) (lf 9371783759039157452854) (lf 138551150198956) (lf 138551150198956)) (node (lf 135805189808295) (lf 1022421579353014298) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178801) (lf 8117288049742616723476) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1812062219) (lf 3457387) (lf 7010591495007622332442) (lf 1812062219)) (node (lf 11879653541) (lf 1144040757645852700) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 136353267253326) (lf 6107537483) (lf 6107537483)) (node (lf 16040714415) (lf 15235252284) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 94566925893676) (lf 7010591501604692099110) (lf 14161240211)) (node (lf 7010555477762724118670) (lf 9371729710346070769708) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104419007622332438) (lf 8043744299713359953998) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130775) (lf 84671790792716) (lf 16712130775) (lf 16712130775))) (node (node (lf 120409073901723) (lf 17046683655) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813353) (lf 981884780365135924) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718556701) (lf 1022401787338113038) (lf 68725718556701) (lf 68725718556701)) (node (lf 211114689265784) (lf 6051252710184853962766) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 18144022470673) (lf 117653515960348) (lf 18144022470673) (lf 18144022470673)) (node (lf 105015911309471) (lf 9298086854736732602422) (lf 105015911309471) (lf 105015911309471)) (node (lf 16712016101) (lf 1022435873407041568) (lf 16712016101) (lf 16712016101)) (node (lf 3506487) (lf 7231952420594004721684) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597579) (lf 3359055) (lf 108861583835156) (lf 1597579)) (node (lf 1351717) (lf 688156) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 123157785346106) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958125) (lf 1130506871703568422) (lf 1958125) (lf 1958125))) (node (node (lf 94567664820356) (lf 3441021) (lf 7969786161343779700768) (lf 94567664820356)) (node (lf 12550758563) (lf 100066161770526) (lf 12550758563) (lf 12550758563)) (node (lf 13893198023) (lf 126458467762266) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 990910671921840216) (lf 2023669) (lf 2023669))) (node (node (lf 100615985504407) (lf 1144009971790233646) (lf 8117450199120411656248) (lf 100615985504407)) (node (lf 3959873587) (lf 963864884029325356) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509721) (lf 1135030259721961556) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905641238713) (lf 8117360102938608271372) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129505521685) (lf 138547391594580) (lf 51129505521685) (lf 51129505521685)) (node (lf 105016045559987) (lf 119852807847988) (lf 105016045559987) (lf 105016045559987)) (node (lf 843875) (lf 1022425976996937748) (lf 843875) (lf 843875)) (node (lf 3277077) (lf 7010609502809062080526) (lf 3277077) (lf 3277077)))) (node (node (node (lf 319495) (lf 3539287) (lf 91269531746326) (lf 319495)) (node (lf 88859811120685952419553286) (lf 136347495530524) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127007486189767) (lf 1008908577555513402) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389501029) (lf 1130524464560963632) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731791) (lf 94566925828124) (lf 7969849211738563002400) (lf 2214731791)) (node (lf 103915460010125) (lf 117658348077086) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 138555109113976) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 6493893502061884063756) (lf 2007157) (lf 2007157))) (node (node (lf 2214797333) (lf 102263507484730) (lf 120958896275516) (lf 2214797333)) (node (lf 93091568025198314593337364) (lf 9371765740242601426990) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765696388194831515674) (lf 9298167939321234718810) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056411) (lf 8560145011103226118156) (lf 2056411) (lf 2056411))) (node (node (lf 18144022421519) (lf 1144039658604183652) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860085) (lf 1144034160575987764) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003056068993060733092) (lf 1022438071759241238) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293473) (lf 7231817312605183361044) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1384581) (lf 3457381) (lf 6789122479731647971354) (lf 1384581)) (node (lf 3288670247) (lf 1008923970718318620) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 15033172044) (lf 13490512069) (lf 13490512069)) (node (lf 8523735119) (lf 15235219512) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 123154228576284) (lf 7010591500505180471332) (lf 1812111379)) (node (lf 91277957943850287122169894) (lf 1134993975838146590) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132995510293) (lf 1144031961552699468) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523817079) (lf 5682272791614206427148) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969822190145161576596) (lf 15301910628) (lf 127558113624156) (lf 7969822190145161576596)) (node (lf 135802505339063) (lf 139649654702126) (lf 135802505339063) (lf 135802505339063)) (node (lf 51133398294557) (lf 1022418279878557708) (lf 51133398294557) (lf 51133398294557)) (node (lf 8523800639) (lf 5682272792713718054926) (lf 8523800639) (lf 8523800639))) (node (node (lf 105014166282383) (lf 1116979577059786780) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638576148511) (lf 117659958689846) (lf 34638576148511) (lf 34638576148511)) (node (lf 9076843046387410583718) (lf 1022438072027676698) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309873) (lf 7010501419716539875348) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13624254603) (lf 3482023) (lf 7010609509406131847194) (lf 13624254603)) (node (lf 15637815465) (lf 774706000816341022) (lf 15637815465) (lf 15637815465)) (node (lf 13893197963) (lf 14630469716) (lf 13893197963) (lf 13893197963)) (node (lf 1941737) (lf 972881979761164350) (lf 1941737) (lf 1941737))) (node (node (lf 29139004497941) (lf 94566926155820) (lf 107763280150566) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 100067101294636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108004270019068102) (lf 9298167932724164952142) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17114783927) (lf 6789122472035066576908) (lf 17114783927) (lf 17114783927))) (node (node (lf 981871590588432522) (lf 119855693643852) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11511308765289616048152) (lf 102259682132020) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15034196186) (lf 15234875406) (lf 15034196186) (lf 15034196186)) (node (lf 3260675) (lf 7010483402019495477262) (lf 3260675) (lf 3260675))) (node (node (lf 10625756950164884619280) (lf 100060658843676) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 140200551866527) (lf 1116992771199762486) (lf 140200551866527) (lf 140200551866527)) (node (lf 136904835899561) (lf 15235022880) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309881) (lf 8560117993903508357140) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 286739) (lf 3506491) (lf 103364025614356) (lf 286739)) (node (lf 123156108132504) (lf 1116992771199516700) (lf 123156108132504) (lf 123156108132504)) (node (lf 860289795624386718) (lf 9298122883533751631926) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 893027) (lf 1022420480512458788) (lf 893027) (lf 893027))) (node (node (lf 13624369291) (lf 3506547) (lf 8117450182627737239578) (lf 13624369291)) (node (lf 3959791659) (lf 6862972508620426952734) (lf 3959791659) (lf 3959791659)) (node (lf 51132458688525) (lf 16912449620) (lf 51132458688525) (lf 51132458688525)) (node (lf 958563) (lf 1022435875822960708) (lf 958563) (lf 958563))) (node (node (lf 83572884127876) (lf 11677319173) (lf 8117423173124600873008) (lf 83572884127876)) (node (lf 97318524526737) (lf 11543412780) (lf 97318524526737) (lf 97318524526737)) (node (lf 1108003719927611542) (lf 9371981930616901648462) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147481) (lf 87970325725196) (lf 8121147481) (lf 8121147481))) (node (node (lf 18143888236557) (lf 139646903238732) (lf 18143888236557) (lf 18143888236557)) (node (lf 136351858475160) (lf 13825065012) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843297) (lf 1022405086275698708) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 7010501416418004992014) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3375445) (lf 5903651740395191353366) (lf 1089541)) (node (lf 95119098552483) (lf 15435874332) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042054213) (lf 139650460008506) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958115) (lf 1022435873809694758) (lf 1958115) (lf 1958115))) (node (node (lf 96217938911371) (lf 3383707) (lf 7969822190140798730272) (lf 96217938911371)) (node (lf 33538124849165) (lf 9371765731446508404766) (lf 33538124849165) (lf 33538124849165)) (node (lf 113813078204559) (lf 126458870415456) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056439) (lf 16846094424) (lf 2056439) (lf 2056439))) (node (node (lf 118209782210711) (lf 119855693643828) (lf 8560280143281303289912) (lf 118209782210711)) (node (lf 12550824099) (lf 9371954890327439704108) (lf 12550824099) (lf 12550824099)) (node (lf 1117015867454570696) (lf 1144050653250650196) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531563521802424) (lf 8117396131735627300876) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 51129237020685) (lf 1008923973335646294) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399583387) (lf 117653516222516) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 1130524462681915412) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 118756785979406) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1630343) (lf 3359067) (lf 7010609507207108591638) (lf 1630343)) (node (lf 100617059360931) (lf 1026933971449659420) (lf 100617059360931) (lf 100617059360931)) (node (lf 7896134315035445444742) (lf 9371927876426256826426) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315497005) (lf 1022421581366280248) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731956877) (lf 229381) (lf 107762877497376) (lf 9731956877)) (node (lf 8707709976289488486540) (lf 136350046027806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698602707) (lf 1135020364117164108) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 5682263784414951669772) (lf 8389566565) (lf 8389566565))) (node (node (lf 5973155865) (lf 1105996) (lf 8117540274411494113342) (lf 5973155865)) (node (lf 34638441930791) (lf 9371783754641110941742) (lf 34638441930791) (lf 34638441930791)) (node (lf 1126020867820241050) (lf 9298185957018279116896) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 114852565098911132447113276) (lf 8117540246923703418892) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 34636696870927) (lf 1144040758250029158) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570810925) (lf 1144039658134208564) (lf 68723570810925) (lf 68723570810925)) (node (lf 108203214782563847118798886) (lf 1044959918186889238) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375405) (lf 8559982885914686996500) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384601) (lf 3457383) (lf 8117288053041151606810) (lf 1384601)) (node (lf 3825606697) (lf 1144034160575987740) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 17046683724) (lf 14564270277) (lf 14564270277)) (node (lf 1958095) (lf 1130512370738184252) (lf 1958095) (lf 1958095))) (node (node (lf 10403094675) (lf 10604290078) (lf 8117423166527531106340) (lf 10403094675)) (node (lf 97318524477583) (lf 9150611968144450551838) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762974726248130400518164) (lf 1144037459110920268) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800663) (lf 6493947545257412608012) (lf 8523800663) (lf 8523800663))) (node (node (lf 32437539397643) (lf 16644087928) (lf 32437539397643) (lf 32437539397643)) (node (lf 7010591510958326464662) (lf 9298122879135705120814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057749) (lf 1022435872064864268) (lf 68725987057749) (lf 68725987057749)) (node (lf 140204511772862) (lf 8117243010447808053262) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 7010483411371519295630) (lf 94563637493788) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 34638307647519) (lf 136351656640566) (lf 34638307647519) (lf 34638307647519)) (node (lf 13282196222757233557544) (lf 1022408385615937568) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3473717) (lf 6789149498030877360148) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 8117423157731438084116) (lf 1335429)) (node (lf 11208532131) (lf 927843783054671900) (lf 11208532131) (lf 11208532131)) (node (lf 1144019320927797406) (lf 9371981917422762115126) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1007727) (lf 1022425978070679588) (lf 1007727) (lf 1007727))) (node (node (lf 42333143965709) (lf 3449251) (lf 6936714450018637217824) (lf 42333143965709)) (node (lf 11745468587) (lf 9150368773764572102686) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285601103884) (lf 125358687682646) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 974947) (lf 1044959921273897028) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 95666437783598) (lf 8117414170323392626744) (lf 1237015)) (node (lf 11879686313) (lf 125355869110316) (lf 11879686313) (lf 11879686313)) (node (lf 48934106603545) (lf 1117010363385823316) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121032761) (lf 7010501415318493364236) (lf 8121032761) (lf 8121032761))) (node (node (lf 33537051025429) (lf 1144027563976278094) (lf 33537051025429) (lf 33537051025429)) (node (lf 1531963) (lf 15033172020) (lf 1531963) (lf 1531963)) (node (lf 15101305049) (lf 1022413882368851988) (lf 15101305049) (lf 15101305049)) (node (lf 3260681) (lf 6936723447322287325198) (lf 3260681) (lf 3260681)))) (node (node (node (lf 565253) (lf 3490133) (lf 84672461881366) (lf 565253)) (node (lf 8412490009117514285188) (lf 113254932774940) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 1116994970222952506) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859787) (lf 1044959919260631078) (lf 1859787) (lf 1859787))) (node (node (lf 6420178585566483398790) (lf 3506559) (lf 7231970441589584003104) (lf 6420178585566483398790)) (node (lf 90673421238059478307602444) (lf 8412553054010376405022) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1843407) (lf 126459138850916) (lf 1843407) (lf 1843407)) (node (lf 2056419) (lf 16846127196) (lf 2056419) (lf 2056419))) (node (node (lf 7896026205551489900678) (lf 139646903238708) (lf 8560145037491505184828) (lf 7896026205551489900678)) (node (lf 33538661834773) (lf 1144009971319865390) (lf 33538661834773) (lf 33538661834773)) (node (lf 9150593986187843141784) (lf 8486511197877514797142) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056315) (lf 7969840193544191967244) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280076) (lf 1135024762902249558) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 136347495596084) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280644) (lf 1022405086409916438) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408159) (lf 6789077440436839301140) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1106053) (lf 3490139) (lf 104463671476246) (lf 1106053)) (node (lf 6715398561535624495238) (lf 119852807913500) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466157489704943750) (lf 9298276008120105762874) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 1022435875017654328) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805715085) (lf 9060319260) (lf 118757993938976) (lf 10805715085)) (node (lf 34637904994343) (lf 1134993975838081054) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698569875) (lf 123151745450060) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 7010429357724455305228) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877015) (lf 1106004) (lf 108864805060676) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 117659421818926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 9371981942711529554020) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 5903624714399380570126) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10551816850933027094542) (lf 819741997224149020) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 12685099180) (lf 102266795671606) (lf 12685099180) (lf 12685099180)) (node (lf 135805324288167) (lf 1022413882771505178) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408175) (lf 7010483405318030360596) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1138699) (lf 3359083) (lf 6936768489915630878746) (lf 1138699)) (node (lf 11879653543) (lf 1144039658134208540) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 123159127523406) (lf 15638143177) (lf 15638143177)) (node (lf 16040911023) (lf 1022438074309378108) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 963857190736281630) (lf 118758262374436) (lf 12013723795)) (node (lf 105015105872015) (lf 9372062969021915398174) (lf 105015105872015) (lf 105015105872015)) (node (lf 12618104419557713788998) (lf 981897974504915022) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986667575) (lf 7305604284502109274124) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407194820755) (lf 16912539772) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653869361651826838) (lf 9371972905825460846638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057693) (lf 1044959917515800588) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523849825) (lf 7969687072256372719630) (lf 8523849825) (lf 8523849825))) (node (node (lf 855771900802154638) (lf 102258474123292) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11732412989545260630046) (lf 1116992771199696950) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15638257865) (lf 1022421579755667488) (lf 15638257865) (lf 15638257865)) (node (lf 3408183) (lf 96766955749396) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 8117450179329202356244) (lf 1597575)) (node (lf 12013854883) (lf 1144016568389681180) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 12482936890) (lf 13624729795) (lf 13624729795)) (node (lf 811051) (lf 1044959919126413348) (lf 811051) (lf 811051))) (node (node (lf 774698310208405636) (lf 3375485) (lf 7969741125347505913888) (lf 774698310208405636)) (node (lf 11745452195) (lf 1134993975837884446) (lf 11745452195) (lf 11745452195)) (node (lf 1504262753983479822) (lf 139652339056726) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 811059) (lf 1130524466037358662) (lf 811059) (lf 811059))) (node (node (lf 84023517546404981246148614) (lf 1035923580733145134) (lf 8117423177522647384120) (lf 84023517546404981246148614)) (node (lf 3691421747) (lf 139649520484396) (lf 3691421747) (lf 3691421747)) (node (lf 103972048137830297449857048) (lf 1135026961187029076) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136905775456473) (lf 7010510422517748121612) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51131384569883) (lf 123154362794068) (lf 51131384569883) (lf 51131384569883)) (node (lf 94905178124558541550600218) (lf 16912449588) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709823844512) (lf 1022421578950361108) (lf 123709823844512) (lf 123709823844512)) (node (lf 3211535) (lf 96766553096206) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1613957) (lf 3424599) (lf 8117288050842128351254) (lf 1613957)) (node (lf 1368103) (lf 123151745384476) (lf 1368103) (lf 1368103)) (node (lf 47834057990211) (lf 9150512904345811009594) (lf 47834057990211) (lf 47834057990211)) (node (lf 1663147) (lf 1130511270421233712) (lf 1663147) (lf 1663147))) (node (node (lf 7600842271574514024582) (lf 3342721) (lf 8560136014899087638560) (lf 7600842271574514024582)) (node (lf 103915728511117) (lf 10603823134) (lf 103915728511117) (lf 103915728511117)) (node (lf 1843345) (lf 136354877866086) (lf 1843345) (lf 1843345)) (node (lf 1859763) (lf 5903597691702104670220) (lf 1859763) (lf 1859763))) (node (node (lf 2214797335) (lf 1144014369970962486) (lf 108864268189756) (lf 2214797335)) (node (lf 31339638464533) (lf 819750795330633774) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696388745191374874) (lf 9150621006130030886998) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1007675) (lf 7231979437793722482700) (lf 1007675) (lf 1007675))) (node (node (lf 18144022454295) (lf 1026943869269082208) (lf 18144022454295) (lf 18144022454295)) (node (lf 1548349) (lf 1144031961552699444) (lf 1548349) (lf 1548349)) (node (lf 9003074085041039229124) (lf 1130511268676403222) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211553) (lf 6789095454835348815892) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646727) (lf 3375461) (lf 120956346138646) (lf 1646727)) (node (lf 8486322024707295297670) (lf 136347495596060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286981) (lf 688204) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 990893081346408504) (lf 8523735143) (lf 8523735143))) (node (node (lf 1319057) (lf 9060384796) (lf 7010510435711887654948) (lf 1319057)) (node (lf 25841409253391) (lf 1008893184392724510) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133264076869) (lf 981902372551442508) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980549861) (lf 8117234002149041668108) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416458905) (lf 14630838362) (lf 120959567364166) (lf 12416458905)) (node (lf 101717107957911) (lf 126455514972206) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 1022401787203895308) (lf 53332555816989) (lf 53332555816989)) (node (lf 9335178535360133824700) (lf 7010429358823966933006) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 105014166282395) (lf 86867055984668) (lf 105014166282395) (lf 105014166282395)) (node (lf 16912982188) (lf 12214435894) (lf 16912982188) (lf 16912982188)) (node (lf 9076870068535266394310) (lf 1022424877887946778) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211569) (lf 87970862596116) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9597722763) (lf 3506539) (lf 7969822186842263846938) (lf 9597722763)) (node (lf 12416524453) (lf 1135043453861691420) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 138552290541646) (lf 6107553867) (lf 6107553867)) (node (lf 1958121) (lf 16845865020) (lf 1958121) (lf 1958121))) (node (node (lf 7748434236364146507923) (lf 11543814188) (lf 7231952430489609371686) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 11543150636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441748119) (lf 9150548944137946316878) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130743) (lf 8559982881516640485388) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073868947) (lf 17046757502) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772813337) (lf 1135007169977434164) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718491165) (lf 1022405085873045518) (lf 68725718491165) (lf 68725718491165)) (node (lf 211114689232992) (lf 6125039686479826386958) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 53328528793629) (lf 125351036878876) (lf 53328528793629) (lf 53328528793629)) (node (lf 140200551866551) (lf 9371873831031705026614) (lf 140200551866551) (lf 140200551866551)) (node (lf 15638241481) (lf 1130522264463933472) (lf 15638241481) (lf 15638241481)) (node (lf 3522871) (lf 7969822183543728963604) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335443) (lf 3408207) (lf 8117540251321749930004) (lf 1335443)) (node (lf 55528894275619) (lf 14362001436) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 125356808634426) (lf 1613893) (lf 1613893)) (node (lf 1941731) (lf 1022421580158320678) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 3473789) (lf 8117360113933724549152) (lf 1171471)) (node (lf 12550758539) (lf 819741998700740638) (lf 12550758539) (lf 12550758539)) (node (lf 13893197967) (lf 136354072559706) (lf 13893197967) (lf 13893197967)) (node (lf 2056437) (lf 1022438076188426328) (lf 2056437) (lf 2056437))) (node (node (lf 118208171548823) (lf 1144009971924451374) (lf 108863999754296) (lf 118208171548823)) (node (lf 3959840803) (lf 1116987273641623596) (lf 3959840803) (lf 3959840803)) (node (lf 136903762043081) (lf 1144037459110920276) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641107641) (lf 96766418878476) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537319477261) (lf 139646903238740) (lf 33537319477261) (lf 33537319477261)) (node (lf 105016045559979) (lf 125351037075508) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876195) (lf 972858890016981012) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 8117414147233648443406) (lf 3162391) (lf 3162391)))) (node (node (node (lf 581639) (lf 3211609) (lf 96767089967126) (lf 581639)) (node (lf 96218610196643) (lf 138546787221532) (lf 96218610196643) (lf 96218610196643)) (node (lf 118211393151171) (lf 1026922976333430842) (lf 118211393151171) (lf 118211393151171)) (node (lf 7315693645) (lf 15235153968) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473615) (lf 95666437472284) (lf 8117423164328507850784) (lf 3288473615)) (node (lf 130304812884109) (lf 119857371365406) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107603027) (lf 139654620758136) (lf 6107603027) (lf 6107603027)) (node (lf 8389599349) (lf 6936615359831718608908) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825410069) (lf 102263507550266) (lf 7305793463174249873470) (lf 3825410069)) (node (lf 93091568007182266614972436) (lf 102266258800686) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510733439179) (lf 9371972930014716657754) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056379) (lf 8117450174931155845132) (lf 2056379) (lf 2056379))) (node (node (lf 34636831121431) (lf 1144039658738401380) (lf 34636831121431) (lf 34636831121431)) (node (lf 33539064438813) (lf 1035951066443415604) (lf 33539064438813) (lf 33539064438813)) (node (lf 9003074083391570215076) (lf 1130524462816133142) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195173) (lf 7305604288900155785236) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646725) (lf 3506533) (lf 6936696432321592819738) (lf 1646725)) (node (lf 3825541159) (lf 1026938369496236060) (lf 3825541159) (lf 3825541159)) (node (lf 1646791) (lf 15301640268) (lf 1646791) (lf 1646791)) (node (lf 8523735087) (lf 16845832248) (lf 8523735087) (lf 8523735087))) (node (node (lf 5570207763) (lf 125353251864604) (lf 7231952429390097743908) (lf 5570207763)) (node (lf 91277957943849737030778894) (lf 1144001175227105310) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135043605) (lf 1008926169741606988) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147495) (lf 5903633720499123699724) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 15301927012) (lf 1269787) (lf 1269787)) (node (lf 135802102669463) (lf 95663149383726) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718605901) (lf 1022420478901846028) (lf 68725718605901) (lf 68725718605901)) (node (lf 14093884496544902529086) (lf 5903633721598635327502) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 87421577519247) (lf 1144001175226662940) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705591) (lf 119858981978166) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870067985174806694) (lf 15234973722) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326257) (lf 7231862348601457147924) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10403045515) (lf 3359091) (lf 8117414153830718210074) (lf 10403045515)) (node (lf 15637881001) (lf 94568603549726) (lf 15637881001) (lf 15637881001)) (node (lf 14698504387) (lf 15033172052) (lf 14698504387) (lf 14698504387)) (node (lf 15906709681) (lf 1022435875420307518) (lf 15906709681) (lf 15906709681))) (node (node (lf 46731190542357) (lf 1026915281966759980) (lf 118758396592166) (lf 46731190542357)) (node (lf 8781505959233624260750) (lf 9371765739143089799212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 972895731106496662) (lf 9150611994532729618510) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577781975) (lf 6936696424625011425292) (lf 16577781975) (lf 16577781975))) (node (node (lf 981886983952621714) (lf 123154228576332) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 136901614297257) (lf 1026922976333217844) (lf 136901614297257) (lf 136901614297257)) (node (lf 138553499295962) (lf 16845488142) (lf 138553499295962) (lf 138553499295962)) (node (lf 3416479) (lf 7969714093854136991758) (lf 3416479) (lf 3416479))) (node (node (lf 10625756950164750401552) (lf 927841584031383580) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 105015642808479) (lf 1135007169977679926) (lf 105015642808479) (lf 105015642808479)) (node (lf 16712016073) (lf 1044959918857977888) (lf 16712016073) (lf 16712016073)) (node (lf 3359035) (lf 7010609506107596963860) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p37324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x564955c0d500d91abe73b92b30d4e18a434f86850e4a4aac13d80d90d5e25b470ec96f00d91abe34f86a70e461cf439d86af006e25cc4aa876f12b2163c4a2894b0852157c8aa46af81b21a7c3538725255618a435786a723aa176413d806d008e1cfc49d89631cf60c2447c83c107a2387273dc73b12ee1b9432b873f12761cbc48583e30512248c1de83190726202440888b10ebd39de95986af0d4e18a439f869f254e4ab473b85f50d0a16dc392827b01b200dc03691d5008e17644b7893b12c638741de89229c3b39ec70e85c31ccd4ace353869f256317fc2358722a55f035c03652ada55617d473b52ab8d4e1a7c391815b0e4939de9538cb30e7e2e4460f83bd1ced4aa665a876f194926e641384e2936f26dc4dc806ca54f1cfc1e94e218e761cfc20482551c414a968c187ee937f010417f49bd937a26fc03652a3819a01b2427c15b00d9060637384c50a6e213c42a8807115e0e5c309875e82ff060400c817ea5430c2494fc66905f54a761cb92990a794a6e1b8836901da053409552999012204442852978e761be43358764a4fb1bbc93e51a181aa082a41bc88f106d21c68d08870a52b2154412529382b609ec06c806ca3831cdc0b4856123814a464088808a51f1fcc433c87d10cd482e39b83df24154a3639b831d07ba0e4a945c4450bad4a268d18896a50f131429a52798e7e49e2942d2230c712076453881ca42716749095283849a0be2940c0cb016149fe31786b50a9549f60888352a4f710e42e25279875a1a943a852778c961d4293ac56d0c8e4882939c18b033a3eea938c27b071948d60488429091921c64248871246949be3dd878f8f1e01323fec8530ff949b626284f0a4d71cfc1fd8768a4d321d430d526787ea0812932c6650ec5498e326847b248548b62bc87530d46151244cc73f0d720c9c194922d0a991dfe3bf8898a4c30c843e7525f853218e2920d241106d497639f829907f619cc92dc3ad0d5a1daa92cc8a7108d495e39f829f02f20eca92ac6650ed1494e33391d6a4a303b4098520d8e7e0c84906524f8a1613c2925c73f06420fd41d7452b8e7e492a293c52700d214aa926c73f07fa1daa925c3fd0ed1492639f83fd0ecd491e39f817522f14916381812706e1141632683d6847f08fc17f44ff8a0a1aac27f52438cce18e2920c88f115548fe23e8479004917262ce85c8a47b1bec3b1523b88021d9291cc27304da16e291bc5a10b4a0942437c84710de48d629a86950c351e1e3c3886f0c3548ce3a3861b112e229c43747858f0a213a918c89b109148be0438177245b11fc012522ba3422122914c02102f9489e043841b01ea0092912c3cd0ca60b0a90bd2171155488e2d185a50049205e43e8816a44311cc048848aa43f12fc2ac8534a43b167c36b864f0b71486e056829907f20bea400c29905f51f3e381812706d51e0e8fa88a48927167440088050efe1e0c3e7886310ea0b7c24985c8a4331ae428344938926186a90bc88f10c9485614482dc870f0e1c30d521388721722908c86710fa20e2907c61b109a21f443a520d87ea0eb28cdd19b0ebd482e18e8392a4130a2418e839aa40f12f427752038c4e18749015205898e1c0c0938506a4071b5c2dc52018a6a47fe24591fba3f6211a8fec8a523f7229c40951f982b60e328fbc84723eb229c44b47d190fa1f428f9c0b7016a0064030812aa3e30114127866f239547be1bd804d0ff61e3e43d878ea3db00d4136820f046147ae1ad8382a3d3035410651e7808a09bc172824e8f6f22543db51e5898e151a8f1c0eb01d21aea086c033021908263808208a3c31ab435c84fca3bf00cc0a9806ca3bb16842e98638a3b709e430151d984de09b416151d78e7e0a4c31c51d5808a09c4036410781ce041a8e9c4070ce6102a8e8c0e702a6041a8e7c15704091f5e023846300d9025e01880968f7f1f5c44a87bea39709b48e551cd82ae082a8e5c045041e094a8e4c2e5238f011413782548f5f200444d87aea38b1e1c44b87468d131cc43ff88070f0e1e1444b884f0a6e14e434486090e8d470e1f080a1039947061cc91bf8d3214ea8dec223078a1e028ddc7390c9e1b5c3a851b98e661ba41f5875ea36f11b403651b58d921ccc37384bd236746cc3a388970f0e1ffc43f83930c2e1a6a8d9c6070c161a6c1c991b19106223c40151af81ca042a8c4c73d23111e062b984290d9a02442cd85b310b61e043e488152302186424651ad80c214a28d5c8190c361e1443b51a9897a142c27751a78cea12aa8d2c16f02e600928bdc4c70e7a45ec2a6847f0891468e45387fea3431dfc454519f824e07c28cec4730915459e8b3854ca303191c8c0519ba30a0e5a8bec59b0d9e19048be5199824e14028cbc1eb05d207a28cac59f0b6d464e38186baa3231ccc1f28161077e0a1c1cb518f88ce1c8a8c6c16b0735072e08881caa3171cf4263918988f615128c3c73d22f546164549183913620028c0c091055945fe18c8392a2fb088c2d9517b88f645e6263854ca2ef186c4548387913621c21c2c38700ce0e128bac321064e094a8b9c735097e156c29a51718822117436a842ea2df1cd40b58396a2db229c452516b8f0a22ba8b4c091035d459e26684cf004908262d0866f049a177a103c20700c208228b2c417089d458e37e876aa2c311cc8afc4390929) (ReplayFast.packedGroup 6 0x16c02c92669b4f3f7484881991e1d366e19d8d6590ba21f43f34d1d87ae0eb24e5d141227e13ac82549c3806200d4184828f058926ce155885b111e1f224cec7d1100926668d8869a930b10e48a749818446381a4bfcd1d009925f67c28f8b0b863e224bdc30907ad25e602c805d062524f649e8031006a3ae40608f74927b00c401a893c8ecb19943b24941806200d4342862d058924fe0198031006e3b6c2d58ed0927b02f405d8ef8920300d401b90d521f216ac87b48fd8cc61762437c6f50a361c8a357c59f0d5d2196432888f10411cbe19083688d5f1b542fa85b6865f0cbc01880350d5e39dc31a8683058a17b42cd873d0e761cbc39f886f0c7e23f44d989cb1282270c4808475050e195c30d887510fa213423a921f133923f631f85e10b361cf439d872f0e7e1b1c6b288fc91f721f442e486f8b36261c4c0893d130a23ec4be8657050e18f436383c10ede25fc257897911fa11dc2ad91c510dd23f649f88fd12f6267c4cc899307820a1c32b84750abe48ca6b2c6c70c7a00cc0188035006e166c39784290ae216bc6b28d9b1c1a216c447889d0e8e0a9c19c88f49b13053c1b64d7f8e761cfc174840c97db0fac5e749638cae17123c6c88b0f1a0132482ca8907c62aa2440c85b111e2272438c14d00d90b9617282509083047c28047b9828a1ee23cfc8930f3d1fe6433884c8f731454420888b0eef1ee40fe469f82ae4aaa216c89b11021a6a197ce77085a1abc9598905065d18a63148b01077a2bda314c3c1078e2dea197c7f90d0617b430085e10eee18d431489630d4e1a7c39385a700da477c0ab814d070210cc6c48df71be6136c39d8c89065e320a3bbc6a70d3e1fe439386830d8e18f42f686010bc2169c2cd873d0e5e1cfc38288710b0e10cc5f6806d23be04cc0a683810eee0cbc64e8c2119062e4c5f2855b097e0c641de83df0dd246ca197c6c70e7a1cbc35886a70e7e1b941978c7d18ae305c5c48bdb0abe0c641de83df0a0246cc2628c7a865f1b9432b86c70e7a1cbc39f832f08522e145eb8c5b18260c5c1de83df0ab612fc8d9432f8d8e18f42cd872f0d621a9c2d78e891b3636dc42b885b09b2134c453888f10c221fc44e85c50d361d1c28084eb065e2e2a3bbc73b0eee32245cc8c67116a10a44298e371b361ef4062810103fd225669e8103107e1e6e44a879a97db18d431489638082011417c8e7b12c521c639e873b0e5e18d4314873f10e201040228bed05f239ea438c06d070221c46bf876f19762fac6448b991946309c376831d077a12fc34d874723ea21fa6bfcc7f195a329c60e8c99171e2f8437284bf1afd2416216873d120935fe18c83bd07be46ca69ec4570a2d347695c878a97f71ee40ff47f98e7a1fe4482c4b70af63abc69e87f18aaa1fc23fcc7210d0617b430087f9126a010c6e280411afe2fec02186a70d6601141b686290c6a010417c8e5f120a39025fdc0451c592fb64e3876f13751fe639e84b90af6169c21987051a3a01b4099852102b2053c0aa8bfb1a7a3a2c6df8e3d1cb237ec6d38bed007603143fc4d3d8e7a34f466fcd130ae2337a69ec73d0e7615ac3b78ce297db1a9c359836d0e7a1cec7458d3d17da1dbc6044bfb8e761acc3538bfb0aaa1dbc7458dbf1c7a39646fd8da7005e00ec13380c50ff20db469e8c01084e47ba5fdc7f11d1636fc71e8e591bf6369c0628bed00761fe61338bfb059a0c0c3ec888b0ff20dec1be8345066e472c7094bfb805e09541288345004647bc22584511d2d2fb635986a706da34f45f6842917f534f67158dbf0696396268ec6330c52010402384aa920b0d2c168890490e3162c64c87f18ab631fa216c6af0bda18042f08e7725661cec39786b30d4e18d4314869f258610b439387f110e224d42d3873d08663a9a4e2c9c51a7a33942ac8d1c9a7b15442a98cd2938b34f467085651a2d1ede0a781288f271edc3c94943889612aa49ac525123712dc03648718b36010c0208045139a271417c836d0cae1b9448d893504724afc2e347f18e761acc353873f07b21fc44a1806d029e0dac438494387b218d43148e20885b18a496186af0c024acc31a842d07b21fc44a1838100da388606682fb0e761cfc6128e1d99820f8c5ad49438e761cfc438d2c119811fc61ec873b0d661a9c39f8043008a27344a1837107be24d23f1c88f0fe110b63578721258617b43008e7725661f8c4388e1d00a605341c08e211d36094c0118e670b4e1cf4257842d1d4f15ec7534e679c423a6c129802319721ac435384490a06325439f83d1184a2c5463b8b9708720ee473348718fc61abc2f68e770e7a1cec397873f096e12cc6608ca1184a2c5465c8cab18ee319432b86e5050e190423b855310e21d7a3f1c6af0e424b0c2f686011cee4acc39d872f0c6a1cfc95b87e2a58b1b3c441c88f11061a6a3f1c37312de33046128cb900da195c37280d3058e0b141db821d172e1d7c18c86cf11520cec44d87e2a56f18d439f8053029a0e047108e9b04a6083c1e982c29d4f4adc650479591261e5274dc73b0d621a9c31a86290e7e0be417b840b015a14042268ea71b8a3a6c2758c94a5871a0c3574e219c4232e45ad823917d14b0661283df17d14afe90b875ea57b219c40252bb8dd613bc90885c4a57322543c952b7990e319421485591d154ad6093836ca55b)) (q (ReplayFast.packedGroup 6 0x1b943af4e7b8b4a18c411882c49cef11cc24b4d398dca1b9c69c4e0d87023832733d15d21e216ac8aa4d898dee0e046c4872a8b6f1b548c785b699c31bd428086a30e4d1cb608f85210e59250e00e847d1285106637a84ff08321402396c6f509fe140422f841988321122395c72b0d3a1cb2669cf39201e066485f4a3f82b2083249ec93d147e334c2ae8ce09cbf06140cc8ef29cb3053c0a687269c7b1c8c392815b0705388629084fe9c1b0dfc0364dfb997210e464a4dbf9b7e06740d08ed89b7f40940cc8f4a9b6f1bdc300837f0e4936067808fcf034e42fa68bc043008a0dc2532c5730852211a52cd067206e070c7c0493f802600540be493d927a15cc2b08d16927b29642ac8a64908f405c843818d1e7d1ffe5648cab03ee28aa3e5c6f7070204741b547c98b3a196c37682390b8d13de35184f70e4d1d962d0897c809f013c49044878de21d92027c04f138625b447b83c7006e1abc4ae822307ae00d487243d190fa1f2a027c921009e0f444b680370d5e0cbc36586a90e62257448489390c7a0ef43e48747112e229c3ff8da707b20f8c71042ab88ee45ca027c92107a216844b08909009e017491b805b006600d41558931070608e470c8d8d066e3802155c0370d5e2574027805d07a248dc35485a112da0164197848512e60aac2438dbf1279121e31886b7076a057c354848512e63964363863d1212013c02e92370e6223242438dfb0e8e0fb444b88e7114e49140ba884712a239044aa42ab9b6e0fd4473800b00b2013c057896d006e1abc4ae83d10b42017435486310d42016c0188035065e0aac71e82c90e4a24fc8f58e0d1b8e37fc0de8d809c2706346e44d1d806600d46ca8e07066e3912452c4391d310f46490896d006e1abc027800f00ba0f44127897d1a3a384c4ae8e59126224241f486e9114939660188035076e0f1c47b82930591229631e89090d96197c39888c9090e1d1c45288969c271d6402d805d0706013c007824f006600d42048909127224c44b083e3047243d47f5833721ad369e144917e9a3b0cbc4b986f124c925f62f686f311f90f4601b86af12fa0f444ae896d0c7a1b2c398890912720f8c1de828906320e4c3ff88a7112e1d1c3e4c48711910f464be83d10dee25b401b86af00b2017419787c9062621d44ae893d80ba013c007825100b20c4c19086cb11ee088c484893d07b20fb41b888e703a60f5c925497d865e1bdc932897290c30ac431c47c986421bdc02d80590016013c007801100ba0a4c6db8dbf076a094410682050cc605d48eb84af09050f4601b86af07a2257222cc875046e0c0416e43d18dee25b402c805d065e1164189887505560f440198031006a23dc1e38223211e3c347ed819911910aae02c805d062618f42cd86cb064212144b988f7078e088c48489610cbe0a14372893d07b2347431686850bc216c442b885b114e223c43087c90b8e0b3c155493d92120174027800f04a218f43988059001600d449e90d921ae0b443b78f8712b212bc059493d92c21b94484865f00ba013c00782510b36016400583f5015e239c49e85e10b62215c452c8a7114a1d7a49ec961009e004401a805f0d0a199c4a48449014225f243ac5ed10bb198c342448587ee1d9222cc96d065e121442e845910ea24241f1893890eb18f42cd86cb0e62242449c865f077a0a2418c83930ffe2014453887d10ae225c43a8e130b65116619786f71c420cbc4b6848510ba18f42cd83450d961cc402c80270016013c38283d9117224244b9893908060ef41448319015e0e4c49e87ff114e215c3f085b30b620cec1a08459027e09ac8f7485d8c7a166c37b86cb0e6200c4027800f006a0174190829305920edc49f83b502be388448488c91b4e0fb4473817512aa158c3a3889f113a225c43e888f114e21743f288470b6239042f08951248a1f3c12883730cc6175c8ee833b08e246fa710c76512e5369e0198031006a369a49fc3b70c7a166c37b86cb0e620f641fb89730ede242446489590cbe121c3a3889f113a225c43e888f114e21743f288a50b621d7c34986e7067625441b9851b0bc21caa243c577128912164b6863d0b361bdc3658731006200dc197893f0eca25cc484865f1c4224e41de828906320f8c1c987ff100a229c43e889710ea1d1c30d8945090e121479b4e218dee00c401a8293058a23243418321075a0edc1da815f121218f4398804f001e017471083ed11ce05d44aa85630e8e225c45388471c82254492282510cc6175c8ee84710a7139062628536904721f44114e21806600c471085ab20263cf40cc90c29c4300cc0188037201642e40cc8f36927f24fc2f68961127e17841ec896d0c7a166c36587311212196c71e8939077a0a2418c8e21072538f60188035052638de34182c49c5b38ac77f818d20bd38ae0c281991dd524fe4b6893f129610a44a2493f87b218f436587311212252c49f8939077a0a2418c83930ffe229c44b87470ae2251249fc031006a0a4c16483a11192040449f4e218ffe2014453887d10ae225c43a85af1c271d1c30d84851289225626d88949c1b16ac018803505260b241d088c9127e04044a5493f806600dc49f8fd1030e3ef26fdc0330062365c6b081991bdd37de19586ba9be71cdc14483db072537162c891e89b7f0c841498371076a0da40e991ce9b6f) (q (ReplayFast.packedGroup 6 0x4bf62149266a5f701fc05752f98da649dc2378726a5ef11cc91952f581da053409452f380421122978c15b0a614bbe14983b2a5db09ec1c1486988ee1314431886924624a5441d853d0936070c27a52eb85f60bf414b8252a5d313bc973c83710954b960a98108a5c70a641d652e1a3ee14e296fc3e51012212296ec32b003605ea96dc07f016d4b662f192398c7e48e2894c7110e1a44a28add15b2245499e2ac926710b14b5e45492d5a46221628fbd1f70e8d4b4e3228746a5a31e7c3be52cf8dae4652966c07f01614b2e311874ea59303b40bd52c78ce64b0e3788762910f154c23a8886a57f19cc8c752bb8ce61da28b4c1f722d14ade2d792b389c220bc42f52ab88f615e42a252a1819a02d294ec82310994a6e338918ea2b71c3c8ad528b898a157c943c4750a694a063158762a4671cc414483c3246549fe13391eea4f709d411a52778da61c92935c4bf24d311dc29a526789c24996415884aa4b70084094525581da04a2928c04d0fba0c1291ec4ff09fa132c094523b898e151291cc4290b5d48de31e8746a45b0a241cd52258de2487e3388762a43712f4410c821106e13ba904c0cb01694806142887ca3eb0e1c43151f3828647ba8f5c77b0ef9216623a88588927198424951c18e6e4a728d9c7352401463639891b2a173010485c4f89860e3e2273dc59f1cf51cb6029872c9287004c4a1517b8b3a4aea49ac4b51269459e23a91c0a2c3345c94d41818e6e0602744c73d22cd16de2cf85b69cbf1bac93d4e418e7a48b2715c73b24b5369e023917a8f03191c3c049638e6e463245bc65922c122d63998e88914f1c0c8cc44f78d5613da242c73b0909226e39d923a9127067472f488f833638aa446c7371b4d222e2ce896285cb0114172469f84f61a7a444c7331c81221e39a9286910b05348f5487b808647ca11fc297047d21ce1ed920890b31cd490f43978e6e0e5a2d7c59b0b5d17162ce85c4812700a404940958052025208bc03b022d045601d8114822700ec089410580560412051c039014508ee01e823a844b00b4112423d807a08f2081c02b0205171e2ce85c68f53226c3d44829913620a242ac89b10b120ce45388729023229c41947ed914e1fb2004c87b00111f1643d87c48fb721ec3ed47c391161f0a3d0c88b0f411fde40887f68fd720443f547cd90221f323d9c8110f651eb640887ac9077215441d482f90aa20ba40cc85510311ec642a87b08f5721543d5487d90fa49a2436c88f11191f9644787e49057223c415485b911e216a407c80f116d214e429886c901b214c40647dd90a61f723e0c8530f8121fe42988b48ef7224c3bd480b9126202a34dc8890d3521e6443869a90ef221434d487390fe1a6a30dc8790c351e4643b861a8f1721cc30d404d8f2201323c4c78b00991df63c4804c80131df400451f1885218fc366848d01160b2410e85b2a3370f8c32f873302d20a248cd480990122044458875e90930f940b583950d321ccc1cb86190d26184c3af88a91136212429e43938e6e0e4a1cdc73707350e5639b839487331cdc1cc47478e621d1a3afc7330ebd14e639a85388a7b1cd429e45358e6a14d229bc7350a6d14ee39a853a8b63166c2d845b38b3616ca8dec64723793dd60238f749f0b011c7c24f3780823cda3dbc0430f6d121e39d8486a3cb010494048fd8b4223f2197c739065d474614792a0a38b1cec92a51bf8e7249da8d8c73b24c946be339926aa31f1cec91e517f84da47c28bcc59f247145d61499224a2e319d490d516b808649428b2c73d22f1458e39e91e4a29f00cc8e841078066041a127c045049d0946022825084a701141294257808a095a225c0470895113e023844e8893011c2244447808e111a226c047089944fe02391648ecf1cec3b347698e761da23b1c73b0ec51dae39d876aa1f31cec8b14255808a0952117c035045d43d602291748a931cf42a445478e7a151a1dac73f0769153639e854c8a8b1cf42a2454b8e7a152a3a9c7390ea5026e018809a813300c404c421b8b4a086a20ec5a30839042e019810a8167010405940b7808202da2efc5a10bbd436601991ae8257010c095412d808604b2098c043026104be021812e816b010405a40af808202ba058c04101610276018809c821300cc0844129808604a22dcc59f0b7116f62cf85bc8bbb16842ee45db8b42176a2ecc5a10bb1175e2d085d6845b00d41164235806a08d2118c035046108ce01a8232885700dc2154431806e10c2217c037085d10ce01b8432875b1cfc1d643af8e7e0eba1d8c73f07610ece39f83b28b77167c2dd45bf8b3e16fa3abc7390ead1d5639c87548ea31ce43a8474f8e721d3a7c5c0411f1535163988d448d5f192435749c38c9a270a86bc73d24fd43560229236a18700dc8b8477b8ef6002285cc0af010242460418638a09718c414f829d0d76404e26484cb004922560a0802f11293ef601080190905106e20d848300321342412c7330cba125c3af916b10493e2e066849f1e6d3e2614780cd01a60be47c3d1cb05893e1624e8f75882e112279ec6a10d521c8a79bc08301613c3e14c83f305f53be6020804505f125f62d0824d12f93ae636a859f0b721c9413b8e3c9d4f1b542fa87229d370c841fa92449a8b1cd43998d449d2f1bd433385a10bda4a2a20cc4191d17011c27f4e898cb6) (ReplayFast.packedGroup 6 0x52ee2df8279232952e60aa8106a96f3e0c81c81c9218152d606492fa8d031a0433d8638a967010c02081f0a96305d444c94aca95f52ac1d954ad82ea52ac1da48998d722262a55c637053a0a7c74454a981aa28faa53c42928e952263b2887504de5222a52c6d3278d528e37b836aa6e74a2c2af93729cbf167472f54a18da646fa926c6712499527e37d8766a93b053409748998a9a120444c549b898e13f2a4cc4450dfe13f25fdc78d17f5525e37b93b8a92b11cc24a5493a48e05d431b83b4a92301e41d853b98e7e4ee2a47c175284d52361288368a917049c27f548981b20c4aa43c321075952163239483902e1222a40c665231d51fe38684e0a8fb21f443b547ba64e10ac20884fca8f323ec4265477a8e21232a3ac5af28e71224a38c81910bd51be13c8234a8db11a4219546b862e20caa34d2e50e4d519e4118494a8cb0dcc2848726a8c70a1c1c95461841e093a0e5c3eb0395517e35683b290d70564105c0d704151fde3e4823910d61fdc1a9545d8256100c096545b8c02013c036471b8e361c5c35d411b803e006408d940ea8b303c407786baa8af01dc06380988f370c9c14e83b28f13172c254844882070304014803b01b61e243cd8102a8ab19f433b863882070664081545380d601a41c140078226001c11d545182ae0832a27c27d0e555136231844c964719cc2028768963f2c7c289851116392c7e58f850b1645512e0ac852ea893033c51f54478dfa1d9a90cc703024e486492254458e0219bc12685d8a887188c31b82c286df098c016803b02721e3a1b3c36f0d5a0d9aa20c4a3016550fe4338876a87b03cc35d543b842608c2a1cc5b5046150de0018092a86b01e404c5433810a05f23cbd2b90f2d50c66568c670ad63302a17c76d0ee232aa3dfc7731981012e63a8c6f0ee231e2024c049009608943df8304a85b1adc354836ca85701eca14c0d30131509e23d854ca84b09d411854238dee0da2a10cb97162a0ee4612541f881202b4205541d898e1402a0dc6e10a2213baa0cc9991119505e18e918ca82b054c1c64853805600bc0168fde8f833a4c71385c31d5101363e0804c8bcf013442985e6a827131425e8d18a82350445e686d11a4d504636186c51761503e8098500a63b1b2c98e540d8d721402a05c3bf13e15026a0483b907762792a04cb01078a282aa03c2e901960c4aa02c3c913c9500e1f0828923861ebc1cb5401886a13d29fcc29327f24f1a9ffc73f0642464a9fec15502194fee14983b0a7f31a941d953d786424f5a9fbc32907654fd62858101097a138a9f9c0cf01394fc60a5812ea7df032405a53ed80f205f29f5c07f02f94fa6063809ca7cf0fb49f2c65f0ebd3df60e18f7ca7c7040419e53e1862e4d9a9efd275116e207440953798d924de29eec3cb25a54f6e25e9376a5a71b2496953bf86420fdc9df93c0a7b318fc9c853d787e64f5614c83b4a7a711d424653d1820213929e7d2590f4d4f3607a84d1003a05f29e5c6d30e454f2682583aca78f194c1e68750a78b09341b853c381da04aa1a8c31706a14f0637e83f70ed54efe31683b4a2df0a248b753bd876e08741a153bb8ca61d429dcc3210d754c662849318a76f107c2df53b5812204040d853b3877621229d8c66d0dfe11142eb53af84461b3c2d853ad862e220a9d5c61907354ea6349875ea6a30ef44464e2ba6a238ac3a8489b8dfa19cc44d53a78da61c9a9d2c6df11054e8e1918250a743182c3a3539f851e0b1a9cec28f05f54e6e1478638a73305ac1cc539784460cea9cac163272712fc29b5391885216ca9c7c4770cc2126a9c6c3a50d754e2e91f8638a71320a44545387a0960eca9c2c6ff0d75177636a85dca707185429a53698d9619149b45381905220d29bfc16903014c263659308a6fb0c5c3659366a6f719748dc53798c861d1a9bbc11109e3143427853758a1a13829b9c64323ed4dc6088843909e94dbe0a48128a6db1ba44258785110622bc30691b8a6d71bb411c87c9251f4a3c1a75369878e1d1a9b3c59d0dda220a900c66124014d9614383c125194d8e4198896a4df49bc0fc536180d64d7e03385309cef02843308e76a49f044437784bd249d4d76088926ca6b7185c97f535988ee02843308496a6af0c741ca5355829e04ba34dc7eb0d354d4e13882549c5718743128e2aa6a31a74352876b0c5a0eb2942c17902ee0ea4942534f82ae0e2a8abc4eb22ad4d360b08394a69742d4860906926930e840bf5347a0aa06f47d35345829604a2983c4bd260d4d0e0308530a6830c641cc533f850e0e5a99ec6750c714cee25e84e0a6730e84205533785260eb299ac3b30532103a999c081016d4cc603d8096a65f055c036532d82024062995c5610a71177637985dca6531aec993c41508554c9637c866b0ec54c8e3688882a64323ec2d753198bc21c8a8b4c55302c645a22eec5eb0bb945e63c285368bbb175c2ee861d0cde45e498c824ea63f084c116531d82020f242728747263720bc4505319841e16e298bc411088d4c5631f850b0d9a12f42b29313885213842449311902e20b2987c83b10f117ce36084c50a1a4bf2291c5230be61c8a986d29910914c2e139824ea6130f243a353078a1a13ba982c64f0dae1d3a981c77f106916de2fd85b6a6031ccc1f283190ebe10b445452ff8f0a21e2967c64f259d)))) (q (q (ReplayFast.packedGroup 6 0x539c6ae5415818a49426f7c55718f901260548705009201a4035846d071a230a4c5c099084f00640844049928602a4382859f0b42168c151842f1316144c6fa8e87005e37bca7a860304fe09cc13e8e1100ce09647278e271c7204340a1803d018a36849288337084e01226f7c5130e0a167c2d28ea91bde08c470885ab29ba0adc6b388c3282a3684a73c1991449537631386530d09262e054898b29ba37be31386531bdd5376a6e8067021a250ca7a827f17121634a7054dd80ce04346d094dd1d5253d413f8e111c9e0cdc5c454dd8c4e194c2f08def861e1a124c5c5a30b3e10bc38285a10b4a08c4301898b1d0e384475485ab1901262e2d0859f0e0a180c28888c3071a05344858c7a9287194c46280a90e0a167c2d088dd147e083403480670c06230a485c6a90d6a1402461c8c30e1a1c3c72748c39cc21c4475440a993160dfc48594f50ca618c4a738653121602a4a6e854f1316250c35086a9118637bc39394ef0c0253caa7cc39929ef186429d54f393e2167c51286cf079a282c18c8737119a168451385090b3201b42908a1d143e1bac25e8833104e13842148a18a9df1a844c586a90ca602a44a188c3121637bc39393fd29ea53bc6d48b8929e65382a7ac59f0b4a09e411854f3830a167c2d286010d0608c473d809900f2374419b8dcaa9df1a844c586a90ca602a44a188c3121637bc39393fd29de36a2a78d26509c553be35094dd13161aa432980a91286230c4858def0e4e14242f0854f0b3e04045c886cd29de14845c584bd170a4ade31f8429256d53be080892329db18040364def8e4237baa75cdf109b637d26f7cdfd0b1a3a8a4afcd870b1a3682485c65313161aa431386a10e4a358435486a113161c8c9fe87250ca6250c1e683b70c4e167c71e837f1256257c6f786850612242c7068921128a252ca74c10108523662485c6a90d421c941b986b71276248c68b890b06321b3c1ec888d10061f9419e8101129d53962628536a9bf05a46f14def919a2324706495f92be257470649438ca62312495c59f0b4610ba462c05900c6034c49548c3a562250a460c8c3118a01b245fc8bf118201b24c5ca2901520f34329898a9ac30c3c13f868493170edc35486271846537c4c58763197d262e5ca85a1196e0edc372865713160f643af88a9230622345ac83090b4232dc37286270d6a18c42cf868508da180c031827304f20b1404c84b900ee509c17c94e49317168465b86a90c4e18c435b859f29d23584342846d0c0609fc139836905ee2f9c4c58b589ac30adc1848b5907c637bc6ea81871ac153a64b386a90c4e1adc2cf85a111ba534c106806900ce052c0a8860306d61a145f382b707be35846ea818d1b2d537e611896712d6168465b94cd197e1b94a6f820703ae07541ac91d129cb327c8cd8b58a9bf308c6fe85a1196e1b944b3896b0c4e18c42cf81f7158e0d6464f919b16b20c24342846d0c0609cc17b81e305f1537635086530e9d535e01994d6a9a31aa435b85a10b4a0dac1b683ff04a14be670b8dab066e3982958c05900b608326c4c153021926ee4549183072902a665480a929a126de4db8d69033236924dbc19d034235524d3ce050b56392246ed4dd02ae016410640a991ba0adc05494df0ca61aa44db927725f2256c4ac86a90c4e1adc2d085a50d421804069806d0132396403b836b273a095c4d349b792b60adc4ac86270c6216842d286850c0217fc39080d31c1a26dc12982f68eef1e343bb48dd86fe194c4dd895b11b926ee4ac806312570c4473d48dd9256537c05489590c621adc2d085a50ca626dc46e8d8904a226ea6c4c6a924ee02a4a6f86b704e626eea1189a691bb056c036827b11b926de4ac86a90b4216943508f3d0e4e09fc7068251134f16846538b5317c2262e1f182391c3d250e35486a129ba28fc393492b8152194c18486270c62167c16291ed05ed237613b82c4914b034c25c40a9860e02a41bfc6a90d424ac21acc17302de488a183c6a90c4e18bc35a85a10086010402389bb0a0e12ac4d388a5131502a635086530eb20f3435486270c62167c2d085a50152103420583070e4e5394118830913860b1406984b9013201b403b852112850c1e2cf85a506b20dfc11888dd060e256470648dd8c4e18c416282f90062031c70640a98b3e169405488dd122b09dc11848dd91ba02a43298759079a18c4162803129ba00c435486270d42034c25c8e0d01321a14a0f94d900f239640f448dd81520f64a6f86a1076e1aa435b85a10b4a09ec17286831c7a36241ff80d906e6167c70689b71256237448a86cf0632223440187e5067a04044ca40a98ca61d641e686a90c62167c2d2927729ca08c405494e7806238daa72c6a90c0249daa71c10118fd53866f58de5066e361aa6fc3cd183902a635086a90e4e189c2d094df1cf6034c25c806d013214840548942a9bf1aa42d085a50d420b941848311081201b472c942c9d333a6475184eb1b855376a699450a9b70c2434254d984fe0e0aa6bc0e729ab01e491154d380c603540678e7aa9a3533465654cf8d421d3aa66c6a90c4e1d8aa65c85125220e52a64c4770a711d5e36b8756a98f19c487c54c58c3a189417d54c38ca246522eac5d10baa1c8aa60c20f0459506e262941aa97f08c48f682790bb152f6193829d07594c2e2ef930b0bad) (ReplayFast.packedGroup 6 0x348633685d899bf01ec03e863894ab09b4a604a4f86ca479a51ac1e325f528c60a793c2938b00c4067806c927b127c25286388fe319c43b544a98952271466f85670ad63332254c7f11389129e49e84a7095215d42b88a348953129c52785771999129e2b1855b0abe28c2157c4a7095218e2154c2a90c160aba4f9c5b523d9253607687b691ab0074059489582aa0422447c065235921fe13f82770b711dde062877685c7020417180b290a703648db484585ce094400d80b2907f01d405147d9911e3b1c0c48ecc8f7b1b5c11840498ca61a840248750844308840cf81891aad1e4e16182c901a202622d6c85510c5145e02180452859096e0818e051c8a0ce46c94225a3b2094a110cdd3030e357a0ffc78f0e261fec1be41fb8b3e1694a12413382aa14c2081c1031b2a0ccc6c54103866a0cdc703404d809a089206ec0dd033606246c240dd9b2a06146e9406f80de357c0cc8d9480df066c03740a98026014404c407780ee02ca037c19f1aa9012603780490d42194c2c7874e80df1f6405494f30092161c1e686a90b3e168c350865305461d043a785790862362442981030e0a1c8c13f825b118a01bc6d08d8b1b32051422b80dd1b0a04cc6aa81870f2607ec6c181bb110a365a099c2b70132363c03b80c504c235c401c81b90eed037635486a10e4618c4a1a8e3680df231409e806f01ba06640c28d67286a376a06ec27f054603746ed81331c720adc6b3879303f636ec0dd88851cfd04ce062813283f7030403981fa81bb50d46b380c1026501be09e859f0b4610c42a794f3054601bc06e8e0b1ab6136c69e80c1107e066495c9437112903762a7806f076e07fc28b406f827a2314a798d890b3e168c2188853056e50d40378e351bae03140c2813280df167c26d806f18fa305c50e81691b9501be09e845709b634f440780dd18ae253464088430442087c07d84210f1e002405c806f0131037626d8a5311aa27cc5188a4f0b5a088406e41ff827a167c2d18431108a136c6b180c1033204ce0ff81330f79211609e94f31b12167c2d1843110a616645c48c57129a320463e8c17143a087c19880fb0c7e1cd423a81690332358ca668d3d0842322442180090cae0a3406fc87d100a0e6206ec475027a115c69e88951086037406f878f0a7603048ff45178b42145c5c98101144d145e2d08c8284b737d42cf85a3086237c422b87051b12361c0a084db0a2e2114099c87f0ef1040e0548d890b3e168c21887d929e653ec0818de51bea37fc6f88d870b561c3426d8d20820702a4a6f94fb0ca601246c4859f0b4610c4a7986270b4216942578d610d0a11241c682b7061204cc0a68251020636846d58d8b1b3236746c6870d0b56170c6a641038d521ad427e810304b61f060cc8d6c84b7167c2d0825b14aa384474387c10b5629b252ac5a11b6a136c7428e2309d6170c3868d3684b7167c2d08a5514a6178c52b41039d52385c6e38e8f1ade38bc22b84db04b6040aa73c06300c20e32a6fc06900d60e32a6ecead0316377aa69ce8d2563136c6d44e859b3a136c7424e618296076c1024db59b06136c6da4e4b80b2534a724c151021938661ca89a7835a1eac40340a981521f6602486a10ca61e362c9874e815301242cf85a30d42194c15180a90e9e10c472489a729ea3814341802f1bd616842d18e31095e163c0628261096a0c1472784490fb2051422b8e4b007e1e324d3c59f0d4201242d18653086202a435486270b4216947308725095e1a1495884b5056a0c3c1848449134e09447258d4d0b863862a6bc0e702154ac6350874f0b1e230a3efc10700a6535a3c9c1870f2502a63ef80a900920f34354859f0b461a84329870f0e9e1c942bc84312562042c0738a291962308c64f8c63190a05a42148dd6a5631c3c2cf85a3086228a46588b9518c653a464247df815201241e6859f0b461a843298dff0e9e15e42188e8f0fbe36ac40792f9057a35bc0cc88dd943228742148a24901f2e245c8842917091f7e35486a10e4a4ff408588c301ce28a461194df193d1f763ca80a28f27030403981b703f7024c3c981fa815311b4a7a80490b0e18c42cf85a10d42194c15187410e9e24ac46e860300c6019c12c827d021a163c16280a9013201e46d481432562031418287df0fba203c3de877903fe1c440c28ddaa56338e46e78711030a28a246ec6a10d52163c39340a99bea361ca70871129d62eba024c59f0b42194c05487050092539c46e94fd256237ac6ff94dd0c0611bc3888df4a5631c142cf85a10b4a4ac4a69820d00d2019c0a882310c064be45c754fd809202a42cf85a1194e178c65251f988ca24aa46ed4e70ca62374054870529f647e46ff54fb8b3e168413f860300d20e328fcc7050c4e1c346b091f91be953ce2cf85a5122953be8d187e0a9cf539c02480a90c4e167c2d086531446329465385e329de35bc15b8684a9df06640c38dab1bc64ff48a788c2a9cf02a4382859f0b4253742368602a9bb019c035859f009224ac5118ca5171e31fc08694e918b94d7e00c8098928737446e583371b09012605487050b3e1684024846b12864d7c3014943809211ac4a180a90e0a167c2d285a30ca610bc29893fd00ce056c11894dd1bfe1c3c6f554dd8c4e53746d592f913e21a140cc82b71add53763138685056e1c3c2cf89a71b26)) (q (ReplayFast.packedGroup 6 0x66480054f9a4b2468ca7c55b38f5a06b2ad8c1d7040956be07a8182ab5b556c9e781b0901b20343d25513aa26556aad5d2590a7556a6401853b0c2a220aaacc4bf02d25562572c16915c95566ac2955aa2ff0a3caac955522fe0b0aad3c6eb1105569628684e2ab470a0c43e55858e6e212c42888832522185c1cd557988ce10aaaadc5592af121a621c88691cbd446e88d95852ab5568623b853aab3f00d401882c0ab3b0074010817a89e31b8427853ad8dc64eb2acdc6ff11f95666a7391ceab2f019c0308312ab2b401479881992165564e323887cab2309ec189558f834a069c859558d8826120a88dd55b09b2137488d558ba09256260de8fa0ab0f548485555859fea135c7fb5521aa424112ac1c4bf2b0311dc29e557fa95622641d9500d89ba4032abec3b50c5a18dc3b5957b8d561532a85c59d0dda08e4a855579897e55c2abbd0792152061c793557591f6205c8f855738336067c76d557188ea14eaab7ccdf013155b60cd819f1d9555ae3c98079059155a641988568f630fcc3d85567a97611a42155229803a48a299ad335075d16f636a85eb0bba36642de4d8180ca01a41024cd399a636040ce81a11d9d55967fc9079031a3c9aab1c04708860092ab0c3210f9e3a6caafc27104a15576315854ca78b03541024e578e024f12729ce571ca620caaadd1211ff2136c88e5559858e515c17a5557897e14eaaaac2c728ae4e72901c043008207ba8f2c0912365173617b91e505fd134619394910769105632786d7297600dc2cf86bb01ea489c20a863909a255541b48a550b9a480aaaac6d70c9e21fc116838d240604842e6837088d352ec0358469045a16e2aa9d4ab11320ed269bc6ef0b3a10e469b8879069a20ec27a54bb8b7e52ec116555190ce17228b0c32127ae131c0bc84cd22c2091c012554f86420fd41da554d861245c2687c6dd0dce343a8b3c29907f20ed230dc4750c3621f4948884d22cd552e3c28538aa9301e404d554784720d3c16e95458fa21fcaaa1c14d025552be0ba94aeaa8303940954bfd8dba1ba45fe45b18c7a1b1c2d8553f8a8e15242678481004954f6125821aaa77133423f8544aa7312dca1a55378c9a0a4c1615535a9221e6a06fc73701bd54ce31f859b04460a141e287870f8e4602947c239251e54c62f187c8aa5f19a414783090c9a0bdc8f682c2aa5b0a4ca43445988b21d92a95c28f0c9a18e2a94c209288a549e2318446a4a7193423d9252839b197c05081cd0ebd524600d801f02f94b8623a855f25c139063aa86231c8101ee04d807b292149e6329829324f12e6e5d484751735548e2ca872a923712d448d550786320eec9a6546386320ee4a3155038d9e201440188fb0fca16c4387833a9a6f167469b545b8bfe516a9c3c73f270d4f2639f93c8a50b1cfc94253778dde4dda9b6c73326d9412e39f904aa36711d48d953db80c2041a95cc6c92571046e02d811a8fef1bb43fb52fd8dde4f6a933c4bf24cd456e36692fca25344a48ad4e7b8c3e39eaa63c31d2a450d7e0a6835ea87304eca8352af80864aba2e6c2730b99333e2b78cce908b032c422540b8772502aa02c3c72809148e3798522a7f3118ca8144a188c612829eec2792871392e30f8e4a918b187c462478988c61e2272fc6591cbd222e1e693f890e715d49ee47dd8dca222a172c26f05c91f5639b8872860702fc18187dd0fa9121637e8484a8c309b4a3040c782a2041a03bc0c700ed4c5e20194c69f0b117498b462188be3e12197c621065d45fe107917eaa4b19d405682feaa470a1c1ef8392aa4306f47cd551f87ee521aa8ec1991fe14e7e184939eaa371bc48d855198dfa46c2a8bcd990bad545626291c0aa274a641cc5511a4561d7aa87c7010bbd213e13d884eaa1b09d4116550b885a1fbc1a7550981a602721c4c46b0a590d7e1af83890dea04b2a83c4eb01c2045aa82c6d50b710b8e06580b305c64242178c29b05e24242a81c5d10891540628d84fea9ff034471a54fd81ae0832a74c0d3286953062ca94c0a99b0a944f247db882610aa3ddc7db0f75530e37a8506a983035c51f54ad819a02ca429c27d10a5172e04380850c7112862e584a1089150f606684b8a86f05dc01254258c8611d42af8488a55f052c95752a5863a0d4c9528392a78719cc202876aa677032c85c52b98ae24cea8ffc47309114766984831726c546de35186ab0e4d46b627f86f509ee13f28bdc5a30b421ad435484fd1d53117c22442fd82a2081217ac2fd0c5a0bd2346c68f0d1a186a747c6d317291d5e32787568397072c3d988b123711ec619092e2839b1ec40e64e8781924b323d8c7b1115d3a16352836a9cff0eec1ca4e37819e38d603c80969c5f1ae4a564ccf8aee15d466748438872178c8bd435b829a0d6c09445158f1e210c28a4d21888e348422540f581ea50f204ac071012937c603380630419025605d80949bb7019c03182049baf11ac0364dcb88be128c2234dbb82b6356a165c59102b214c2160c2c10c4a0b2a6dac159138917362e6866904a1368611694c30461367606780989b33104422e842a9b2b09fc0364d8f84e20e0a6c5c1d32785360e2fa8d638c921a121aed45902550d561ae83550d75358613c87d69abf19c43b44d5b84fe0e326a6c00d002a01b2195c213065534f6005801300d934de21688630b91) (q (ReplayFast.packedGroup 6 0x58e45868a23171e1054b568ca48b731c4c1a14415ad561b74511968b12b2256cb398c1d0e062e3c0809639064247c42ae84bf0a661ce436187050dae193c82583b5082a134474d823714aa092cb4b85b90b7e329c2f0841f0b8e59c427256abace65aaab5bc6410f215ad62e58182ace747c425f873514462e3c0b481010aba0eecb3995b518b95ace286908aad5f01e46ce56898e02576ab38c82910c5588611193af1aca0d029dbd0130a0547c69db9689193259c436e87332d16288c60e864b2d5e58e40249253079a58841fa8c6f16a62d8456093e7115a31742b9847323e126ee32e816107ca26ec3af448f812210a4320848eace31b74399859b2d161b0c4ac895b14465abc5c7810107760c6462e8573085226e46468703098e59c45a983e3111a201440188fb105648e438684e6ad631a8c2a2448f902e123ab57cb0d14462e3cb56d1bd18b95aae656848518395aa61b98714ad331b844dc53b7ad320edcb4586c314463264652864b0b3e1b5c9db8c1d079a5a945868b8f191a040425e850d260a31742a780910c8e138c4168831102e0f443d681b102be4f5c5a982852d4f460410e85bf083e123a9dbd68b0dae167c3258a2312b625641db8739071e1cdca8c8cad0dba5a9c2a78b8f079e040418c93b716a65864a958ca70a7e1674b3889b90e0632329dbc3190d860f8c446880310561f9419e83410e2208749db84e6ad4f4c14b4556a5898e4ffab51c5cb02f55a66b4c8ca493731b0c25e850d106626e2b50d2d727cd48ae9158536ac3f18fc23a859b0e661b0c32f82892c3e1e1c386885724715a7e441969d909614d2932c4e324ca14d2b4dc3190772518c1119502a8ff10a4a3f9238ad3346ecb4556978cbe195c5a99619194d5a563258754ad27468c42b535990464d62b45d68b19555a462f48684ad1f19842398786ad1b0fdc60e568b8eda5a26a8c8cacad0f12fc08086c3063205a41dd96730a76186430a899907315a1605681eead0716148c556818c924652b3fc64d058959f635c95bb08fe15322e6c2470b9959ee32682c6ab8b1674ae25679875e535c80256778f6252f4128567585120e62b39c3190d86212c428878510561f9494884e3067a0e64385861710f14e668d19398908b09bc422446988d2589c036516f87c245ba8ccc703098e4662b38c0490ca61cf41478669061256dc9cd868508fe120423688a5097256ec16280cd0d7627cc17c55bb864656ea8bfc30922fd59be3159164acdb05d48b151d3a93e474c8c7566b8c961d3ab34c31d25fa12f4b208834870f460cb0283869a931a943a94ce7a47618ac8c74a6b99ce352453591bd1785568e0488e6b2c263cbaaa0c1492a8151de3319476aa2f1bfc9c351f1902e23ec2cd863f2b4647c28cfc3ff233d51de2f4951723294e4631f84290c961ce4334830927360a3c2389443058e087404594772721599e1ff952eaad318fcab49390accb1e1442c5663851e19341849554acc305d48b3565f84721722b2ed2312705596ea6b8d9eac831cdc8c19640abcf062caf356598e0223f20c0c1690aba06025b0c65f16c1595e9159268acab07bc0f5807f01652d8632e8b60a4bf19a492f552b8cd254aab29c46309fd594628084ff09921122b27c07703d159361378312ac9705e40bb9222ac930f643b356479ca251aab22c169238153bea779506a8070584a0144038dfa100c3b3560dac1a0ed2abec3fd02ea55f2b21c3a70c715906b02842cac7f02847d3563d9f4641340de90beac7711942195639879a54b2b1bd2d1022956be2e595aeac6b0694772530baac64c2ab19c4030f9d58c651f815900ca14c2b17c3cd266d547e149951ea8d71b8ca35562d8aa249aab15c66b0bad4e6e3298049273547fe2338432a35746ac8ff561f88ea156425f859b0c7e10a4b0f878aac531b5c32785beac4f00dc01a85bea2b712fc8ad52f1a9be4bc2b12c3171ca5569625e95a489e312f427856238b9a091c9175621853219a41848ef913861cf41f993d705ee05e40bb8247244648bca95561f90561382b0ec5710aea2902b0dc125099603dab0cc5e928894e962ce93a4ac2f19a420756158d520c841fa954f02e2345c0b69222a0971c0c825561399be026ab08c62f0d7557ae18e86c92bd5583e1fa94b08a2b116c28a560d85260f5ab05c1690a75582636487312c0f12f4ad356058c2e1a5c1c955eb897a57aab01c16b02c2299aa0ec51b0dea5072b00c3d70761555e2ad9556abff1a8c2a555fd831a3c12afdc42923fd24be080892eabf305d4aa755f788ae1452afac29907f20ec2af9c6f30bad57c635286ad0e5157be239887cabdb070c7d452f78c86198497b55eb8dde4632af4c1692b41579e0c284e2abcb011402385de8f8b18dc162423b84761e8e3e287a2a82f1b8ca0b55a1897e5682af1c20f04a1578637d949aabbf0e8483d55dd805600bc272558382d6560aad3c59d2b4d4d7e030935eabb7478c08555d988f615226fbc021004637daaebc0f502f557561ff8e56aba7219c72f45af8c8216ba004c0090f45574627095cf905e21e2ae6c59d0cb221f2ae5c1692b6a572694c8396ab8f131c35d55c58cb21e1aae1c55927a5570628e815cab7f4964aad55bd824e07aaaddc32500494dd625e9374ab7347fc40c87e8ab6f19d423d8638ab6b05a4aad50afa15e) (ReplayFast.packedGroup 6 0xc5c3ab83b714461574080833d0fc215f47294757839e32b43258b8f03a2326425f87330d8646ec3aa8ca50a9e166ca358857104e51fc62e41d1995a1ccc0e781810b8e1054361870514462e3c1c28379062e04040e883b7067a1f9c3f0886722da1fb43ab8527191a12f42868e4d28d51d5e1ce83a10e7e0f648c38c6f26f62b041fc966d16a61d2c96c9385194d07460e78181171e288c8dd8757194a05d44458dd918b9073e0c085c7285e32b41fe8ac1039e3264a408c8d1b72288a0e7d42f195a19940c085c707f62d4c1fe8ac11d060e841ec86c32af6463c6378c8d014212f4286811125fa20d441e88290f66073c0e895e714450d461bc8350a0a759bc8c74e838302171ca178cad07fa2b0462e8e8319325204646935d25aa20d2741d42f195a32ac3328c5d0ae2171c0c083fd15821054382918f0a4e323428681111d0645ac2c290529d0706044ad89592afd36e62ae84bf0dc614342f747578c960604511873f12b625642e384150d86103c14c866918ba2e3c7418ca50b3e1d5c31c8db90a862262741c573272237668de8b0c9b73103c99a86690a864a120c0ca230302307439b85c707b236e42028b53264a329c2ce95312aa116b65a9932518ba16b46534db9830230742e383d9082a2b048e981611b72200c7414db995820c7439b86e3082a1b0c3828527191a12f42868111110636e48b58dd8ab730de408083bb1fe15546a408c8ca8ef1aac3b150a58df2487a0c0cc1d0b8e0f6420a8cad081256a4b6783b71446429464c84bf030251dc64650a58e721054adc8ca50b3e1b5c32793050a9e317433496a7161a0a3c18495b7214a554434256a7ad0e0a1c0488647100a205c1e896a6ab731ce418e86c30c96317431f84290ae65b445868049051e2e3cadb8379020231bcadc833cada315ccb43848f10095b3ead486c3144631742b991bb194a10a4b1d93912ce22c34a8480911e5956a6a178cac9c571574ac295a91c555a5e3619696ad9b0a24b5f56cb8cea4e6a9c2c5a127095b268d1888cad635ac43a756c7863a26eab62c3792d7304041dd833caa630a2418e86e30d8612f444188030faa0e4c0cb818f137116b6a9885ad209551fe361947ea6bb1b8c286935c92c70054b5c4713863a1cd40b587132b52258aabdc47b2af6487ab61c0ef02615b063268684ad7f4a241c9536587824d94944d2890e8d5af633190a4ad771f9419d55a58d865692b5cc05302115aae13d91dead2f0de418b83c927c55a460809024ad1b10fc20e568b87ba541a9c2c4c727095a1e1df94c6ace71a743b356618472200c3f1834e964f1574b434a6b94d62c9ab23c01f02f552661ef831d2931564e34e91bea707227444b888324b24e0a69bc6591a6d55467c49074a9ef554441c52eb8b0a458a973d45705894b6637182390f921c3c1a7526da3061dfc9d08392a45715d41e195eaa3e30bd413992eaa14b1924b48507588da12e2791c2892d1d38ae0b48963a9ee0e6a2e3c4150e0a25644ad8be124561ce42e3896314462e3c1c2837902023c8c7158cad07d60fa45608b5323e259842938c8d0d4a1ab435b850d2bb63fda715c7052456171c5118b8f020210545f0831706f20e143618e2b252e527c1db8ca70a4e323419e859d097a1434b2387e09e471c1491585c714462e3c080841517c20de41c2926d1fe60f3472494d7021604348529075003201840c380971e4549b638285c7144610545f08b8f070a0de40808ff31cfb535c0858329075d258e2e3922b082a2f843618c99097e2e3c1bc83171446157408089630fc20cf41db83c524f22c324b1c73524b24e0ca3545ef8222058c93692e70a6d171e60e841517c2471465683df063a1cdc37186c30e0a171c2938c8d097a143473e8883100659cc51145c78b8e326460e841517c2471465683df063a1b0c51196710bde461c0af92d926ad17be91589630b8e326460e91c5195a10545f08a232ce20c7436185ef25b3200c3f292d89f0f1cdc14395928bdf192c511967117c2482ca638f8705122c343318b5323a20c2405286850bde12e2ac9c4732b253e1e3258a232ce22f841ef831d072a482ca63815f05060a24586916516a64744184862b28ae3e1c17b54778c9610545f0831d0e6e1b8c361968b194e1bfcb3988031106166c65286d728ed59ceb38841517c20f7c18e87370dc61b0cb029672ad1759c420a8be1063a1cdc37186c30b3a59ce41987e125b1171e60e91c5082a2f8465683df063a1b8c36184bf0e6e3a04441884b0b8d526625f865d0ebe22a4918964124d60edc2a78754a5b32e3c1bc93e2a0971b0c96c4e83aa0e2e3a4b1cac1183a1cdc20a8be10e0a258c293904b1919258e56086c3082a2f843718c1d238a32b44b18c9907be0c749158739098e192c51181612ce631bc23d91872932199c7418ca70c72195c14191b9230a0e6aa4cc6ff088a52644a68506ace726ecb38c3bb171d4c3e139825492c70f7418e8737097e05ac389853d0c3218544cc8962a45732ac8e2876d195947c60ba88992925412e18e850d097a1b8c36183dd26ee39f4987471387ba0c740b59584882b47c4511855d2ce612fc60e841507b20fcc1fa968d16a62b04656865f02c61b74915875e882b47c4511855d097e1b0c20a8c8d0a1a2e3c08084e3104e49642e3c85918b91056b398c1d2d16))))) (q (q (q (ReplayFast.packedGroup 6 0x5c0471583db0d8612fc2ae87132dfe4d6c8e18ab716462d22b80ca192dfe470c37186c3097e156438986c3063a1cdc4e99325164627b46f98803274a289ab7fc3b7097e470c36186e3063a1cdcb7f855910ee5c045938e2b2b6a0f644259297274a2e4ab80ca25237628aab7fc6e30e6e28645938b84a6b712fc39b81692b6a4d6ca8951c3867a1b8c65191c31731505e36184bf0ab6505a548c3dd15215bf61ec8394adf7316455e8b090ae24d92b7cc6370c461a1425a8f8b08560be48e582730b7e180ab7bc3db151151f62ce865b051251f2b7ad66b2de71a748d856f187b62d42b77c379173121de3618876a70711ac25c48778b36171c214863f10ed45ce25f855b27061d1c30386091106212c8b956ed897e156c38954ef87ba53ba8e1c737164e28b23eac33d14591ebe0fb81610faa1ebc8e156eb87b24712b74c84b10a2220c9488617073159a61ee86c30dc659a2249c23909254d963229364adcf15742b98c5aadcb15442b48a20adc732842ae8a2aadc3085412b56df82d24e4a279c03f007613cab6ec4bf097a34aab6dc56718c95b5eb6b85750ae22862b6cc5690aca2862b6bcc650ae628aab6ac64f2c4d5b2e2f485baad77018425c534380ca4d0ab38d549013612048b251a7815a469a8d5c473235553bea779384acaf0c741ee934cac57220caf7c59b196957a69488398893319ac2ec962b046e10d416f8499252a1f4aa21c37916551c4e1ee87129be70c746f9483d8c9a54ac14789c306123be4342883d288557668c195d185120e4aadcc6ff2ba11046208842ea757460c91893aaaab31784a6dc64d0cd2536aa81c5852bb128e6321863d14714e2e333938a86a700f401d83529cff05a473f53aba75614f2a63c6432bdd52662cd863f22ff1cdc32f828910f93aaeb5d88029c5705a471544bb8e725b2a19ec33d0eda12ec65083df0dc60c7451596cf190e38ae39b86c3097e38aa25dc33d0ee21db465584af0eda0cf43b88cab097631dc2c983df0eda0cf451594c7190e55640af8c650ae61b8c8b1943f1d56526445544bb8eda0cf43ac838f068a56e42058ac9067a1db4515816109760d14a81864d22fe2d6ca6387d4ab730f7c25d876d067a28aca818c87298e55640af864d0e0a0d14af4920b05060a245cb838516b656e418490d9058e587ea2b81e8abd3555451555cb881207b2aacd3572aab0eec5cb54c78eda0cf464388030fca531aa81c76d067a28ac58a8c872d0e200c3f2876d067a531e9c28b96a5af4b5c3af547facae50fa9c8c043023e246a97ec28f2aa949069188538867b12ec1ef86e3063a0cf43b892412ce2288a920c64b0eaa15e49208b8907762872920c64b0ea21af43aa854f23760e3c92083bb281228845128a192722587c4f6524193e22e14aac8b8c95f34bf4920937a867b1dc419e818118fd0cf6325833d09761d543828345070a46ec1ef8759063a0e3c2bc947f17122c1caf48c5719020de41ca90730c7e540c885821d08120a3cab5433d89761d4435e875523761dc418e94c7067a2e3c4f88b890af22be219ec8030fca0de4ae5833d144a04046404af9a98e200c1518af89c8315e472056d3851e19a418482f6ada34a4445888070f0a13143af86110a795b3e650816914555b1604886470915554633482f8897712ecaa8876d190d57a650e816918f912eeaa8877109761af4b3595e92d4f15e463f44bb8ee2554425d95e998fe55441db83df0dc60c7450e8c7d02d20e5494888b1287e579e2578c68aae305a42b0957089771dc4aa883b707be1b8c18e84bb0ca62e2450e8c7f129e252c1bc8579260a1d3ca9d8c810d461a949558c6913762aec96596b102be469431b8c57072a18fc40195030fc608741a78237043512eeaf484bb0ee255445838c7f2556579c63455e98ee255441db86e3063a1cdc5838c7f298e15e440193051106166c64055e7876e0f7c37194c7252222c4a1f5551aaa20e3c1e953218c7e11cca3a487790ee1c349905551aaa20edca3fc4af28fd526636186e3063a1cdcaf3547fa8fe192c36183df0dc657a4a4c93850fc245b48d1920b2cdf184c3af54999442526450d55e9971a52645c3547f8c9615e43a786a52a764c143828345070a1b0c1ef86e3063a51fc91d9163086218dc0af8395100a200c94888fb0fca1f8c45895e906f24e1419d834f119a232450d821d046e4dec10d91a513a557a636189f117222e14407857324721c3c88e547f87be51fc9ab815f2595579e3f28883097a579aa3fc6c307be1b8c18e873710064a443f288b128fe579e50f9385171557462228506ab97088c3209502aaa31dc40c04b9f8aba57a257cc6c30dc61f949c283df063a1cdc5cf8883097e2be45dc96d117392e7e2cd86171772572c5cf52cb8a8e152435192caa8ff12f4441860d0ebd50fe32e875ea70b1b0c18e96c49bb3197c6ec52d5851e0be28e9c6230c561a12741d45705f1394e1c485969bb319745b1483d84f2246a3f6c59d287e1f223d9c8670f911d5e32e8f868b8f166c21495d08b5b1bfc2804415829204b20e8c0a11f49073e20a8be10303171c1ec86c3030207441fd8b53039e0edc5118b8f06f20c5c080833d0fce1f8443387ed25b21d5a0e7c1cf237632940c085c703a20fec2d64757a64a329a0e8c6e3082a1b0c38281d1193212fc5c7838506f2) (ReplayFast.packedGroup 6 0x213438688fb1c555bee32092009683197432f8b40adf31a8c34e84fcabf711cca4c5471a8e257eab79d68f1025123e2b88873091e227ab78c17f286a0a4c1634b3996720f7c5a256ef81a250d279fc0911e7d5bb621491aaadc70f0c51456698556156c8fb5661885218fc2b291aaaa4b159425e9524ac4b12fc214855909c95856351869d0a0d549628584e0a7531ccc32e847310fa201445693a9072553dea7b84f493331ccc18e89992415545e214915490d31bac43452f78aee4bdaa88c5711c5622043a353a1a3061dfc9d08396a9e32134411938ea9df10fc283548baa222222a3ec3eb17a54ebeb7185750ab6288299dc6d526754c562399314a67719943789244a5b32164426881708ea10a431f8488a5932164a3c9278a52701fc964525788c2112a922c6490bea360c75385b725261c9290cc16320d136562368d94a3cb158432391e4a33f158c9ec4dd7ac5a040425f94f0852f0a5c96c4675862e1b44216443b824e1c0c33a80ad07fe467c0f780d72432091c1218dd7281e522c280808508761ae417d869f06d5375e0ac8dd6a4330ffc90c92452a4a10fc14d95ba8f87006c00f81828f43208c24d40078f421f0c003517580e2028a6c8c6bb01ea15040c14d65856a295269fc0cb2676199c05a49b9825e04a437a94588fd3192c3f3c6d30e9d1e7615b94fe820b1e740824793803a006cab346e3885234fa19fd3a5184e4ebc6608c890fce1b8cb778b99062e319c51686c30c9604043a886a50dae495c65a91bd162e0a4c3c9821d067e359493c46e3945a3224651855d0e6a1b8c38283450fd2325c28683852dde2e6418b8101137236449fe8e4c8fd3322451687e91c8704045cc47e999461fa464484bf145a1cd43f386c3275e33049d28c270e0a0d141c296ef17320c5c1e28b170ca60a4c721946b0fc20cfc10e917505920344a1a888a9c8725dc4b9859b0b3a364465a8cbb0216535c07486d72a2d1fa66448ca3097e1cd43f386c30e0a0d143f488272dde0e145cc8e4328d51fa664484bf145a15743f386c3275e33042728c67085253ba3f3cc890d8628b49d78cc1274a309c39f86e30e0a0d141db83852dde2e6418b810127c61f843f4882f0fce328c39a855d097e20ccad2947d0b3a16646c88c970e9632ec37f95da8fcf0edc64493a5184e4ebc6608b990d8628b4b77831727c61fa441787ab0fce205c08083cd162e319c2b98091036256940af8c97230e31e493a8cad0af2458aadbc0192b1f0184084553d8bd24b3aa98c23919751c4e1e28712a9df46ec65a53afa75e28b2a3ec6e30e0a0d141c296ef2c4a2e6299ec2992679505e20b8482a7b3131493453d380d208329d7d3af0aea32229d7cb9907920c5cb7786bf18ce190c3a3889d0fca4f8c64453a583020cf4644539b82d2155ca6453858ac24f4a973c669051e0c249734e838cd20a3c1848e83058d4b9e97382f8a6ef0ef45cc525f8e7e497a9adc1992b1d134614e84d0a5b31cf4adb411b80a6046a940c6e7287d49e636693d8a4731ce49cd51d98c625852715c6cd2471366e191953c922b19049d747d5879a49e2109c21312291ece36591d88e2719049d782231b35060638286c30e2606043b981cf0faa38ac940857507864b64992831d0f66190c3a3889d112e468c6f98b4f2c122d5a3d9c7050d861c4c0c08773039e1f5471592810aea0f0c96c9325169231841ed87b2a5b34c9439e83450ce62c8c3b187690d3a1aa41ec95eb2df60c24a95847f2df14a063ea8181238a0f6471587412dae287caf591c3877a27c2715d4810fab06043ea83c3067a58743618c670c861d1c44e87e5270a2e626dfc63f2bf51c566df90d11fae069c78341818dc61c1418e87370e2a470c0c085132db24a042c28a2b0cca463c2938c951d3a38aa940c1810e0a19948c7852725024b649ad84bd0e261b0c371831d0e6e4c948e283d92c82207c41a9377156e2b1445b93a51572200cabd815f07294d6e9ad8abd29de2e2a9adca1f2cd2274a96cd2810cca463cb6c86e3063a1cdc5919325238a0f6496c935b0b3a1ecc5a789b902022caa3d9c6e30f654d6e1ec93251646144c39b8c9116ae3a84a9852d98d861b8c18e8737144e287c4f68891097a1c3c3f652818c960edcb7987508f6737cc44888050e1e1eca8e1c7150e261b8c18e8737264a1d0ca408a2b2dae32e464a859d1c5726e40808b9691230c74b308df28e8715e43a1874f2d621a7494047438c3a188c3b186ab0a891c56361833d0dc61f543a181810a2615a46608c672dde2e6408093850fd21fac417889109ce1c5420f84290bc24b3c65a4743867a1f543898e2b198215cc2bc93052a7610c43a18429196944761dd8b989c570cf463347438e0a0d14b77838522391c4e3a187130e82129c361833d063a1cdc6518a2118b60f0ca4086430e8e322c44e84bd2bd64e941ec929719391d0e37186c30e265bb418e874313a6470c55b4743863a1b8c19e86c325b212fc39b9325164647141ec94171c561d0c50c8a2713da11d4a3e52d9945a319c8e1c3c326b51c4e38991c329024b6425e8c8aa5b34b64b7887132dfe5c048e186c3063a1cdcb8156f18e262afa96cd1c3264a2c8c18e87132de25bfcb8086c30dc659043f7886316a24b6464e5703acae200c9d2932519395c061dd8b8cadff2884389c31d0dc6)) (q (ReplayFast.packedGroup 6 0x18b434243f18cd23c3a013c3f507e23a6c9308271024e1c0c1c68027276d073e0e78d1ea85f1dc423447bf8f7e56a465453b782b6055ca8081ef094613fa3dfc7bf197a1dbc65f47bfa85e1efa234c1cf18fd0a7e14f81712a9d009e013870306420fd468b92611d36049c0ad93b702e205b4234550180d25402ab0c47508ee3152a80c15b2ca1524e06a9590a7f311ac48d8530a54711ac95153b787ea49840a9815b004e3a6c13887030642345c09383b527f2586c14f84688983073c65444698e06092cab193b68877403c8a384db22850fc61fa802706421f2c9308e9b04e211a419083f529261304b1c87cb021a0fc42bf93ff0876288c64c9691171d10ee1fa83f1098258e421d85558ede28aa21dc32107ea524c1f884c12c7210ec258c76f194110ee19083f529260fc426096390526553c0af93ff094e10ec1db84bf0a6e21443d6876f09622e5c63b86d10aa94ffe643876f18fd4f266eb8a1d1bdf37bc63f4dd7adca288c2ae8c9889833a6c19083f5004e13043e5926104e211a4a4987758afa1fa22aac1011bae16340d644c187ae10ee013870306420fd468b9261024e492c90693c90aaa1a8c38f850287e3130464483f5087613041f8963919810fc621d84c107ea0c843e58e9b036a0d141c78a552a0255840868a2d0202330438293ff0eea32d4459822310160fc47ee556189822c5aa80c4c117314ffe2fa921c8877130421d53f9a2ce5ccc12853afac1a0eba4cac023049611222aac16d02e2009c74d83f524c209c41d3829d2ac659da260c3f5293d10ee21d8c8889630fd493083210f96009c74d82710e06345c25984ad00d910ee1fa9261293e2e642588e9b04e2009c19087cb08d232b4a498ca30e821c0c68b855518f210ec260914f145a15fcb4845558d961554b34863d196a3a9c51685091bad12c61db83c72a5a2c5a234c1270e06540428d88a70d46132439187d709624fe2013c0270f6211a43a089c307ad252e3b6896688d33a6c1fa926104e211a402d838c88d323241fa92610e060c8468b8e9b04e255840af80270f620edc4ca837312da2484b1c86d308d2257447b82230d9e252c2ae939302025cc4425499587ea0c84a49895488d3016c02c800f0c9e11a245cc771039e26522eac5691bad009e1fa8e9b24c209c402d838d07ea1754a9683b72c7255840af83212926252c464892112da4ebc9ff86a3004e25743289626804f22e4013808d12894ffe1fa81271d36498413890d50e064ffc38f85008bab0fd40938e9b24c217544a588c907ea248408088f7078a0c84a4989550aba0f5caf996788bab0164007827104a21754abe55f387ea0c84a498582aafb17b4abe45d58da6514428d85d52a0155f69d89654aac301640078e9b07ea49841388321024e459c12881eb28a207ac02c800b03e202cc222859509fd464eadd9192a9db17fca76553f9602024450552398d3a1a8c10f51eb8b1e59aa8d3c6fb098e087a4ced745234d0936337824d133a48e2796d53b234a54fa6b0c5ed2be5139e8e8809f092d130e01a8d608983049c1fa954f2e660a7cab090132b7109962148f2c843f010c0238506811b0404b9488a10f5606c4046808f035a2274415889f11f61b2432184292a2249e498e84e704ca116c10f84c1098605148f54f3f88523cfaaaec1752afa1ab435c955c839b0fb40e657539296253c0365751813202743268cdea6df03949b7574fa2563ce40d2900eae9b040476c5545a4fa551416f4e7f863239fa99fc3bf267d44e6a7394508ff31fe49095133a266401426d9138a65711d499542dd8cb60b726cdc3df2bd516d66cd85b50bb15d2e0809016ae9311dc9ec929d09355d1e0cc8f2aada306e47d253ab898a5b449d5839b115259baac0c4c52b013e267c484b8ae8b117c225574386321b2cb5f57418dce1d7a909c6eb2425584639e96110a995cfe239949911595cf6372875e91231bb44485323897e4c8a9a0c3bb02d24d02346c68d287d1a1e34a86870d1e1a5c8c6573b8b42167c301468b8782191414388071142158c0b487470d160e622afc63f0d8e157c3a356b78b361cdc14396b6ae73166c31f84730f215cde06b9450aa4f11dc3c8499d8bbe176420b952685bb0f6c6f98239133a0b72755c31926a20ef43658eaaae6b09e41175733864e0a741da57318fca0d0ab97cf9d215a06f482344138c9252f492f92e308261a94a5d52138cb2484ab96c47f08395cae368810106814fde08594d727ed5ca62bb864326115c9eabd867107421da2ae3c73d2b8d202634c869107c62024916572587ca1d7ab48c55d2d215c8e0f5807f03dd5c8619f8bea955b2aa40c08a9c95432ab40c08aa0ae3f2f940c08c20a263400c26e913090871964421571da64a2b12b30c59b2cc14e562b49394ae3730640c08bdcae3307dc5105717984a06045f4571598664f6461d555daaba1daa9acc3e102d611dc9ac8805109a14f434c922ca9e30284a78926aae27118c22456fb8b365beaa38c63f1c561594a38539f8c9a4e7a791c7371e455c460b08398ae1f12fc95b42a7854e2c5ab86c68501b212e2420c6a30d3a147442053078dc24c1ab85c0cb05ce5932743c1d51d0d5c260fa808f035d42be8578f2c88c3466490284611b4d5c1e1f183e9179d5c163b68ac8ae07160c79857018a26073ab7fc85922b6) (q (ReplayFast.packedGroup 6 0x10c0228d5098a736341e483bb18a5363653d83bd142d36166b7804917322c5c1e28a2c9adf2e6466083c91459215605c8937045e543a2a5cdcd1b5a0d2c6e842a7817216842d282cd04ae152c20482a71c3d152e16680b90b420a9c2d080b90b4a0b3412b8e1f081e35bc1d080b9126e168465d859f196a08bc35486a10e4a17843e4886310aa1dfc2a58b17122a2e622a5c59f196a18bc35a8049198228b45cc863d2612153c2b1854b194535be31886b70b4a168c1d9817102da25dc4b980249aa336cc1a58e1a999f257c8b3422f845e02e4313861f0d0a09ec6674c01988230049d28d26999f1aa43508e3d070926c6a758d8692bf05b40b89222926f5c8465f42a7854e2d72495c6cd1cb908be341822e854f54c45f5422f845e17fc15387210b4202e42d2827f04a6167c2d184af096e10bcabe892b126e477c4af89b1138e08e45f549c78b4232ea4d8c92b16b9257e7138e232c3a363249bc0b90b42010c49b89c7123e242c11c89b11c4e36c42758e249257167c2d1822f0bfe0a9c313842f04fe12dc3188ef923be1c8464494d31d450a9e65682a70b4202e42d2827f04a6189c318892b0d060bda495c22f0bfe1c8413f86310c4e168405c85a504a60a9c34182f9019a3be48ef892b276e257a495c1dd23990e2e6f4858d1c710b0e61383db17d50a9e11787210b4202e42d2827f04a60e0c0ab8cad054e0d0c1618b5c868702e45f542c38b4254c2153ce270b1a379a117c5a10b3e09fc05c860300d20e2a05cc2a70d52189c30f82c312ee25cc05c86852cd249da05cc2a700922c5c4b989770b3e32d42d282c30d4236dc11785ff068602e41c08e0d0e422e6448d80d301ae088c6568e090b1a384205cc2a705860d0c2ff892b00922c5c4b8897512e625dc2cf8cb50b4a1a846db822f0e0a0d143548727199e053c9578b9929da088c05c8e0b1c0a379463384251c0647ca667c2a70d5217840248b170b3e32d435b836b285a0f64af983f3184e2e644d9c9152d26518a1a1c2c30bfe17842cf8cb5054e012458b864112e625dc350861f0ea20edc3548b99068653b470697549303384c462c199030e36123efc27d2e750b962cf85a52a9d0b0e16196791c8e0a9c024859f0b4a32fc65a82c32cf25cd458b864112e61aa435b861f0d4254043a7827f04e60da41ec8b9904463814b4d8711184e38448ec858f147e28b45658cad03ee3792161c2c30b42167c65a96e5054e012458b861f0d421d44ab1961a858709f4a8042a785ca0a9c13f950105860edc660859f196a18f44b98977054e0b946a8838129da1c845cc8343096e23148ce8ccf162d0d0e1808311061a2c5c5ae8223122a0a144d942c392e633044bb859f196a0a9c17287df29e60e04a768b9905860c444c042c385ca1f7c5cc82a70e4225cc4bb838129da53cc660859f196a0dcc318861f058612dc58b8343199f333c9b447df854e53ec17242a799820a9c1728d510b3e32d458b94f32c350a9e4b987df23b20b945168d51054e36ac7258dff033206146b794e91bc51f7e6138d5126ee0f4c73c42a7854e0b946a894f31c2e167c65a8b9904462c5c8a78de3006647645658e4b21b237fc0db8dc6854f0f4c6a886310d6e39e415387df0766516e6609377184d0a9e6a882e529e6385c73c86310c3e35bc16482a69cbb18f4a884e099ab237a41528de49ae336a472e83371c29293e6d68d75037a372228bc27304a10b964b99757149e0b9470485171aa218c430f8b9907a60f5c8ec82c51596516c86c94e11ae2250c07694d49ae328b40c281b928ae35c2a2dc6a90d6e16842d2836b285a0e841f9825104e637fc6e381b71bc538262cf8cb52e623302172c2e52eae354486c8e091731384e7098d869c131a0c97c4a4f8b42169470482e501aa052ca2d826f04a20c2452783d527ae39ae0e98204949f3824a2d85a10b4a09bc128830905ca293c0a580d50a2e3544318948712e601b466086291cf23914a76846f1cd61c4465f545b9c120b940a586a90d6e0da40ed93c49c8f0194031973a9c13145c35486b701ae391c7048e6106d9382630f86270d0a11b4354859f0b421a84704827302b21c9c3014e478a2e1aa435b836b06d2052c704c6270b3e187c2d0868508da035c139945b0c0535767188e05054a3572701c26304ce380a6cbce091c8e0cdc6cb57578c4e187c0fd94f50d095d5672c82e4a4c31aa43508726860b099c06283049aa31aa435085e124c21c946a857318c62187c1618b991303260458b44f98b42168c27c844a9aa3167c6a885a12dc95c4e0a58204acf3189c30f8684a4c31784313861f24c21a124c0c3c7130146764bb8973173253cc31e83730c62187c44f881706862c5c46282c51c1a022c2568c79286246746334343913a1f9444f88fb0d8e18f41e382231c2216cc1a1961d89b63222667cccf2c3a296a930d6790b425b94b3c859f1aa316849308d50adcb32ec2f18cbeacf3187c4bb804f2cd159de0fb8a2cacd30dfc06c8e0c85cb1aa435b85a10b4a0dac172942cac4f58442c1561b9732088c70b560d84462c5aaf9c27321a955f62d085a32e25558e2cf85a5056a553e13a822e9c97392c8e7550f8d521a84392492f8cda1114a8741cf839e32a2472c92f11c95406236973aa76f28b47218c88a4c332ec2f18cb49e1f146c9e54e9b8c4a) (ReplayFast.packedGroup 6 0x5284a5287e7076e24e42bc88c90512186c4aa449d9242192c45c89090e72017c3b8896729421b4ca5287e7076e127449c896107c6223494888b1116943561f182892c89423e2ae926a9fb710a4ba54f0d806a00c478680331fb6016c02c88c9041a06648474fe38da61d426b0c5430305127633185ed10ea1bcc3b28d6105621c8c8ee858f093a5c326e2c3331b893df608095a4809f013c70b4f3f8aee5afa4a5c6631ac124b63248f3e809f252c49080370d5e1d04027895d0c9a251449688f69e7f00d401b96ca9d1b0c5c7234e798ab61b2432191f710b124b621485711259399625f947e9c0f1b34364895d1baa25b24e1d16d0fc122e645c89c311ed22e645c8944933345f449048b99c2e22e46ea895d124246f446448b99c2e22e401b896d13861abc47b895d128a123c464479587be0f043ca492da6d222048be48ff8c8e48d247ac6f30bda1c8a45cce07129622e246fc6490b7522e645c894491831ba44cc48bd9baa257245cc96d1c2e22e44b38dd512ba5bfc4aa48b9917222f42b988c89173381c2bc88b8917b37544e1805b00b200c401b805d00be22f447a892d1e7e230245ec033006a00dc46f842921d6405c11181011179237e019803111fe237c04881011dad398e214822321d522e645c89669cbb136c8aa4e4f806600d487784db1fc5392e32485be9c8f166c9624e459fa63c0c0c690649c73190c9704e33838640e2713d0611efa40ca703ce07258e25ca712d4cb0a6d388e7ea95fd20cd387e2ba95ea9c0f381c4b94e1b9d9a3f340c38fb89c27050c7fb4e079c0e384c70bc05b00b2017402f97529c27259c49c889b030224c2705c439240d381e8d789729c031b3495b4dff8892141a6f3c703024e1404b2886b92ba9378e18c86d10ae2190c6f14de5885245f26f1c3bd25120e526eac6d72da9374e02280430d721aac1b84dd1808a010431b862b05fd117632585790fcd104622e841091ab05b41949166908b033422f84a311aa1122173c2e7055e21142e982e29b9f2d746e6c3e5167d0c9639c92a681ef0c9407b4dc78dfa487a6e2c337201136ce31f94a69b6315142534dafa9f659e26d6cb970eda2e526d5c2b707ad369666792b11d4535f66be80c11ad935f605e94571af9365e374831d275536362d085a31d51362e11d81128f1f11543c7434381960d0a6c2cddd030a36926bccd79031606247374d799bba068c6e94d77807e00f47124d758286393a6b9c05304190c0e13f91de80e301c41814d6f844638526a9c0d70409354625e84e49a87033c17e4d1d819e05641024ccfa3f23a32572c14b1b1528d66c38df9034e35624e3c6a90d6a26fe02180470a0525ee1698302826711ac099495f82a253f2213c427012d170e30f94ce8a971404283846b08910dd62d085a32e89024e13782e721a901ce03980c301250d1e06b971286870ba451a42f782ae56c2119c0c9239d08be0ab93c4844b326c1118b0a83f732c43b88ca4829309cca8041298b8606dc0dc8d72817302e41ba812907b2152c0a48b5d04660d0c31386310d6e0bdc56583dd184e25ec1d641498a9604a41ec80b916ba052431386310b42472c0fd82f6829308cc6b78343025202e4318859f0c3e16842d2822f068e257c7038e1b044a05224afc95f04660f4a117c2331ade257c11783d31c89257e2a58b5d12e61ed22a5c34302520f6431886b707b60f9c5658c2712ee25cc4af83b486eb07e44df967884671694024859f025208cc3508343045e02e4354893702921c942f08e051c2e0d1c0fc8e00854f1aa435087250e4e0554a76412981722fac1538b5d0a960dd44bd8128937f16842d2826f04a51ed63da80450c4e18c41fc89bf0f69250e03a83028a97152c5cc47b58d6e333a2f2c0c905f9170e6d781c31aed152e1ba81290b86152c3da85e502be1aa435a86b70d422b2c51681632c22328a3dac54b02be0dd409486310d6e0ed41e9454b8c62189c2e18ef906ea04a411780b90b42152c2f282f705f637548e589431b2d17961fc83d28a9718c431385c31df20dd4094822f0172167c2d085a50f6a43642a582f904a607e4031806704b2041c6e88d751b9e378c1bb803907ae081465d8cb5054637242f289712829152e4a18dd505de152a4a1c0330b4a168c03f80e700491ed62e18375025202e431386310b42250c8e594f505ee0f4c1d087b51bc5250e1ba8129045e365c4a1885587420f4a41fd60315ca277a3dac5e110a91e5618e82872d7d170e1538b5c89f305646e243758092167c09483b7045e02e43548b99062e32d449b8b170d9e190493b85e1276e58820fcc5a10b4a09cc12941298d42187c15389c71b0a398c3a8812882932e64b068cb4825308bc7228d511aa61bb4313862f0c621adc2cc859f0c3e04a41d98b991a3a4a146608cb5194628b431e85630f6612fc6444129973208bc72280b90b4216941ba83770292386c129825705de47248e580671af238cc12d81291b6607e40838dd283f301d40e18302825303940944149845e39141bc83770172167c2d2834b1b6607e40948067029208c408141f9845e3914354859f0b4216942d186a101ca03b40818dd329ea08c473c806b0b863994224844b09f2048c8c3872915de350c0b58c50825304a40da81e103b607946e98ded1af202f441f87950f6a07e408480dc9aa3)))) (q (q (ReplayFast.packedGroup 6 0x21a632c886891230f6c44848e78da2239a2dfc0cd0b7d016e23e805a922f0ff4aae491389925a32488c0bb22e9243e0ea94b4921b054c0aa872a89331be424c45c78d9a171a3d9c7310f6517be26285ee92131584ad649038dda4a3a480c55d2dbd23de39894c683a30fb40e848e786325ae2472c6d127c5237e39a8b2691b71b14a3548d38d8a4eb2463c575263917162e283cb07922bda45fd3b92bad22f6411883886d30dc41b480f12a85185e30c86170e6a12fc991969c91731b449fa48b5801605e4315847b2c4521c60dc8f6690cb25dc4ad877112d6256c3b787e912dd21760238043098e530a406c1c1037e3da23f6c85928f238aa397c887253a22da389c00b053a50da383d1cb0bda536c52a46df8dbe5c04654850b15c11b7e56b8ad50a222b6a335c5f110b917260058d94822b06dc08a45c5a80a27c22dfc4a3016116c6089880d07dd16be21c941a8b4f1714432849489ab002c3558723236e09fc99744d386ce4e8c1b543f78016592cae342fd81ae0bf2160c2d305a243ea081cf951f220b3c7d140ab89da1722044c01d0042060a02fc0cd28810176463926e80b70a6c055808880b3194c16082c7042208c201bc00b006d013e00580d9006f214c4278724806b19242fa95048067002c021887080631b242ad91f72aad003e76e81bd1d69003636583bd2d99002e490804f12e6017402d8707071a22e402c800d001e00d401b805f00161cc4365890912ce00c42f0810312ba192449685bf2ea609444b0869d0d4a00cc498836d06d25204a2e40338dbe00cc01b831706f21fb411c90f709aa3f9a081c9670062017402f85a7264a180a018c3f712ba18f42d780311272134cb24864d2d3623da018c3f712ba16bc33288b9001e0174018896111fa4f04127403191722424007805d0b82094408180308b5f22e4484800f00ba1be437e825112c200c649883790061134e45c89090cca1cec2d786f90dfa258449883db09a516be332873b2c9219ac269c8b912124d4414483f712ba00cc01a865b0bc64be44d988f70c7a166c398880511f621f42d8847109a618e41588e9a87ef00d401b88de82071bf41fb872e8017002c4b6403184722402008c4bd1c8d002e490800b0b5e5282005c0110e26002c02d8031006a00dc02f8531116a040c19c90e121be3c2c26d81a511a522d602d805d0719040e005805b00be14c40088059006601747fb89672e025d4a008c7130b5e002c02d8033006a00dc02f837302060ccc19a8fdf002214c47f087111c9e266a008c5af00221ce436986f10ea249dc311862528a91c4e2d794a10e2616bc00588b5066e3c3245ac7130b5e002c02d803300be14c4801871112cd1c4e2d794a10b5e375402d8033006a00dc02e895d071a443486d85ab0446134c47b86832b3d19ae99289608b5f00440058dd500ba017c38387130dfa16bc301866b0e9a487c332970c8cd7003c02e88b90b5e0944389866b0e0e24e445f88bd116a23263a78653079d22d6008929b00ba22e402d838d0d4a58cc45a8908917b004437e805d00b60e3400688bd0e9e1a941b6945d06d122f600886fd117922fe007805d1172094400886fd00b60e340068ce7080604ac1b686a50e9e22f630e8762916b239c4aa935912911c4e00893250cd6017438383b70022375402f86030c9619943428301117224244b0893912620b7614482dc8cd7017402d8707071a004445c800f0e261bf49e0832107ee19aca464713879a1c1c6ea85af12ce25744b088c9124224c447b86c50bc60c5c1bc87128e0f546c00846c18d9e4e5a2d7d3250021134e6e2911306723ff224ec28504460f148c04011809e25ca005c739009e22e4005801109a622f42cd864b0fce153c2bc8707017224744c3849d136a18fc39a86c1095e263c241866123560a0c14286810b5d1b0645e84d3009e1c1c4c3864b0fce15e44da86c10d9a1784715885f105e2394b1248778472484a383d51b09a51b06269804f2a36267a269c8bd1172016c02c805d00be134c48c88bf1172013c48e874312261b04a40890d121e24442b991b1097e143437c92b70bc6245a269c04f1172003c01b805d09a627244c1899b085246c437c86fd04a22704499823921f9134e70b804f12e61d0c2cd8dd50e72016c005801100ba017c4a2863f0852333c3258665290214b4383873508ea46c42ac86f90c0612bc34284d309061a042f1848905065bcc4c647078e8622d446d44d3885200dc4818429006600d401b9153203643b474884d309b21c1c1988876920724942869152916b22d402d8033006e017c3a19481124e14b44d281010a1a405245ac04f133e1d0c4c9461b8e6a186a2d7c04f0d0a25043328902893b013c4c38429133d013e027896d128a016c02c805d00be5d4c32588b512b21dc44b387e70a9e52846ea895d093a23dc32088b912120a144bc865f0e721ccc005800f1c0e10a4b308ccf1292199c34285e10b5e51d442f847108ea20bc31c89552a4a0a841d3918712a122d66ea895d093a23dc32088b912120a142cd873300b6016402e805f095e5d4c4a484292d1e215c4cc449d80b6016402e805f1242251424e89592ea622d44b3838d119237544ae84290d9e00cc01b85730202405c7fa85790e1e1c44b878954916b12744ac8dd512ba251431f859b0c9622e4484865f0e66) (q (ReplayFast.packedGroup 6 0x485e9fe9468a42b12f4ae78d5091fb05a41dd954b11f947e626291e4a3ef45b43af51f3834a067c7eb50e58512037a606cc0d1e0242b40d28fce981b43940cd8c0ca3cf0fa44f651dd9e66401c0cc90b4a3b344d480384db22754756214884d1096205c41595c3034a246230dc3bf0c35473637a96530e452f568e48bd507da2a6a598cb47150e0fac5984a9187be2a428e4c3e307b60f8455351a5813e20928cec58f2705464e36783190c7e38ac214885728ea468c30c83929a9b34f46a68182a30340bc0de8f72a2fb01ac0338528a2f319743af9281134a1ba4602461b850e191c30d514d85da3e2c31c51139d1a212a87ec4c5085943ee7f3872a8bab1b442ea50e3a1c6442c19b8ffea1cf150c0be50e5ae8e3ffa71ec7071095367610c863897f7099c5fd439785120f8c1cb4d8b88723416a33884c9a0301841c14cf18cb6597a2f7c5110bdd331e803833721c930367e7819f1d9d301e0d28efc97eb51cc93c4b6788524acc93c4b3b878a0404048890894e7024408085731dad24ce18c8e46925f17a4b4048b581a655ba229c03b2872114c968460d8c221834b4f47d3ae0e2ccc1ef8b3e8f33188c3158cdf1b391d6e14c93d707e6374445a46138b3e1b5435d425da2f20e6a051d6650735001e3f6931922b5001632895048007097400387990146000c0028d8a8aa70f8c9f2444188ea158429a443d8cea22a21cdc76f073510be37985eb0daa1c92208c45f094650f21cdce3d0cc6444c3b285ed12960e6c8be90fb16b625f412482e70822479c21744119b06319465984110c2510be71e91130eca17b44a5917d21f622bc5f486e9287e31dc1738441087a319401a842f0aa632cc8a190e70b5645321cdc39b222645f445789a50cbe1d7c37486e7197243f44a5843517d2309464a8c87004e1544a788ac88737444c8be88af134a1f4c399892f0736197c144875f0d1e1ba43738c0d180e116474b863b2a4e2fd21cdc92f22fa22bc1cd875f0dd22fa21cdc65d0c1a444c1cd8765046e17b4379892f22fa1fd4399875b12662d9c59d84c5063a0d3c43c83730d7a1c92499d1130bda45f440394db162a518c5cb46138aa6399a1cdc92f22fa22bc4d28807181a1ba43af8613073629ca497d11322fa22bc4d28933125e32e25b1c82309cd24ce4578933287e1a3c32e847722261f4c39982892302116431d87909267464c889917d115e26943e98d050cc61d944be823716c6376490a83011b063404663893319e1464e8be88af2326467432f875f0dce32528ced11322fa24bc71ed17d1c79464e889917d115e269474b8cb8a30345f445789a5100e197c3af8693245a05a45395113a2fa444a1cdc31d02d20e6a8bed0fb0ee2201c8be48fd82d223f28bec7e91452192c3f48b95190a4c1465887551cfe308c1e68b13237a318a8bac9a5190545ce36985ed10ea579493b872322c311ac0ad804e91fb22bc40383950d3223f28a9c7711909444e2c387590f7d13be379894b0bda13ba886c76f190d13be21a87230a1213ba87ecc951d2e31da5b3cb631d2e2d9a71ec8af134a32e213ec6f30bda21d44be827d1c7943ee29985870af9269632b973c925f25f45ad48fd9c4a0e5c349966e8cdb209c3f086d10202239ca3284e28be35724ad0447d84da578a222c7390cc6192c31c4245848a17c4b2c427d84fa09bc47e424b8e0219b4af2892f088a4ec412589a50d622ce423e84ab010251524d2d3b1125e09cc12584450e0219b4af284fd2b7204940a789a5202612aa87bc8b90da212f4ae750ef8dea146c75350ed8de21c9a875c07902f5125631e849512d943861fe91c490d3178443450df8c8e4e1286dc201040601b280dc31726d54056365937292c30fa44b0497f8dea526a440c02d005e1b3c2d9452b8ce214aa24ac881005a00bc36385b280e7030c12e897f00e50a9e37584390cb211dc26288210929002e00582a6a027002c95147b580161ed27fac00b27f13f9e00594ec9fc3002c8c94fdf8016554a796c00b1e593e56005933a9f23002c9224f0d80164e2a785c00b27213b76005930a9d6b002cabf4e91801656ea744c00b23493a0e005967c9cf7002cb074e4f80164762717c00b22c1385e00594b09c1b002ca57491b8016246a703c00b255d213e005884e9bab002c7174dcd801652aa429c00b10a50d6600583589133002c44c4dc580164e1a6cac00b281d2ce60059012964f002c94249c9801639ea4e0c00b244d26d60058e0c9367002c956469f80161a7a49ac00b12692696005923e933f002c917499b80163a224ccc00b23a91f5e00587d6804b002c012406d801601b24c9c73f0e7a05fa4c7c65f127126363568726930f014c102496184722582163c2c7052a0a4c0bd49838cca585a4bccb3907d20f8c5e94973810e120a4b6c6c7246d1ace00586b306520c9c149938a92cf146c37a941d2936078422f8da692c3484c90b928092bb09549a982730e55256626684c7089d25563de875092a304e408949498df649224a2c73122e51c1e39a932285cf1c1ca30409381260b9a3cac6450f29003618c800c849b1c041264941877a5d0a49cc6e7291524ce2a892d892631934973492d8c9a3a0a2f7c6ef0bdd22e62b488b88e27021438949278e7e4cf2492c3ed1b99202632f880892431974b92491d8d864dd248cc6cd2c49) (ReplayFast.packedGroup 6 0x4a269d5928920d206447eb5289a51206747e253aba11a40940c290d0a74753746fe4ee59e9642340c390d09d9304f47fc487190e2224c7648ee5034e3ed2764c19503223b22002c22b00093b0e7ac8ec3031a3dc2775c1911dd54e469c890d0a5f7033497d400f8342003a314c62928410396aa0840301c9434ea1a81e89e6f3cdc869529da29a42e2464c8c907a540fe25f8e249f2f3e5c85040bba53a02ea7cbcf97207d3cd679a8187030a3b2a9cbc3bf07862c529cac2531136094212dc25b13e14d660b8933d864e00923d0c3e70f413b1e02480f493bb018c1c1472f8e5e304a4ebc1a92716064482f49d193ba275c4e7818113a1293e0fb94e288df11bc39249458d922512094c129149d224e449887103160684763529d818a4cf2775c1a703523baa904c6d30ea5441e1749208a1e73bcc9ac90b2a01302743ec452f80ae014c2974e2381320afc66f4e1b95762b2473c8abe94b3032c01b48719c36388a160d009253a21c452c41038582040c8799106a72342340db9056a71706740d1818b1f714e1e07a96a2a6d7159c50e5059a06e07247c04fc78ace15446504fab96f62e245b9818117293cde82c8faa800704e4001432386460854a114ef39de64dac798818720fd3c260cb81ab1dc93bce0c481a31de53bde79b854c9aab3554784498193023f1c0cc8ef6a07740ec7ac5385ab1240a2879c2db21e54ddeb8b8c868ad70a444cd4335831e419a06ec0dd06691056b8f8c8281cb039420a45658aca3174b6d8c568acb1594655857118fd15962b2856b190d4dd602b80530a51000e1a5800280bb232c02e537188ce1f6a296c06500c214b2804d29d205938b62a0857e90c30ae44304e1b91263f0c0c38ed68fb31f6470d8e2d2c6a3ed279acee903323eda76dcaa907862b226aad5731e6a06648044981830a061c76d48c5930235644628d55030a355a9b5c1a103163baa9adca2913e20de44fd4ef3833e3bca9accf050326419a9a9d037217e071483353519bf237b40cb8dc885830b04081524987760f2461250b7a6a242dc9248ec903563f529a8d351033e066c0d18ed6a6a356540ce81a11d9949260d4935b1e0942de77f935b1f993f661fe81ee9e1342dc7ec81a51e1141ae7ec8f09031a41aa81dc199033a3b0a813c59b0b3a353a5f6c3e517d93de633982f88f8b188c3e24f659bf631da7b0c64f29753b46015802f00523b42713c1bf20212cf659e8e269bef168c6fb4f5d838a417a01dc03b1eb93d7e01d8f609c4f389c7af8f6b0392409a690c1b7037e4212107cda10046083c6904f61807e00f481d4f5d807a00e47b0426f808a09bc03641ff84d607fa709d2d91c253af60209248967b3d7c7b281c1037e3d72548ca91167902ee75e8f7901763bea7cbc1bd1f2d465655483df15953af606080bd1d793f966108c151cbe30627a9cfe505b63d4a848c13d2329410e14d909105f104d609a9042a67b02fc0618eb6a0b306f482c533b837a3eca997c1bd1dc546560a0813520693ec609b81451f611e3e01f878e83ff116c0ff4f51859e0b4c7a850dd83c245aa815c7d316b9313e32886d52329250e1698942966b1cfc39c876f0ee20cbc62743359b9237ac6c38ded066a063c4f84a9fa132097c8544997866a0ce486e44c18982265a545cb35153e0fa45454b3587da0fac59a425d897e09723ecce1b033e1f627bdc2092a523e1401194ba9edb3dec82f81c3206138b60c781931d91386e7168e1a9ecb40ac83081bd1ed93d7e7b281c7037607147af4f659c4e06e40db8f6480070b440014e33a63a38cc0db8f68a647282c4e9816b14414c768348e331f054c665498b8f03ee27c2985c88f147d0d36169834d00054be60ee93eea5d3060452147a1847210e43d052e793f60f6c4f652e19452060450e52d383065cb4012427d84fa52228b9c4c525d24f627c8c6d51f213a5e36893d08fe71bcc8b9475d82ae035c2e445358ab61db43648e790eba14d43c288a1115e1d1c4b686052e821dbc6318c5d18b243bc62f45358eba39e425f855b0eda1b249c9853502c618243088747112e45b44d297412ac2287c5138e9718c51d7673c876d18c61fcc364875d128a0c541f283eb07b239e42ad92d3112e49649c9815f02c64b9c97093d5179d4b9e1f689eca5c34f5c50552d392da317a3f9c6d507d639e42ad86c9097e1abc2fa841f0fe62c0c969889d1056138428487230dee2f5a3f9c3ed29b62d223d0c0a10cc249f4aa287f30c321e82809c04120254b660a08145028e3f2a158c2b105720aba968c0ed2a854b1e0ac85289c6706e471952c5803e006415046178dce0c6430b8fbaa56f166c11195689c0312f470052b3aa0e4614ba041138ae63802004c00902254ac62bc92caa55f12f43779370a55b1b3436889f6a40f10e42168835240d3eee0b4839925322222776cfbb20c2066477652a78bc2574a951d0bf201e06148414217842e094a94ec10f14b206dc0de8f70a51f20fc55a5289831606148124c058dd21b943738c04a50b06340c38fcea493032c0365245a48a3d2c76c81911de94916922908d034e3f12922c18d032a409291fc6e525bd48de2bc8596a46b205c245522f8aba489a139c04504e601b2916c1f7272a058cad98850934f07dc0b089a72e211a6e34d972aa44f0c6425f816929f219b2911c1f72805))) (q (ReplayFast.packedGroup 6 0x1b4cae383150c9621d4290851f076e23ac5d58ab715522b1430983df07c62a745448db7079e01b406691d08c271b942ce84730cba269441288ad1152027c7c3918314fe57448e88a888a6b1cf433391870b963ec21b0c6f50da6571c205840d06c236dc33483cf1b0650ec49843f187e2028c263873d042e1bd41db8cad19562b04364856518ba5a0c3218c6f0e8e11cc44f8897102e45b49bd8be10a6a307419086131b7e329229ac3e50d0e45fc4d28b5312fa329a258c473014239dc412881f0d2657621f8c32b0ede4ff410b8207172e1ffc56b8a2a86572e6410b8acb040e4ff451681f715ad028e19589450eea0cac05184b11931028e10b80a306560edc4de8d130a1214d41f889cd0cce31948ad8d8319650fc6248962d0f0a22bc1cd937b07da2fa45ad83f127ae37de06692cc9a271dbc564432b99120edc3ba832a95af04047eb457b883e1aba051c217076e15ec05193ff0c9621d46fb8c3d1a262b5c70d8d1a9bef37dc3258875076e2aec60b8c831c37195c91f4df782fe306c55f820714425c640b090688147085c2bd877501452eae3258ab911d64e2a051c0a319320edc4deccab0a6a2b02051c4b1076e2eac29a89bd014631925d5ce1b156d273663b8535157126f656483e5184915ee64482170a421bd428f83d30c9615ec4bb93e48af71fa42a7864b10ea0edc5658c27195a328c65d958310a24a448b78b5d0cd2360c8d58cb4865733046518e7918cd085e10b873f0656131c0ba924710ba22649ea432b865615ec4a2c77527fd1fde3658baa8af71dd41db85090af612a43fb8c6f18ba32ac64c86670c861b2425f8747113a20ac6c184e1085232923fbc217065615ec01387f722e21dbc5f48ca118ca2d6c1f480a28fef1dbc63b457b8656085c01383b7128a0cac10b857b0952009c32688750fed15ee19584a90af6085c01389bd0eca252c2f68d990d5e295473392a9196525165f08cab19322e3c3748317128926f67e387f7896249ac425876f17d232e45cb86e90b3a0c5c383432b99121dd43fb85210a3e0edc1eb864d18f2199c259832b0d091fde65685090fed253e2fa8eb88fef28b465185d51731134e0f783a103d1029633480a52739118624094290f890cae4de89cd1fcd085e29086f50a3e489c1e9864b0fd21b4c43a8461129e305c2be95c71bee0cac63483cf09a6315c2398315098e320c37286f50bc218042d3943b086a48142838bdb042e043c1ef89310fee2d32230c3d30dea4ff436985210a3e4fb426395c7043e0cac8ff84611bee315450d8c71265a2e1a6fbc64b271511861e993ed0a3e1ce437a86d32b8e0cac325887527fa489c1db8491079e1184269ce9b0e4a4e0c0698213058911868ff93f909221bd4ae38315098e147c2f087210c0237dc093920508c210d47ba815f27ea54ac40296fd09a537dea1d83151bee085c22489310a0e1f4c204810f2022451498e94038202203a9fccc1316f6282c60f932d88524cb29fac65d1046219ca4a87dd18c14fb63ba83d2a44f148437a851f191228b46568977184e15a41e9864b0da621d465d92272b8e0cac65a91ab27cb31e49c5c66709663f9c34251ab9912319c214863f0b3a1cdc32c947123564f942f0828929b62d72195c6f5006a1abc195938aa7cb319c39b8c89162e244414396611969489e3698cad191228b42b486f5076e328c9138b98a7c7326462e915b19494f5638d91d280e30b4c03853d18aea21cc4b68b0ea75746142a95329863226ea98fc6e51375244619786d50c92244443f93aaa343006cb2349bd8bea18042f08fe7137a24ac4c44dff8c164c22488c0350daa1abc98f93288f2f19bcad74095812a1e5c4884a59808229622ecc5d91bfd0bae0ac91a085c30b841758638806f1ce437a85210da603d401b801303054f06a6081eea773434482b81bd1f514ede95e87dc8657048c093832aa1eb43d41e7502b94962924507833d13fd0b0e3e982c320554c764f689fb0fee289a8c0c21900493a0e2408e829b7736ec8c0931ca07f05ac81f5359a5d615fa7d8c99301ea05f40bd83a52b8d3c3e03e9164822b038408a4e3381da4fb2234c46919511ace35b86b286d31ae41b448ff8ae623fa709d58b2169224e0f9889282db05b49ac4551827a384a12ec55104b936ee0af8e329ac30f74b7b47f3810e358209bc64b0fe5045609b811492ff1c846dd4799827a3ec2319c6330f3111162d084449227146c4bf45fd84ee08b224ac6f51e1d00162fe800488f311e4489408d892a023224cc6610931013e235804e8827167c209483d8cd220f2717c3f31c5d169e32c85a69dbb1bfc76e53b187da0f945984dcf9f9a05fa6b4c18b030e35a24dccbed17d52496a4b89b887c3373c49283e1184d4eb69a19450a7571b542fe8724a71b09e410d538ba64e366428350b389760f3a0e7cca9285e073a763c739079a3b1c0c14fcd8e7e4e3276fcedf034e3eb278bceb7034e3d3a772ca232db228725b8c2d11e2d25e685a90d103523f5a3ddc9790f7631441ed8c108f7725e45b841fd8f7607f24ebcee513ae062c0d08ef493af41a40ca8f068313275c0c49069034642320c4c189032e43424ebd0b52102062c89e43359f9a0cd44eb8fd503123f0a4ebd38b032e3ed219acfcd13ae066c19a4fcda1663f349c59004a167275c859818520fd) (q (ReplayFast.packedGroup 6 0x1c5c38d828304320c549698435082207bc1ec8c3d176612f45df8c49022630b25dfc399100a468c433866d17861f745df4bb399b2310c5d991931a5930f668f8c3d1a364edc1cc5171911e4e0a8b7d4b9111e4c2c0ba8585286a0f4c85b515b8afa50d438a50a1975642828a0d13123b944ce8c2839683fb07f4868814322490c1e183835883fb442489281fd21a144c68f98f0703363b62886d3e90fb10c9e14e832704352b5e535819915ad43d62ce88832b4e1b9469850e98d6e0d64b084003817e000a84ec32129453da660e8cad07c62d4a795c6dd2335388e83e8fff031a3caa690ce2301392ed639e86230c5655ba570cae11a4243025d7c79921223f4a289cc651942221c64a436386c6332c2898cda951f2a3c289850b17692a3e5d38511175d2a165428a8e92f725ec7d281c51ed117de2fc85f700d9425e2329326a10b31a42858c6aa09f010c0a689b5025d25ee0e38fa480eb01d40e3897a95c334845704fa59f4a42140e1904ea0bf423482b81c52295145e2f6851686470c8c0124faf8dee1c9c352836c9b9704ec0a081471f5d2f561f38bd49b870f9460941159d3204546e145bf8b7e00746e55059a0b206ecb685059a10a07047b94d21a0b234848174cd18e3a1c6435d43638a22142c66840ef81de0d8c0985059837606dc8274f63837206dc7b1456b8e7a11ec2b58a8692a30d244a8503595262b241de8aa8a0034cec7ad4f939e0e4cbc76241bd9f4a413c0de90c09eff0c649b14b31966244ca488c91120b258f277fc72b0e4e1b54a364bad9dfe065482f4b31a262135c26c900095db40348a040bd817a42747bf90a7206a000c84b4ae1a0d2071481c497992f2066c81248538dce1ba450040c590a61caa05ecae1018a02f47c94ae1a13a02fc7bf4a9195222cc2550cad515422b820ffc14703fd27be36486c70d962eb21e3c46508be10721e0c3c1078e27ba552caa515d9420e2548eac9d3f163474f4c038dce1ba4601504d8da6525a81dcb0f08522c0a499c7371265404e7d88c7b0a26324a7f7d40928162bda7f5c3bb170d3f1e18c801198ae004462f4fb18a22142c6424fa39956288c7b3c3c9171d39de9888d509c4f389c73b4f578b8a28ac58a83c5172d3d467f387229e3f01a4b5d4ec18522009275ec0e72d453aee75d856f0ad2321a75dd36b14553ae639e92629cef45642c690d09c4f16242c590ce9c371e141cd4d97a582365c5f44ab3a022446419b90e8954f3e0c0e49038951b2bbc55a8aa703022b7a543c64d248527364e68a78950b2a345428181150d2a96559833d154934f638a8e3525112eae7f781991e3d2dc681d8f80860b24dc60d8bdf067a327a0fec305018a07f252cca591fae3c1c0c6906895af2b5c16782d31d752b5e5b88ec094d73d447f582d11ead296652c8fc5030e3b6252cc199030a3bd24e6ca5b142e060450449bd82b649c24a2d0572bda423233cc6791591249633491f10d0922ee45d9352922324440df81bd1f45244682681c11ecd22ee45d81bf036e420a45dd02d03764132432ce271f651a4e33384aa8183030484f80c31e09030606280c11e3919e63b98ac687ef2f641bc8b8685d70de444840378dea00dc35a821f05d50e8e00a80130082010c0be88c5025222ea175c03705d60e8c024862f0d6a1adc35086f5079e0fdc2a645f18c5e0d648b243a385d600dc2be85c285d70bac28f8037076e16141d1918b0c4e167c30f970d0bc231fc6558ca5125631721d1c2eb006e189c8c780b90b3e14249f193fe85d700dc66786270b3e463c05c876f190e32cc2148c6481471a0c39240378146148437a80370e7e0bac369864b0be25a94ae392ed064e0ca41d187250cf218e4240847f10ba00922f8c77505d7028c290851f05d612c48d3858510c912c610b83d685d7028c25884a90afe148428f82eb0d260f5c18782171d7a17c2349c5210a3e0f5c47582168be3010c9dc4535897e499227ccfa903724232258c0370146148428f94a907ae0c3c10b8ebd0086134a01bd51b006d0fc60b485f0806f028c29086f50a3e0f4c36987e914b213e401b83cf061e0c241888217081a34f40218fb106c32cf447540378146148428f83cf042e217428f852101460f3c10b804307a61fa4369831109f21bd452c803703d10cae185830d00d9085e187831100d9028ea8d832b18fe085c1f880a3040e192c37a86d32b8e1cf419584c70a42147c1b083cd1f9a24941ce89110d26251464443618dea085c05183f10c961b4c29a95c7065614841db83610d262aec60b8a1d18d2488c5a643f1865631fc195910d19110cae05182170a421bd428f83f10c961b4cae38535065612c41e6839d12221a4c535873316c231745118c6f16a62e3c5868613194912c619586f5042e028c1f8864b0da614d4ae3831510ea0edc2588ac11446329c60e931f18dd12c6656832b8dea085c05183f10c961b4c10395c70e7a131c290851f065612c41e68fcd124a0e744888693128b14844a28b3d00823f7a4a2c73317562adc4e98a8914fe2b0c549865d0c2711cca9944b18dea14841f8864b01461b4cae3821706c21a4c195861307c212c2349c8750cd21a14300901323a243d417a44b1842e028c1f8832b06c21bd432586d30a6a184c10383b70d2612c450d469383ee4302258ca0b143212c44f646138dea) (ReplayFast.packedGroup 6 0xf0c66a898919d615d425e8f910dd633a44b6889d12662e821c8c61307220f0c780865d0d0e190c2bb84730eda32143648d9b0e8e2f9c44f83ff1046139c1ea8b131ce61d5a343c76d18c50e4637383c30e621a1c32185770f3a197423987f90d9212f43a3889f112e208c8b6928107b2139c1ea8e7311ee0e4441947f98cba1fe45ed831d07be4a044548e0124d91fe6239864312fa0ffc7008c830e8e167444f8f871046139c583479d8aee190c1e18c690d92366c3a3889d17b225f4639960906322e1a343c6e70cd20f0c3988c570aea366c5eb89470dee3e4462f896d170a3f1c44e46138c262d3c3098c9718d60f8c1e18c590aee1a1c3fc46138c263b3c309879d16b93cd621488c68f3b184c5a58f35169219741e186430aee2d345ab86c90b3a1d1c44f889d112e1e7447b4f358786198c4a586f32bca3e147c88b49169a2d5421483d322691e76b04916d07224a02309c79d1e6a3cfc1e18c670c8615dc2398cbf0d7e322497b87470d2e227c44e8613112d3cfe1f1876d190a1b244eb8c6284330f8c10c4f3598f23c063b68c7496d70c645b54613902e20ac8d195a50c2659d2776c6bf13ad1e76776879d1e02319c64486c925ee167465d4f018cc20a241e186e707c64a0421388ad1152460cb0288f717093bb6331894b0de657947c28f910f3a0f4c4f78eed18ce57bc97b4eed87861b9c213880f22691e7663c83c307c631a43ce8b869d9f2d7469bc76d16b1275e1e1857713ad25669bb8cbc8ff331ec62c8b4f0d924bda249c2390ff10f6e63a8b59196e0a241ed84931be519be426974910ce0b6c90945df897a0c5c3688d36878f0f4c89b844f227e11344ac83c6849319bc12485de9c7310a49904e1f98ee2f046504e018d921b2c5c44dd58c863cfa6e9c4c502d230b45e04d4b8776109a61fd31b2b492dae08096988bbb12f449945bd9a32352c5b545238d921b1c61f420f8de61b542ee85eb0b7a10bc2918f8504ee083a6e8c41712e536a618491d12da654aca2b91cb0f8900360068da90de211a26d4d1b10019361626286e1087249a48b9884d10ce1c3472f4d4b87b6387a006c00d1445331e37787b298071b2c1e487470f66225c30a95aa801b00346564613831a122a006ccc70c2600343ba4613801a3e8c6558c8d19322e3c80a8c5c898311dc90793d883131b2c71c400d801a05d40c4864b0982222ca178ca90da6346c13e861316c30fe4672461396a632346378be112c2329a0c4c00d02ea540c39981890f7e36141eb95f524961e6c5b08c031a8e352c3094d85852634bcafc8b61180632ac6a5cb53171e31745f0972907d247dc44b4d478bea00d42fe872a9a6317d439544c182ea192c39f866708f6509c67286b50c720e7c6e694a1098134be0ba873f0f6a23541fc952b2e6633f2696c17524a61ad4a134d1f821e5002383c8ab115259743834371aabe0dc267ec48108fe33f268dc3f51c9e41346e98dd499fb37440124ce582ea52cc70b400d983a32b4646800d0dce31fc64c8b8f1bae05a41dd83190da230f2006c00d195931263668db2801b3234663800d18920f3ca504c49801a1ce40c48049189254ac23d846919b319a432586d311ea2efe0528bbf29b531267b4942f19521b4ca5088f5076e2e3c5a98c4910062232663d42f1951312639b8c7f171e329c25e83190da243d2621d6c90cd902b695e9212814b0ffc18491d1014a02b483a94da987b13145e18888985b0c643628bc38e6e5ba25e0c1692b011fde262957086272324904400d9956307418995a9195200346568c7f191a1fdc5f0479d86321e723fbc5751b351e762ba91b4801b1cc40c483130dee1fdc75383d32552166c31e800d2cce25f43ce8d311a3e2f0c6a584bd27a20c6437593628f3b1fdc398879d18fe2e3c64684bd1efe4f42006cf6918fe2e3c5a9857500192efe2ff8f8896db08dc90947f78d921fda592c5850a8d1c6e79a871a94d3040c5a941898312149a309cb2519ca33f45e08b6d0c26351a4ebc68725ed26766c28df88f834ff41e983348f3b1b9c3728d2e884f0f8c9d5888c862732ac1e18c1c843344cc9404189aa36288c0c482190ee907f66fe87c11b51062610c81fd26160c4c447857f13ae062494482b702aa109a189c21903fa4c2c2bf84a929721c5486890250f3a066c89e4307998e444210cca2322fa223c9ba873d03fa4c2c18382190b0a1b4ca508bb322e2199ca13847b026e2184266899d062528de77692851e0206147674219a7fa0862442c1ed110a07a2183c73d03fa4c2c1838a3729421fa4325854322e2199c25688610a52565c0a782e12d092976204965494a3432c80e81991e8928de0ba94b9195631fc60e83c307a62e3c38bc101200d07f698581fd0e2e288c235852902aa15f4944471783fa4c2c284846b0a52056c38b8bbf0fd249dc2a785e10bea30b452e8a51146e38045344c2da61607f42358529029e07a4a2b815514b12efe511846b0a520554447858504311c5e355871723a6153210cd0d704312ece35a86a921d11c6e7e58efd031a417210cc871176a15220fed30b036a08643ba8a23095215fca5c888f08d614a40ad8d3d054607f210cca23060e05cc0b781750e7a057c9ba930b0a1245bc36994a10fd2192c2358875076e153c2a085430a52053c8b886671b061a1431c963b0bc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x545c5aa4397872e0a242bc873708ba4c146448c790cc232fc6338c97196a15cc31d4397934611742bc92cb260a057c1cb880510062bd457d86dd0bba086464795fb18b117766358b870bba31c257dd2cb02be0e5c40293050c965ac42388afb0432336cafd8d3295f73314a4c8cfe95eb31a410c8c7a93af2d9459686e7063230f21e3c3c718d5268e1db8e4093231b846e9497d99823874b678c9516b6263c650493b82d2263a499c6430aee1d1a439d71b18f51ece62b818117ad0b5616a861b895e00321c8c5750aee315a16bc6e70dd632ea16ac2d52a36100c4ac91c507b246c436d932508062c8ca8d82d718320f0c6358b4f07223bb462c43db96a22f7c0568c9c85af4c942018b2305ae30546108b3f179e304c11c921310c61dfcb948b7a85af46c48e283d90db64c942018b232a360b5c1e183910d7e0f6c2ce861b17ae2d24056c239015a37ca30dd2f7166648ac5a643db96ae275c63043918e622f9c631864307b50b5e1e18b4b17b231d462a8289063a1afc6ea42d585ae0b541c8861b19811a5e1048d1f1cad186e30d8c24898310e42ce84c524d25d24260884d013e0a0c4338b6d05fd186e650861b192a05a46cb461b99420ffc64a816918ee197423b8bc1109a2144411929109ce2c549cb828707321a5c30d8c6487230b5c1c88873188e311461c8563233e21343c288171142516c4b687b3189a3144357841f284a30c2439cc1b1832158c37384c5182a197423b919f28fe21343c283d9104622842738b0110e6305a48fc9771f2232d247bcc75160a31c42fa94da8d170f7c5ef42d585aa1a2c612466f898a1b9c2b0947f087213142b0866f08811a2e16a82d719821a2c64a86e718ee2f043c288af0aa62d6a345cd2916d21b9c2a988a92462387a16ac2d705aa1a2c3098c47188a3144a2d87b38d7e4dcc61842dba4260b6c9c7468b8d161ecc47b8c968a771a543478697178614ea47bc3c318f232fc3708dd317311ece34582d719451a2e1e1868b0ac605a43b68689072e2d62345c2d708b31db464f42d5801a0b5c22c82d5168e311c6228c390cc2158c23b919f109a1e1441188a128b625b462686af1f0a252c2ded15f18410b5622c8c1908b22d0416b8d450dce305460d84c50ac611dc8cf947f109a212c433882b167e24ec3e985bd183e166c31e887d05aa484c08e8c208b7b1abc20f8b7b1d2e305a22cc2d708b2325c1e18c790d1616f42b181690d121ecc5ae468b87861bdc651856302d22f04344878511421a2c4b687b3123e2bd45b780050ff324d475347b382d259d43cec319173116f61e185bd181111661e182d708b231ac296cc8b169e31ec23b84bf21a9116622c865d0dce0f0c2c1852d08e6190c25383c307a63804736937324662d42296cc5b23362d2222cc3c3078f1b9c636919b16950b5e16b8c2505ae330416b8c9505ae11641e38959078e19a439e83ff18ca1fe41ea8c87197a14343148b15012239d489d8f330a5a5d421e3c3c7192a4b046328c77250222b445488fb230619a45f48c872d0e2c5418494db1b0617847158cb2878f25f47b28b9707760f1a3cacbe912c232e222cc2d7184a0b5c22c8cc08c7710a4b9c882f1239148e2148e9688b3325422c8b5b0dce352c6d6445998ee319464a8dd916b65554373847305120f8c2a98427115a22a43e89499230658149d4863b08b22f241e98bc508721abc7c29136891f1cdc18c86d12831047612285ed123624d41c0811d040224340ae42d7891e0b5c613873d1832148c6098c1508e619742bb86430cd2305c3648747113e225c40b882322da4a041ec84e7160254fc1ea88ff1e6639d460f86492c250b5e16b848f0812309c60986430aee306460b8b3f097a1b9cb838e81179e1ecc5bd47578d92190c3a3889f102e36fa16bc48f1832309c3098c1305ae148e1e48b7a85af15dc60a84730c862d042918c2108721cc459f8c170d921d1c44f882310ce573424d82d72425148e2bb86430dee2d0439886631296579421a8f9107a6148c3a3889f112e208c8b68c1508e64a04739849b10fa0b6459f46138eda308a247c61307230e4464b8757091e1d5c1e183ff18b2190c2bb8c7b0d921d1c44f88fb18f619a46358c930cba1e54648859d20963e1c6478b090c921e723cad4452c3223da3abc3c30eae31642bb8c7b0d9219a45ee879516120c24a6d8d8311ef17844958c8e8eaf0f0c4be86f718b2190c2bb8c7b0d921d1c44f866918d6254c648865d1f2216746478f8712565564584448f97ba0cf464943918c260e4424783c319121b242ba8c670c861d1c44e882b0ead1fe6334864d0f3b0c241e992fc8eaf32fc72195a4891f0f0c398875718ce190c2bb8c890d9212f43a3889f113a31e4247879d063a569c65d479d90ce303c2ce86591cbe3e1c2f094db15fd123e321857707861b243a3889d097a19a439885ed0de65794a6d8f91091e1bbc18e962a891f2bfc2478c0a8eaf19a41e1897d0dee0ffc3ab86430aee1e7436484bd0e8e227c44e87f908e623dc49989898d5e3a9c7c880172af124ce43390271a9e19649098f87046e5b4c58748f78c8615dc3648747113e205c214892b11fe231c2f094db15f51fe625e86f71322341c7c886eb1a0624cc5d2479d8cd233cc4d18d251f22167432c8d2312da227c4338f871cbe556459047578dee) (ReplayFast.packedGroup 6 0x1b8e365873118ce32245f589372e5212f43778317113a391c9b38cb5041e32ea24dc89f179a219c3ab8bc7041e21dc5e540118926003434d801118da11645c68c8b09360f6494088a90efe5ca462d449b8cba2e3434d873118b615dc32184732e52227c44b882322da4a0424d8bdf07d22d4427383d700f62c2c0488f328937316c239849b07ae01ec58580912e05126e411895709ce04745a88c9d0872573416c849a80231db467283d907f20fd437180111716316463d8bdd192615dcb948317113e227440b87e52e56087401a8dbf191d00467009281115622a43bf801112662e12008c6e70e625ca45a48c6317ae258418b8c61041e0042371cf01170e31ac6348c55097a190c463841f08521abc638469b876e0f244918b8d0c0705d444c8e0c8baf198c3808639282e175a2eec50d0a6916f686c810700c2595229dc1010a69148e63d971b192509265ef824918f9124e30d8008885b2d346a58b8885ab46f464d42198af231f2004c2d5001a002410c8b23264a100c61085232362546c34e966b0a9e10b461d8c3316862f4424997148a471d0c60d442d982a3064375843927b245cc426850d10ce2d1443b8bd28433002416a800d043230e46228c41097a10b4623855d24d6212c415852318a256940808b828a4730c429d8c4d0d5e107c291453b8852148e74b8b82885b31042bc953b25964c142188c3102de31342b9810b1fb62e0a10cc00904323062126c6d723764ef47254219801a0b540048219049a305c216908f109620dc415855d0a461b5c611891d260e107c21c892f1841148e2ae84bf0a4656940808b7d0be62dfa291cc2f1702148c625442d986e143436184bf185217cc2209267186a213420f86d7125e4b3c43385e11fc9093660b8c1b0af24b2c0b7810b049a15cc609424da04a04045bd4219849a306410c86d30dce131460a865d182e423c426884b104620dc27785bc849b117460d421988ee11d4614400985aa003400487431646100c10c842d049a05a425f8b9f10a24a4432591b1238a1a7436d83d90ea20fc41db816726ae0a24594424d8e86546c126442d98fa05a432591b1238a1a741ec8751076e10b49ab88070f0a2f0463d442d88ee2cdc5fc82892a2908662018c692a360862126cbdf0493060464f421997b2060463a400985aa00340048249085a0934a08821919f2344469d8d2b176e5b7446f855d173e0404425882b0fca138c296c70b11cd09360048249085a09342968c7b191605a425f8b9f17160fc436e8c9287e30eec18c86d1178509360048249085a09345c48b8d02d2157444483f1109620dc7d58b95260e10d421c8209172509363738009049210b439b83bb063214ec08086d1097a180c636864b193e14342ee93052d2a326c1e78843049917762a784bd193e0c1462d850d2d32171c2ce8c9b049a177464e468b8a1a5a646d193fd1d39180e37381690aba30f229dc3bb0dce31a463e8dd3190910de14395e8885b1b4c1cb854f085a10dc67c8d111a56180c5db4437885a10dc5d88ba5177a19a4a508137173e0f3c5e5884d254e536a21bc42d282644743698737063214ec21b81010da213cc6718669294204dc1e78d41061216743758d830dc6485229dd413223a34646798bc102d211dc33494a1026e213471283cf1a4a208c1ec865909cd10b629d842d17161b4c6358c8b0c070eec25f84f2885b14ec37384bd085a0fc432e8b8d29422e7c23b947f079e21341ec8b62885b14ec25e86d307760fc432e84f3085a167464e8669026d14ee63d8b8907760c64634865d0e6e31f4334813726fe3eec64183d90c161302124c0090af20e5ca9d864b0cd25a54b58874f25964c141e786370d3a0c24a6d8ef908da53a47968447058a0924113860284335044345821917321cdc1dd8ca302d211dc2ae853b16d632fa345cbb11a4e3464679866d8776264231dc4291cee36fa279c6d1063205a42798b9e886f33ec5d28cc902d248bc18c86d1086e1fda30bc59b04461a6a2eec6d71ef514b66768ba319ee059467a44f3a45e10de36d8bc2885b1b4425e83190dce1cdc2168883106622a4425866d0ebe2f0437b868a87e33fac6348b8718da185c63543c798d22e1c5828c55237a31c21cbc6d306250c7e0b484c5185a1fda126c305049a3272004c39700122d745a68b51165612fc2ae816907760c643688b4b211e496418f8bc30da61b6c336431f897e15740b483bb06321b445e186dd13ad00261cb8009063d086667c821919f50c7e6448289223a319c65181690f3a544a10ccd09174a1b8446f41678aba0fc20b2c6dd11bd00261cb80090a9e4c140b281670aba15cc66b86e71a962e720b3c1670ac2315a0b3c3e3199a342c68a973f25010596634855d0ae6330a004c397036a00241db83bb23762e1c0b28b8b07c61b9c25e928128fe22b462d95fb19350596a5081648013059c1e3852d00120f8c14486e725024dfc6a588a92306482c5dd83e3250222b43698b9d2bf62dd44948bb90dee36dc3fc416787c60a242ee81671996342c2398169101247020b3c3e326fe31f20b2c3e31a1e17745d48169101251fa004c6c30dba0cf41f184bd04321434940816702ca22ac454882b106e5904ad295dd260e13c4279831f01fe10dc00445dd87c633bc49d8cec872f0e5c2bc953b260a10c45a68b490ae6)) (q (ReplayFast.packedGroup 6 0x33042b7936907df0fbc44e411d8c36047420d8c271732325c39b83190cce04dc65d82d70b3a43dc644441b823a106a24dcbc329c9119e36a85fb189e119c394448d830a3d62220c041008e1a4a20dc61b28b633046138b99192e15bc18c841b194605a4a7286890f0a0e644508dfe8837309c5cc8319192e25dca2d80b90c361cf423d8eb92a560a545ae856b02be59d440183ef905622e4644411da94a04740c4c189198104766968cc11732325c65186cb0239002e2098493001a173c30d86950eae002c98287e9041e0fbc14fc4770cba1ccc0f385611012191c20d8c7b171232046878c850fee13149ec859b07f219a4260884b190620dc469829f17b5106e04886470ac211dc847884d1096205c41595c311fe20621f7d305078d0c6e3998b8518b2317c5eb86e7098a444c9ec42d588822bf2107c2d518b5079e10796e718ad06c616a95610ac220248f280a7898a12fc63d400b8c36104c249800d0b9e1a543ab854f0e9a1d2c005815f2a92535c053820f0ff2558429e8809109a191c0489234814f057c2e78733071e06d413e80a718ae31545c28c5918b6318484784bf0cba1b4408086e7127255842ce84390bbe213442585351106208c43388370a1e0c6c24d85b109e9029e382817102be173c1db8741071e06d40f395610a7a21343c28817115e177432e81b1059a1ed492f80a7083641348bc87791166202c1f796c5088106c629e88510f5a213440b95610e6619bc3238091091a06c420f86af28061fda2eec79d1609079e6368b0b171a322c63e82d5193a024408086af08723e14769400b882600342a784930b9e002c107859303cd083e62b8b8518b2316c63186d1020255842ee41e78e9a1d2ca84854f0b9e296486c810d02160184010801f003223547de956701660f1c0f3839f088a083a40fcb89190a0de45ed48199962203c7be8c8e90132bdc5898b09160e1e5436885dc801700342c9800a8ff32c2c5c68c7d01225d32005c41309261d2c3a6827d001a153c2e7800b01d7542452c400ba1b204340858d8912c60184486801911aa03ac00580b30bea41340f383c707b245e44549231041e315c8478c5a841f0b54107866e85ab2c2c5c682d518f91fde6408b892a662d32107c65d0c8e0f641fa820f180a4b5c5a6479daac231a41e388590d5e213420f94848cdf2c145848af316221974337479595ee0404583479195fa0fa457947579732325c58b8757260a32d41118ca318ce4b2464447578af21c2e6338ca328264792380cffb1e52069c89246e39ff641ec0c891248a7b558429c853d0ac2131462c469b8d361b8c0d0818b1dcd1b8e83881871e391a6e82d909f032a3bea34bd5770d2e06840c58ee88d2f41740ca8efc8d2b0f3414993f70faa222c0eb868fa9d24502322cf212a3a428a30bd4d7216d181e43883a119a5181646d87e088831ba439a8af716122c0c5878317098a166c36792ff0881175e63383e917ad173e2bc81752595171629584928b7b0f2c5894483971a2f7c1bc8c9e8827186c00242db8dde3a320c4c3c9173100468708492800b124c87080051982001400884930312325429984a70dce13141fc82990f6a1cd42998c7708ee19749ec884d1096208c27383d72c024b8c0b8831505b632cc7238b9685b71924209848324bd0a7e190869683130014660800503123252107c28508ee1cd410786910d2a45dca1f420f88ee1cd4934947f109a1a3c9004189800a00440c4856118c906263738011098a0014249800d041e31dc9ec947f109a2d6c433882308ee1cd44b78b1502da0624b7d824519665af4acb891a841f31dc5ad93d9109a219c41186e7098a51fc3c284770c9a0a4c6ec85330e6a1cfc0b68e4f053e062463285d70bd232ccb9c82d9092d062665c8dfb05b505b65ad83e917d1029e32486af2b1a497a002c493000a0fe414c801102da029cb0083d702be325c97183150f62158c39a84c50312467c3c28b991142083c9b486ef15fd06262628563174a2c6c5fb86450dde300a053c493002200140b68c9707f21ed42b185330e7e31e423b919f109a1e1441188a10cd2139cb6994db06124744a9586050cb2029ca2b848326122f2c3e280230bd2173ca5f416d892600141fc82990022158c2de960107ae17140af92e3031253243c288a112da181c9b488f902da2c3a303c3f925c6248c5c8816d882605b20c4cb87031231522dec49307f216f423b865d0c0e2e2c2738c59103e1dfcb9446078cba11dc1fc919f16c621322decc6b05461db447b8b8718aa1b1c1e49372800b00440028c9717321b2c1e4811da6e6319a002c011001a00145c58c59079239e463d40058ac61314373876d0b7a467ca3f884d1046219c0028dad1656248c1f48b73023a126c5c94005a33e1e1445083d9098a158c39a83c9041e5ca49b4896d062a0c5c4a38c631606317c5eb80050f96246a2decb8707921b2c9b98c54893710e416d420f91421b2c984860710f10046249800d0022083c650448b8da20f1430b433f8c8e024414284731e0e35ac2de87911db220640ce848a841f33941ec83f907ea33043998c9518ee2e5c6438b5b17d21b9c94096d7020212f43ca83171156391c4158cb32b4a083c65e4011892600340088ca319ca0fe41fa869b192e31e43718b2f17422ec45bc85770c860cfc364849b0e8d) (q (ReplayFast.packedGroup 6 0x1dc40d840ab80f6004400280ab197e321445c882d104e205c8b6928107b21f54589927518c502ae008807b000a1b4c32594a504fa0b5c05588b9014a20b421c8817162249d463041b19912319c58b88b9262249d2055cb0719064f7c62b407b8022000c0f38c6d098a155c39a80ab18ea14445c386c500f6001463481b11172040460a88270a6a496430a94e511b6057c9df8bd883cf004400180ab00f6001448b8c1503632e1c18c8feb0e6e31d428885870e7231a4293856902021a2c5b581811b3e39a43a5859917b21bf4aed40ab80f6000c5c38011000a02ac63685570e6a421463486d111720404413853524b21854a72890102be30549df8bd90dde126a055c6f127862d2c3698b87122e1d9c1898c1518d20f642a78feb097a310a03dc011000601ec6368557170e421463486d10202558429a407b800600442c3804b00062e1c008800500f631e4373873318d2029487b84350b3a252c639407b862e0c645ec8d1b18290046008807b01561314002800b2376003424985cf00061a543ab82d50362079a16ac005237648247f1854f0c4a483418d91e505a902ae002800b2376003424985cf0d2a083a03dc005001646ec24980030d2a0f1a002c0ab172e000c00280ab00f61dcc1c9d51b17290bae0b4939b253259d2056ce3d24d502ae00180ab000a3254056811d8ee6324a056d51b00f502ae001800507de01ec055811d249230942018b23264a2fa45ad80ad197104761fe8917252e04746508dfb05d632e2055c3ef00f6000c002856f0ee60e4ca8d866508062f9c3778b230ed24c941ec80aa87270ff448b9297090e327c1c98cb687df000c63b8003000a01ec3b9951b18e901ee03d8b970006001403d876f17310e4e21c82eb8cb20baa1a7c55727b102f621c80a480f7000c00285870f7e000c002807b017a1dbc64a8d391eca029464342eb88ee34149ec41e385320fe46979600817b01ec001800518f2325c65d82d708720294644407b800600144a584351d7601ec3b78c95190e1b9c052c8b9270246a203dc6f3000600143318189192e330448f83ef12d9000e03d93171abe48941fe8fab00f6357c1fe921f262e1714992922516460f6436d80ab072601ec98b85c5264a48945918d5f07b20ff490f86db01561a743258751076e000c5ee8c91169e0bac60c400380f64c5c2e29325244a2c8c6af83d907fa487c36d80ab0d3a192c3a883b70d8a14440018513062e0de405e81e3167e02945a841e38b3a08e4448834f18361fbc39a90fc817b30840528c9c8007357c1fe921f0d3a192c3a883cf09664c5c91283850d521aac59193250b8a161c338873b036a11eca138eb90a4e535c4308d2103c6075c0f096e1017a41545d591231f4e000c87f43938726324a055c0ab172e1dcc5ca40aba49214ec65e8c9317ce2d6465b8c230d960c5c32d823905124a942b7926d231a218c055453b8ee62fa465c8b5b05d63092289cbdf179e0eec05243938b8a4c5c5f383170a762c4c1e2852b18460a1c289839307320f640af81690fe2327c35594268a774c5c5f3850f18460eec2898df316462d62289c803105622e4642450f87fa4934356962e89370c5c87b439b8bee1a12052c557098a0c640b4849a80f701ec30d80a5192e1dc464940a58c3601ec2c387bf0c96199c052850f0ee225ac589839b193e47e4631439b8b0e11ec29390130735143e30d807b014a2c5c65f85110e162e640528b17078a25dc05c861b00f6161c3df864b0e72199c23d86390a1e319c29383cf2b4510de64986c5202614ec63d441b98ae0244583439b8e7a3a8c31c850f079e44ec1acd4091fde2dea0b6c3f519c9029603d861b0b0e1efc0b68771172a324c373831f193e1b9c3b885870f7e318c443878507360f643ea8c231a960f7c5ac80a517cd0c7e23d8d2d0976308c6a58b5882db319c5cc807b126e05b461383bb192e32fc370861b0ada0d6418f8ca286b301ec49b816d184e1cdc64b861b197e14444bb8b990172161c75c82950a4e32242b58b6b0202596a0b6c3f52c7104762b78557194101ee30d811d06b2161c3ba861b023a0d640b6853d00f63d5c3b78513184a2c5442896cf063210da03dcf5707ae1dbc2c384a90b0232846328513162a02443c28f3107360f6403d416d8c3604741ac816d083613069248b7b07862e5a20dc3d30c36161c25485811cde39c4333876f09663094ba8939f12f905b6aa682930e7e19341ac866702da0fd437b8e4f064218e43e58d17096612b47f3821723a505b63b78ca10a2605b470d43598cce1cf423d844106b21304369864b29422e2c5d98639026e324437285b108f61cf420d952b1832352c5a744c186b21dbc64a435988f6110439e866706b21b4c32594a1176618e426085b1879e143e0ba8dcc8983199c09b847b08821b4c5d9873d0c9618e43f494a10dce106ca958861052a0a4426096c11b0658ec2b585e102de15049698435235220e441a886710521f7445c8b9286b311ec22084b30b0e540c0ba8359286a0f4c28786291e6616c43b78c648b6302443b78b148a1f11ec39e952b0a1e14f63b78b968a1f1b9c3b78c251a962d6a260c42d182d106e1498175291e0f3435c83b2823b106c08e8c970e162c5a20dc47b0e7a047405c861b12ee325c20d864b0cce528431c83cf074e373220dcb171732) (ReplayFast.packedGroup 6 0x105e86c87dd27fa0f1c20b84fe8ea71d443a9857d0c464592473ceef1f7e066483145518aa2391246fc1911ed5236ea148f0f0b0523564c0906a882f1bfc42242b3857e337c1598417004919b635186b10d561ad4aed44378c961ce437f86630cda10da469c1991e91231e28d8ce0917b00dc67048b381121122444c70f2045093e127866b04ad221e0c38f468fdf1c0c3cb91990a021ac435a87ee905338b428042e3a8be20a2158c1e909fe0ac417142d78612012417140758fa624da038c7291c4601c403a82d6910758c43cb46178c2e1c2a43ccb31103d21ce7f88f21034e443a038c0712e9d218e2608f5710c30a4cb3d4843a04a06947a54071a21e44147cf8f3104ce01c209fc13f02863b2209fd0a9027e3f5241cc1a1033a3aca418cad71eed20b6001870b066a43641e381e90d5a4bbc9f448298a021e5c35c8dc4903b1bd41e3407584ce01d47758fb890374744998929e80eb065403a8ebe9033168433187ee8ad732a42b58b8e8c8b1b743748be68b5f1914ab685ae9023131c27f85010dfe369a405d0d927fa07a40f584ff08c655f41e386a78d4e1bfc7ba84490c72007401082ed2b1e02ca24dc49b1ff516be2d790a290130b0c711402ba4a200ac53589068ff345942f88bb48fef3c547f4819921291fce27f85010dfe11223f8c73f2c851fbe38180272b5d1e667a0819920311a4e3cc86928fd718bc5da47dda1b2535c0f442b385660afc31c47cd804a2ce4a7747b589fe011c6ca479d8a02132c35c85cb2d6a3b1c6ca83a7046a086a3cbc69d0d461402175cf3105d641fa3c8d10f1ff2063c83c4779a04a39748ac4757803a1122397cb3328862d62394d5650e5206540c88eca8e533ba40d38fb68707049c08f83828e1743cc7798f0917591a5683081911f9d00b6015802d1f911a2e90181270e061a2a349d091175e04ec7d645518aa23b540c38fc08aa306640c28ef0856b154496c82b48d175c8c0c145df8e06177a344cc1518ea4e945ec42b5856a429a337d45313310ad609f81431fa5024e15a80930435145613485148adb15b485841838f86365409181828a430ffcb42451f8a42147c036466d8b421e5a30dd0ad20fa06147ff461580ee572a2efc127281a1f3a2eec03d00723e3a2eac12707fe593a2d8c2211bd916be6038fca8667265c7ee83331fe5166623b88fc8b031e4458b456da0060664797456b86f22f8229ec101103d14ee88790a3033a3fc2289c9792279126e85581991e5110de2d085cb01ea364476e87f31b3910b66118379179d109e631837917ad0fde8538ff703323c921f7c3f718e90f6e8398ff1030a428a1e3c10d02164ff408d43639bae37ba032c06527a50d3e887907303223fc218dd59323610c4e89d84eb20910bfe8409007031a3cca175c18d20090b660318d0085af3fb478d818d20dd0aa60ad8528853f51440ab89dc83cf19a4b3141e382ea078a05ec0511ae502960c6901e80f700d415a8d82800b22dc45e8004802301ec615400b86c6024458f40058dd6382a001c003017a00248708005017a029400180090022002c34a94a1237631ac64b829f191502f600880bd03ce546c64941e7800600446358b8b017a1c140f389171916155c23b843683cf004405e840310e506c694c939a817b161c0088005000631ac64b80bd1926528409b83b7192206c4a528c5916121b94399865d171611cc93a86470122204c40d916d103a57143e6875f092e0a0c16c83d9013e2d3c94f866906020bfc1548a55044600d464741b1826e324437294a1076e2e2c3258c19079e109c5a78669177d02f60088771192d02ae18c82ea814b0014001800d0b9e002203dccd51a962d7a008c01100f6001405580a5017a2e341a7884d1096219c41b81b10de24f0c595813708062e4c43b8b7283632e542d78b930df21d9c1fe84031f5502f605280ab122e546ca8c8faa814b02ac008807b000a029405e86f10da6079c1fe93c70ed64a5c32a81b1098a11dc1a78d8b05ad079e37893c3090e528409b840307b20edc189834f10a24a4473f81e718410c4e1ed8c1a817b0294055801100f6161c00285271f620c6c370831307fa1d9c94b869d2cd6153c05e85d522e610e464140bd993a02f463e431388063ec418d838506250c6e64285d5193d0c4e37086c50a260de418b8e511c9a43dc63e866d182d0b5e63091e516210296055801100f6245ca8d85870a4e46c47d88ea51d421b6c37c86fd070a448c40f80a521ee10e418c8c2081570b5c0558b9900f600440028b890dce142c09b8b93170a10e490d88b685af004405582d5973209f63b88b9483cf1cbc60d41378cc604da0d8cc5b16164f7c64e40ab80f600442c38005015606c4293901303ce15a445c882722da09f437387712502029461183df07c610d421c8be716b2082465b427d82021ce405c8c27197e24dc39b831907765a64345859d1cd2367c65d874b2d11079e8a98c8883630014055801100f606c445c8827102245b44168823097a1b4c0f386e70cba4a0405283d90872528427783cf184231846a5847309ce2d5a0f3c8b910621fac4168823184e319c4739315116e0dcc65a842f197506c60558c89182e0044373842d0b0e001400191710b0e528466c83ce8157004403d8005015614440d881e70baa1dc464441e78ee2328a0d8c1751116)))) (q (q (ReplayFast.packedGroup 6 0x12417fc64b0e72222c30a866911690afe001961f057e0f1c52c42bf800600ecb0f869d0df61bfc52c93fd09fe192c3a881e903d60afc1e783f910890afe32581e903d6222c20482f31016536a159c25125690a06381812709fe140422f84490d72174c95a426d8b9e093e1e78e4083e30e841e741b18dea146c9d341679f560fbc40f872f02ce10b20cbd0d927fa04343ee83c709fe01a417986a682e31bd43698fe3026b00dc39340aba1b2535c9fe810d00d22042025c0ab009503165ca83bb184502ae0628f69026a328c5ae8b990156309a09ac77118460f8c5ac40d185324a7a062c04b018a32a460e8b53195a3cac64c40c5818a1dc45ca8c9f1846155c2cc40c599462d745cc8c270362223201dc0d102e2436401d813503a603146d58593248903160628171026a076c0e9803b01aa436448f83b110c60bfa09ac00301a205c408f8043007604d425a84b0826b05c486c803b03e2000c062817121b21f0441640c581a2000c0b8811f008600ec06280d5026a146ca27851e826b05c406281d309820f4c86c82ff000605c406281db293e074c01d80d509820f4c06890d9024e010c3fc8593032e24a449b84832582158c89e40c581a2000c0b8811f008600ec09a851b018904d6001817121b20f4c09a949f03c21f6446d8334826b00ec0b890d907a604d40f8d6ef228104d6001817121b20f4c260812707b624dc6d6853d200d03460b88003023e010c01d80d112461bd401b84f709fa1cac23184b081a300ec0018171023e47a486c8043026a180c49189070afe034485b413582e24364001811f024e010c01d8923120e0784a4f80d1026a0c2c186851e81a30344a7f830f0a3d05c601d826d00060f4c01381711b56093c0f888c72902164cb3688790e0109b60b894c104d9065e3c8834f032e06a47db426d84da093c01d817101aa07c41008003118e13fc0238683096a12bc10b826f27e636647ab959b166221ccb288703103d09b60b8859303e1093e724817183e200ec127826d02e20a041eb84d306120c4425780b28503093c1368175000600ec47b8513049e24e4136c003007623dcb0f8a58849f000c01d81f111ee0f4c1278947007607c412783d3000623dc2c184c72dde163ca40815d09fe229c25a8047065604d2127c3d3000623dc3e084a883e3000c01d8923103a22f467094a9120e1614b7790b6826b102406ec2c3181900ee00183af01ba0804101803b0a362434300872a80e34ebc1e984c10b260b0c494403b81ba20f40f8803b21b2074c922403b83e201c41e98003107a59b41eb8293004e0ebc06e864d058a392425394c10c9a080c100858709d213fc25a80471b32130c86d8ed10ef2536c335826d103e211401d8f271ff2440c8909127018604d4386851483e3000c3ab90d9107a0ebc06e81d300e20f4c0ed93af2e66076402183d7057e0af4b36802712920c940da91d1049e07c414085191b6a0964253911720f2440c4a18f9885031adc0918043057a478478582b30cee0a023abc003075e037403883d7057e53043ab4879926e120c40f96911b591d5e257820309fe12d402390db013219ac3ab481b97b60fa45a641f1926e36b43978ab30a7a29ac7a941359b9604d203ac93709060fbc732881e80e30ebc06e8203000606d40f8812721b2074c0ec81db293e247c41e8071103624a443c807492533ffc83e8191225521e61d8886385264cc241ec0dd0b260eba1d6ccbd172e0de45f442e385c6075c0b894bd075a1ab43da42e389fe011c17141f183e2218c1d780dd000620f40eb80c70b2621cc2ca84ff0bbe366443c483d83e2218c06e8003075e39242c99163094e0baa0f8c3af01ba000cb5781f10b2a50ac05482e283e3000c1d780dd0402080c41e9457290207c420487030b2a12d425780a927e61934b28866b21b520f69f9892d29b612d413940dd80060ebc06e892907a620f4a9c871501ba0f4c49c8929800603741e9883d2512236c52c483da9ae105e1e386ad22ce105a289c4a70a25037649480dd107a05d4253851301ba20f449cc1750b0524a6a6b883d8006037441695f5082e1f0206ec003075e037428d88c70d121caa3e0c8db0fb11a263008f0a89531f042cb40dd8952037486c868e81bb000ca4084a9024e436408f83af066a1f6406e945703da10242c1873d107a59c2254c4a903d607bca6b9457228112a61d784a929ae251c00183af0952057ca6b83d9290253a42d78583098e1a242c788a68d1324dc40f89591f56184c6f184268953000ca4081e928ae1f6404f83d9078e4ff436d86ff0e0613fc49b941f096a369c344830508ee20921d7c00312461bd449c83af006e0f4c45e872703a6076c49443af9272000c491895709521bd4670872703a6076c35283ae895324e405e89570c0612a42bf944910c644f24abc4c1127201946f880bd0006248c40e81b512ae047c0e981d903b627149ac807092af248c00189391277530467049398006248c49c893b006e0f4c45e88550e56009c1d3817503be4a7c2bf84a90bda25747138a68928f53a485b493b9272000c491881d0d1d24e60018923103a24ce9ac928892531a949d74923800652043df491f89824fec7ab416787760a240b3451f8a3e24368d687d70e550fde387870d07ed23dea6b88f6920f4d6419a4901a6b221c247bd0d9232e) (q (ReplayFast.packedGroup 6 0x125413f8383110a13fc280890b0992128415984d329410ace39c864b2b5d03761488597000600ec140881d032e0acc17f8127023e078416c866f293e0bd449c83d301b90bfe2cb82cba83a160a159c2910b2e000c01d8281103a065c3ec888507ae09dc3e291650b050a46001803b0502207437a819705220acc369872304fe0e0c28084c70ee90ace48081df03aa1c52148c0030502207437a819700760a4415987390da61c8c13f838309fe14040f786b5098e132405e83a103e2194c15fc4a12b5d0ace1408003052220740cb82b302ea15fc38a42b38502000c40e819707a6161485b42af8522000c40e819703aa07bc42a90b68523000c40e86f5032e00ec442827f0e461b4c4804281832e00ec001838529be049c381802709fe140433682810946379cb28805f00fe020404187d9088a0f4a140c26d0b2e000c01d8385024e13fc3cb9199032e07a42c18d99237e08540429199004e1f0c38181270a02132427f8797079e1d3416287ef04ee12846d0426d800600ec1c28703024e14048cc8797004e19b40cb80bd0afa2322125ce9b2cfd089e80881992181065e01d8003032e01e410a82d9286908560938703004e466410a41978076000c1258385032e165ca2b888504fe089a0cbd457000600ec0cb824b070a1bd4442827f0e461b4c499424b824e587a113c49511b508563e187b483ab1bd441441979b1200ea05ec57d216d022638688d480eb2d6c5ae876f16a5012e05f834c8077000c01d804b00ea009c04483cf017a065c0eb85df0f9e16446a44197800601d4013803b0096022405e9549079e1c0c09383c7216e192c3a8858f0f2d02f60018075004e02241e78703024e0f1c05e910d03d102f6001803b009601d4093802701120f3c32582152d29022602584af007601d40258003032e1c0c1e38027036202f404481d703a9022609395c1011102f672085790179022632982270a32009c0938089096e47ac6a69615048a1122113c027024e48dc3f78089050107562ef87cf0b221a94b3541978006012c03a8703078e0754a608075000600ec0258703024e0f1c0ea8653032d075609381eb03d217541ff95c110e2163c02084ff12360914422407580ea12bc0254075800600ec02581b100ea173c720857904da02f64649239256215e4a9d8e89108248ec05e81d303ae07549e08796817b4ac491b851929d23fd410b82270f8901d6025803b000601d405e81d30b2616543cb966a842b1d442c88796817b00ec02580750402043405e888b0b264fcc92241cf9e5241ec0c68ffa817b000ca4080bc832f1e5c3c641679fee1c347fe40bd800600ec0258075040204340d885931f560c14b48881f0dc501d60019481009601d405e94d72a72163c38a40758096165c01d8003017a535ca7491410e9a45ec25a84b702ce0e849018197023e077c03a86690656200203ac0030096165c01d80bd29ae06c4a7491410e96059c1d093c70a9e24dc09a873309360fbc39780750cba160419f85d6832f13fcb2a8dd124bd059e025803b000602f4a6b81b129d245048bd873901120f3c4b9952b060a0b0c0b3849a817b012c05e93fd0b1e4a2209ac645126d02f6025803b000645ec25b80bd21b2296417f809c817b012c25b803b0c96000c8bd81eb03d21e5ca2b8751017a105c52c40bd89fe10241e782ef29b6065c498815d0985012e01d8003075e000c05e812700761ce4325804b0cce073c09a96310f2e15f43a741cf8e06049c263918708f6481410f816f02e610fc2f887cd1d2218e410a92b4826b000c05e81270096148401d864b061a199c38183c7004e1ce409a936129a2092c0e795af0f861a9415941cf8afa21c209ac1270fde2962025c39f000600ec32580bd024e100c01385df23321e5c1ff8751076e012a05ec03b00060ebc0e78325061e04d40e78325000600ec032864b03a60b2c05e87390f2e13fc3a7843f0afa131ca47847b0be23a241e78291150d073e001803b075e000c192929b026a057c15f94b9055e4d0c0e78937285e3214188817522b50c465ca8be700064a6c49b864500760f3c61183df04ba0c7c18242af826a0afca5c82ae857f0c94001929b00760c4415f89370c8a50bc2be8b95098e523c18f83ce864b04d4001834f03a624ec09a834f03a600ec001864b064a220c3a74325869e58c4001803b069e019409a81d30c960b2c0eb949f018e02f439c857d098e05d42f88501079e1bfc6d482c31f560c9488c43b1886e22ca165c7550ea20b2c3cb434f8076000c1a783af8c9605c21a7c00329020d3c1cfd34327050d3e15f8003007604d439c831129d2535c8bd857d02ea150c1e7952b08123eac161849b064b14f480843119c4e073a15fc13529ae0abe8a094e9026b00ec00182af026a192c186895f057e4912187c4b3147d0afe8c3857c826b00ec001830f057e1bd43698134857f00ec15782bf061e0c94b188310864b1d2c724924486230abc0328df11c0e00ec00182af00ca192c3a788110af90c3e01d8003061e1b4c3a9430f80760abc0328df10006192c3a8869d0d4658c47038500857f019445242af80761ce400182bf2536192c186830f14b243641e393fd03d607a435484ff283e0e7c157430f8076000c3ec87510d3a0f1a186c6670e72542402484b32add0afe15f90d914b2542401d80032902) (ReplayFast.packedGroup 6 0x2454707885708a245b402e91b923dd04f609e81431b2509fe667859f1ae2203a0a9c15301a50686466804e82a7163c01b846b0551034e930815321b2242c1ba80d329e61aa4318861f0d421c8c34182c506c5054e0d08153069e09fa0d0c15303260e2c0d08a228717054c2c2434f869e37d42c48df8869f162c74f40c39afa37a40618d58834301240a9834f03261aa42d286a10bfa1c8c341838b0342163470894cd1acd06860d08e0913cd0f6e667859f11b909fe0c98a2282a71aa435087270326333c2cf8153029a12bc4858d8d1d3228cc52f84291499054e0c986a90b421a8439185e104fe12bc48d88e3138e236446888cf0dd610e423985a681a73cf4069815312c617221cfc8e111ae10a446743638326167c74c89f514be35bc4f441838306333a140c39f1c0609847024145828a35d46fa41a1999e107c4d8419386c653041b1828107b6064c1ed828106c606841a794b91af24d421edc3630502055423581a106ff00dc2944193a972064a1b1c6a90d421c9c6c486a90d421c9c14080d703425142140c1a10c5e1ad41b1837f0a8a0a04aa4804921050dfe0fe81a1069d0d8e0d088c5069e068486b836313390d3e2c28221809254220d0c37f0b2a0d3c1bf94b90442163c0d0437f869e1aa435087230e4e0dfc13f8153095e12dc48d917b1b1a00cc0a3ce9912a505160a381451bd50ebe6fe8ddf030e35b208acdfd022a377a1cfce031c610d3e110834f050218bc30f86b50a8a1a843c68371894e3ab21a7c58f0b26088403786a90d421c8c393837f0d0609fc25784b722f636340198e99069e012435486a10e4616942cf97351b4a385458e8d0d04462e9a1a7c6a90d421c8c393827f13920f5a110c2210b2a0d3c110837129724e8a1b8c34f06e20e0ea74928886e31654110434f8b1e0886a7485870d521ad435087230e4e09fc11080cf02ae0d3c3eb84fd0826473a110c6a10d521adc35a96110442034c2c1834f80920272110c61f0fce435c35486a10e461c9c236827f01a602a425391df1339064e11085b11ab2064c6e441a1834235646fc81951b910d360018204867f03b487543258cd254acb09431f8ea21efa188c0d32ea10c3e02b80552e7506866b48ddd0342355a186c58d071638441528d66860b531449242ff82c6058460d42d7a85e2b1a169c62d0c6a189475e42cf830e3c62052cf47014a4222165ca9d1ac22aa215fc73f2bb5032e065907685732a4c563837915390ace3b88aca85631d3428242af8ee22b1a037c06f1ab237b40d28d86853b0dc41b54291ace659aa140c9b7146907be0f78cd30382072476f891083df2dc441c8f16837707bc0dd8f5d206109b600d801300320a54786424b82d22afa116c6791581085632686651169080eaff874e837706fc0dd902883df42b482381b720f9079605b95b7016907568448197910e43320c1c45108ae3a4a0b3d21d259e08b4011842a82373bac76681951f71037603180671315032e85381871e4902160428ef103424192042c18b032a3c0a038c1670e22222201dca85151a0fa41f18a9a8007000c01d808502ae02f403880dd0a36125410180cb024e5362038c003017a207401d808502ae01c406e851b0406032c09381db03a6076497694d90cde527c43782f50d4a4ebc26083d31011037601d9737010901c6001803b017a20740428157019e514428d80cb024e076c0e981d925da5364337949f10de0bd4352807081971bd427f87970a02011c8e684d4817b000c042803b2272055c6ad94df070a049c38194e71332566c2ca84af2ca102160018085017a046c065851b006e4822065c11b010a032c01d897f02b6000c4de8385071a009c9fe8277216e092c1e740cb817a00ec042800301ba146c1c294e7024e032a08dc0850b1e021405e8003023600ec9788084823700dca5040dda5e200dc38f875327765522065d45721a502f60428003017a146c40e8037120e251c0018085017a146c2c240bd8076000c1c2802708060f4c05e80cb216e0cd4a9c87be8197000c01d83850e060f1a05ec03b070a0214201858f0f7d024e16982cf1061021601d800301ba09ec1c18797012602f439c827b070613fc22f80d9070a1c0c04284a32ca2379c325866305ae5642042c27b0706221404281ee8127000c01d80dd04f60e0c3cb8093017b1bd43418722812700ec00180930b2e0e148cc85828127000c01d80dd04f60e0c27f80470f2e02f406580930e7209b437a91cd0e4614044da867f0d6a131c2648fe30f12046c03f8ec7129e5c2c3ce411b83d6465c1589406812702f4001803b01ba09ec1c184ff008e065c49186f5103a140448086b10d72131c03f81d50f6a060c85b829d07ae0ae404940bd800600ec06e827b070613fc3cb8197110a07bc8a781e50e72021437a87230a021ad426384c9017a07c415c84d3057d021613d838309fe011c3cb838529be539c9388703004e466410a83ff023614043e180852b22193440c86b51e1a59420f2c03b01ba09ec0018383055e0e1420187be81bb00ec00182810522037402080cd03ca125413f85c907063884251872d0cfa21d20f2c0dd0522165c001828103ca077c16541e581ba0a442cb800300760a0440e81970fb20f4c1eb802705260b2c08f81e529b20ed4352886e81bb0a44001803b05021bd406e86d3246e))) (q (ReplayFast.packedGroup 6 0x4bc00c80610161148601796f92d49111604890de84d30074011847f133500ae18f8f971e6e116c134802a886f36b421b8445079232f228ac10b021a008428a41938326584228fc3a11c251456034842a85ff1a6405c424b85fe092c55444a1aa921282289c6af143a286c50c851303f20cb2289c51306424ebc1ec832d943e1ccc37384bd250222b445588a911f61dfc51289f124f24de41968e468a27287c0d887330dce12f494088ab13f6289474689f08a0b0ef449544f794164e944fd44d59456130e0518a2c87830f044f183bd13c112ce4b687470d9627da258c02f18ee150c92f92db16b6074405083a11f4112a60b1934a89471434b1f44a1a8ae026c04e8dbb00320184095446f8b7a32f207cc50d2b4a03e42a841fb83f62aea231ca7f07962b22229cacb08a35c1456343e998ea19741f444378eda1b745ad8c95190e10dc5cb4445997a0fa65ac8c9318c632141f683e92e810fe66448c67192e0fe45cc443f98ee32546438af917d110de9f393891ef9105e644850d192d0fe60808c3f26f10fa63c1937887b710341f08b3d2a8228da0ddc40b17da06ea1d1c3a3191106ee0dd90d90c350e8e4958d351cbe353a16cc64319e633e46818ba5097a3cd2074c02f07ae0cbc1d1933501d2056c3ec82d92ea10ebe6648cdd19d62fc46748cd5255e4c0c4b643a38c5a260cb004345868a04448b59038873f22a423a92408717058c94740e9a66a03a4972815a86eb161c2094371a0023f5a1b4c6ab0d72102c20682ef06d90d8e50a83df140d0d3e86c810d0216535c0308019099e509c0588dba863f4d1c867430f830227ea044c0890aa10c361ea86291c250b965a683e717b50a066428101172909fe3ac93b082a7051452c408d82a62adc54988e915760234561425b87d62fa212cd02f1dc6061c81c42278dba1b9c530422195620f7c551421f837a515c0c141fd90ca3f5a0e3c1fd20b241a40e38f8283fb41648604145a8ae05146dd41fb958e143455e41f993a60f9450541b193a60fac4fd41a19da242bc2b687f70bba097cafb41939d0615320c1c2271e7505c601785411f99056e352898c82a70f2454941498982186a0a1cad102862b7a0a3c3e5182d0516097935f0261050e575892b15e104fe56c896d15b904f601794970e3a3eba09dc15f12f501963558064826706c40b84129836a2f52083c64d0d65034e355836880e716544354029805201ca046c5770119030e307860c817b04ec22940b98dd653da037c6a309a901962678e2e80bb18fc8ea404f87ca4aca024c557245900fe3668b66805f00bc2e1803f0c5e1ad40178db0807f3ab4017c03f0d521ad401780570092013c2c8821f2895013e01789c7008e010c0a34049805e012401f830f008e010c35486b50b3e168410f852f1d3226b44d489ab0bc63ac2024c02f00a2004c01f804f009215e44b1809700ba02f41d1404f807e00bc02380430d52189c35a821f0b1e3a643b189ad01a626ba017c04f005e00fc35486270c3e1a843b1831e809f013cab18065005e02e2032c683009f01940279679025200fc2cf950100ce01940178133044201242d297350186019408383ae80cb04f4094804905ca00bc03780b9007e01943ef413d8c4e187c342806f005e00fc6f895008173189c3548763017200fc667859f1d6238542d581fa80df00bc31386a90ec602e409480492a1207f40374129805e00fc31386a90ec61efa08ac0d908d6213a061c9e514460c34704406f807e28a43b88a22809f257c017c02f0d06163c06c804f096a5aac46184af22f6363401f90d91d32324a027c04f0b26030c03783da8187187c350804f0ea21aa435a86b729d2589a027c02f2ac609fc2c7802f095e36348bd84b501b209ec0198e991b4a31ea017c58f0c3e04a42578d8d030600fc3138685096a5cec12c8ccf005e05246bb85931b5e051402780c30efa1e7c03390d9020e0452027c58f0c3e12bc6c68183007e189c34281491aee12d4b9d825900ce164c6d7814522f6161c667802f29d250a4a2b8019009e37f43bb8e3e825300fc313861f096a1a146d7973b04f209fa069c76d0171028e3b68a28807f00fca6080a3138e011c02181931d322362051c03f298200fc35486a10e461d74393403f807e1aa435080a3007e034c0c986a90d42056c0d0403f807e04a406981930d521a8439294f527fa096a094c0d30e4259e2027c1b5025604a201fc03f01a600dc35486a1009e4dd409e91610e4904f6341803e809f034c01f852503261aa4350804f00bb333c2cf839e807f04f402e861f0fce159402e8e3b01a600dc6fc86270c3e1a1466785a10b46495c74a8451007e35f40c98705005e1c8472a814324fe099c1a2926f03f206d47149355069636f209ec0d300ba187c3f3813d2972435c1b8413d81a6161c02e85a10b4600dc92b8193199e00bc31786b50c3e1f9c2a296790e42129c6fc8e551d2a38ec09f8d7d007e11445fd405d81a6017401bc51b006d017602e80d31b12055435486a10b1e11bc294405d8d521a840a980a30c4e4b0c05c86a90d42054c39280d30b1e064c2cf85a500ba5cd451180490aa901760a980d30b1e00dc14086a90d421c942f085a10b46034c92b858f03261c14667802f0b3e232c5118a25144e27c432b94e10ede35f409e8a2b009254244f28d5d0446) (q (ReplayFast.packedGroup 6 0x12bc25a87032936140422481210b7900ae2c3802b0066104c26140338056130c019802b095e12dc049813d08a602240a1c14914b236240a141498e7a153c3f59509062219341928655086d050e52c90d90e5a36ec57092a107e60da2044ccbf028644a40449457013236ec0e3801906b502266c4808882871cf4341867d0cee19b40a18149254202c41788698829336ec0e383db21b20d9496a853c8287153c75a83b707f104f60158453006600ac09e876d095e150ca74873d0a9e050c1a79141076e0f5430d83e8828712bc6fb854329d21cf42a7834f22820edc1d083a707d2183494f413d895e37dc09e92d1063e105c65f413d9bee1cf465f808d225203b433e86770d6a53a433e8677069e0462049c033005612bc0498385027a11443b68be71926044412c413d8e7a153c2a184511bee45ac3b68be712ca318c6428c9312d204441f58643097a15b41a28dc1037a331c30981f503fe0ea42ee4093805624da046c31f0e22561a019c02b0dfe1164651402b896a12dc2a785830056023401986f7136a39ec753815b0e56282c2f08fe70f9628644f88a1d144a0f641de9192806702340158583095e12d425b854f012604f40a183d3145a05240ae81eb0066053413d812d23a603c42a6415d88120574a6d809c8293153c50c8d8902be53a40b781492c7605740b98a1d0fa654bc1e091d882e727c450e8de3141505761ec8409273e0f044fd8a1d143e57ac50541499d4e1abc32486d510fe0d7c21580231a8e4e7c52e414383c605d430189ed04d20edc1eb84470856313c4a58a390966227c433814313f6286c50f8961144d050e5318a09149621dc53a413d865e153c2f086010bea17b43ab80332c7611346028a19143611cc09e888503d6027c1ec8824827b150c2a0816f02e6177420e91810d75024e257872b0bc217d42f687570e2628644f88a1d144a1414505408d8056160c19784af096a12dc2a7808d0dee26d47538eff02b61cac2f0867d0cee3f9c2f68757089a04f40498512827b153c37b8ea70e5617843ab91b71dfe0cbc28986770cfa150c0bb81790bba2c9c20e8322811b00ac2c184af096a12dc09e872b209e28b442981b1011a102c50c8a1b08e6274c8d281bc811b023451681b10a9e150c6fb8143143a286c1968a18828706c475386490de6189c20789ed037a155209ec02b0b060cbc25784b5096e17847f385ed0b32113409e82c50aad04f62fa963b0bda17842cc832f0a9e46dc0ae85430a2500ae2c1832f096a12dc2c3854f082600ac37b89b51d4e056c39591b70bc219f433b8fe70cda04f41e980930fb215341a7847105a504f6197872b0cee19b433e8683236e1bdc39381431d6a15341eb846113e604f40a2d0d914b1050e2a194d70dc61a3a08cc5430dc64502049d4d70d6a0464383402b8b0e104c2c184af096a12dc0a1872b209e362401583d308161a3c29e852f0292079c165402b805602367ef8eb5081e536c1eb402b80561cac6c4815f29d20234898814480571cac6c48693065e3a9c35780350c921aac6cc87db08560b9c2a680231ebe53a46fb959d0bfa189c1518293081e183405d802b030642840498a88828b0cbc0dd81450fb236ec7ef82b105b34a84179868a83771a4ca7485431bee384c42a83d705621b8c15194db0cc619ec4ae844d01763d7c0154143865e153c2f0867d0cee17d47f385ed0cda11340a181bb0e320c0c38e82c507a61a9c3ec42c58e3a1c6416285dd0a8614fc44c9610858b37341d585410d7506ee33b85f50cfa58ec34185e1065e153c8db815d08e218dc2a18f8b058a13041e981bb05a50b167ef80e9058a103a0a1c9ef0312050c1d7864305b21d1c44f886707450b1696a82e705891c4e70b860307b20edc3bb8713143d1dde5218a2f1256291a3abca5b149629bc52086c91c711c4e94088ad1152219c3bf8e5f12da29b22ccca6314b6282452589df0b3229d2169cabb156e2b0c3648db2827f4f4409f415d8a9a177420e916b0e260b4c0ae4753ae521e0c9bd472d8a9a1c867c58dba8e0f0db40ae82728e031e648634259828a054caa082588dff14cc2c1426d87be51fa017c02f04d90c460178310864b00bc19242bf805e0afa10ac02f04290b4e01782d28dc700bc3f846bb805e334214bc02f052d1ade017904c8d6b00bcb5142e1805e0b82359c02f1b9d0d76017835c8d6300bcab746a9805e4a72353c02f270d1a8601796128d3300bc821468b805e4532340c02f2d6919fe01788b48c6700bc3194679805e249a337c02f117d19b601797508c8b00bc7f04639805e571a318c02f1a7d18be01795da8c4f00bc92f461f805e5a922e5c02f0b95186e017952a8c2b00bc92942f1805e0bc2307c02f127903d601780f486ab00bc1aa460d805e1a022f8c02f28b1177e01794968bbb00bca2a45d7805e42e22eac02f23c5174e01791d68b9300bc31c45c3805e1aea2dec245123516c61f38bea8b4f3aa427f45a58872289a2d1c4e713c916868f389fa8b3f0de480d4599a55e484472f458b824a1ed22c4c3ff0d1656f229bc1630a6d160638391b88adb0f74915456582c62a622abca1f144e282c4e98a1d0dce12f42ce86570d924c044f8455593b2276c4e7896113a90cf64fe833d1479154636e86e9140d14f61ea900883ff3cdc18f81ff2b0d14be0e38ae10262) (ReplayFast.packedGroup 6 0x51c60b933f160d050e6338c89097e058c2a7955b109620ac3f2814d28222e6408084e3184e050c65f414d991212fc36994a1076e309c5cc84af09e631e20a1c52d07e1028e0158579029a028c51089d3143a286409e864b10b2213447d8143097e21644f886d102e6213447d89e51bca28a451289fb0dba1b5c0b793d72d4227b20b9c31726d9050e0b389f113ca379451240a3805615e40b981430146316a0b3c5f5006a351c753872b04521bdca298166814715e45c68579027a2c2c04881010c96083c36b80a282ef12bc6364143805605340b985790a9e050c55b84bf027a14dc426884b0f0a23ec41587e5115e2c0c0bb8b8502021b441e28e9709c6107c63186dd27ce2d240f18c5f044616e448a41e3827a192c36b816f049a4f5c2134177897e1ccc3258137170a1b4463086e527c226949f38bd707b22d2435b84d10c4e27049eb41438af204f42a7814302ee29fa0ddc4af157105de25f91e4828711d425f813d02c614dc426884b10a2205c41587ad02ee024447f844503422e441e281428343192c8dd86d702de0edca848ef109b624220bcc41f29421abc1db814282ef12fc29b884b0fca20ac0bb8af702021b4474b80b9162614d420f8711049905de25f8537109620ac57b8e970af602e20b9cc57005615e463e802b0af204f42a78abb08ea058c29c884d102e5b14583414d8af20534516416fa4525244ab34153826e29d436884bf0e6a216442593e114121bdc753800714dd053609e8acb1912328c6338b99162e058c59d41498632040470c413d879a04f2051c0a3028b051400f810b1db10516a5d85151db1050e05c93b5101d04fe25f84451d2e2bda09ed5350ca60a4c445956b12aa018c13a96f0825f32c458991bd172904865618a7f237a2a4a05ccaf720763a5a051d4e911165422046c16302d22aaa015c58700564c940468b2308064384a4084af092627b4515873113f6286c5058a271432048450f408d8056023405180b913a646c437e91c5080e0f6435584af264a12d4a40844d2a3612dc39d854f143e04f4a4e812f0262019c00f8019272a02c42c1854d0c6e3de434183090c5244a453b8a07142a57ac52b413d9b763e2c30d83d50c52024a090c59d0cb20a24321847323ea21da08cc9ff25d2283a05cc0a3011a00ac99291af090a27b4a40951b095e4a8408c810f13a602e450d8a1d0946287a05cca71140e295c5308a490cb208e421c84bd017104666dd89d281470234015873b014605fc2a194812a3646c425791c50dfa37dc86e89d1080e186c18640e994c2280452681811425028e046802b0e7646bc24292fb095e5204a8d91c522d60ea406589d301460c7a065c543245225ca051c5dd1e6e1c34514408d80564c942578583011a414c134844f014612dca8d91b1238a1aac37e84070a9a18dc7c580cb0e5a3b6c55083d30125032e86c812f026214f4033801f06124e547bc40a3a0a61cec24284b70cca546c8d8866d0d56028c05dca591b120ae40fd80ca8147414c396810f04b102362c184af00564c9439d854f0a8637dc046815d1d525784a8d91b1238a1bf486e84070c360f54314830d1542024e1899136811b37dc242951b290219948e28b2707421934324867d011a2b242318093027d02368b5808c8127227c40b814c811b0c7c7098f370e1a11ba044c11117d100ae0158a2b000600ac51580930112114405186ff0056024c04484af1942131c39e84b7096a02ec046870300661404a3d801d2b3a0484337891b0db217e432485bb04563d5c25840bb8a9a1cb43f58144811b096ca748df701d243648a7808d1979028e04480930056160c2578451096e32f464a8c87087e14340a190cf29d237dc7a4831f033243648104089814600ac37f8ca1098e244ca0e845f21b212dc044813c814700ac37f854f1942028c37b80bb159e2b745718a970da204042578ad30c763a9c57440bb8dee1cf41a784b7096a3a9c4da963b0e5619f433b86b118ca02ec64340a38dfe00ac0498ca11592096c1a7815329d245ac0c180a3081503a60c19339228102ee38084291965028e0a994e922820e8410f81fd07d62ffc0808b7681273304015c02b012602ec51680a3096a160c8cc8913283a3c2c344811f0e5609c4976876523a6369c4b3924702be077c50c8a0b060a4b9c0b940bb8006024e05d8a2d014600ac05d84b7095e160c51684b521de5074049854f143227ec4e98a1d143628949bd91fd1b7d02ee01584af0dfe046405d80e908b205bc3b684510c2631d409a8be707865b1a074c0bb005612dc0a440bb823200ac27484af096a12dc2c38583098e03a40bb87030c3e148401980ab28f6140436c801d08fe110c09086490bee16eca1480b11236189c13b847d045609d415a83d71eae02ec2d7876d034105de0748119095e1db42288dad18c631d43a98be6829b2ae455b8a7f0c86488208cc02b0232160c0a6893702df00cc0aed59d04d1053601584b7023205262c184c70dea0f1c09ec3d30d1e15343f587d8823300ac25a84b70b06131c07489370e06187c01980ab28f6140436c801d02421924a14891b0bee16ec13b822b07ae35541fb8cbe81d312dc0158583096a244ca0e80898112024e4da812121f5022637a83c70b0602247ef8da701d2103c2f694da811353a497a872b0cfa19dc08c4033898e))))) (q (q (q (ReplayFast.packedGroup 6 0x4bb20f3cdbb11d5078e8ca83eb07ba309a0d5d09b0b1a43fa0d1c67128ee46220d0c5f10f6d05e6003859682ef175490b41739cb20d720b7c0431d15059e37a86388187030c2c04153a3f636fa0a6c15f04b9028e99980a3016d051e0d581a31e0d017602e8b4c828b0a5476041439fae3d6c0dc8fc4816707a40f58405016504fe275911e825f20fc50b838b188d04a63b68c84824f2a448e481291569048e2c78006823310e48b9410fa79a1aca07ccc8318ae0e7c4d240e9882a32da05dc64d0ba502e61f58aba815b08841f2947d156100ee13f803a80bf186c7c591d080bb2cfc599818116b100c691e845f1d52496cb28402b82d61b2418c83bd0e8e00c444b8619273100460018a20800f001c015857900be2882003c01100be001c20193252902546c8e284af07fa03a4056805d143902b65088a151842283c28682a680bb28a40c0850d02320a9c5024027943a02e4505400780be004401585790e72153c013864b095e02b425a8007114e049c38185890d460172051c0830b91001e2a7802b0af2004402f8027025e001c50e80ad141612d425b84bf095e192c39c855101f240aca3f836307be0f8cb7f89ed140619a405d86d7014502b60978007143a12fc2578227141602b40878a3d145e28cc2868d8528fe45cc51d83e3086a08244f6410f844e12bc23a8859109a1e1441188af0aa627b41ff8a1b0cba139c08740ad844e12fc07c80e920562164a3f884b06c60f7c41585f31b0a24745018a05083e54f2003c12f095e1b4c0918a1d015a1bdc0038722815b12fc056412f895e1cd450b8a4114b6292c09789cd14f204fc45381270b121a8c26484ff13da425c75482890cc224bc537859b0c7e5bb209fc6c31496298c37085f30a1a29bc93391730dae107c21c892f14e904be369815313f1047e27b8a2881f30cf45064007897e1cd450c8a0b143e27c442c80070da20c644258a252b4e17ac51340ad941627ec50d86e904d9009e02f8011005602b41fa87d5145a03e450c802707ea043e1138a1d13e228a450f88590da214342f9884b24ce289441b886d083e13c4b1492cf021e29542f096a906cd03e61fa87d50da6059c37b80f9143102b602f8a2d0056017c2a7811f143a0e142a889fb13e228a41bc8317095e286c72d80ac823f52940b38a1d143212fc39a811e824704dc24a84b5095e1a2420c411fa55a27ec4f889e5144a1ba418b92b681f328740038a2480bf000c008405d89fe5944331881903d2017402f40c5818a304a05dc6690176047c195839a817719a40f584ff03d2465c17686852d7a3dd42ee40a38c961ce434083b1024613fa02ec08301021722008c02b0af2028c51080a3005615e455f80a30056004402e82190176058439c8121290215e40bf80f9191605842bc8249193e371c44d850d18da2d4495080a11edd03e6a4086d3026e1bc4912872321da36246458c9d289a03e463640bb805601742bc8c1b014700ac008805d014615e40bf89d32902282c0b58a1d2a3628a4b598a1e814700ac008805d0af205fc05180ba81f310e447340bb956e5204609816918ae02ec0628dc7113631545a492a118b2318c050850d1edd03163d98c628177520436981370de248943918c5918c221a462a40a380561ce4008805d024252042bc817f0a9e02ec05195b5109620ac0628abd01f2546c56340c580225464015801100ba02ec05195b5109620ac39c8121290215e40bf854f2a36148c06280f917cd048610a9508818b56d4428929103020314b2b40a395765464a4080a72ae2214494880a2817754645548c172902058caad884b106e30645e7935d18461b4c3788f95000e307a05cc30f1451028e5c48bdb2d16305a02ec02b0af20174510813d0c9654245c68b0b041e31f462d81010dae02440a2405d80ba274c0158011235e01744f69481090a1cd450c8a1d13e227ec50f80a70da20c5c1f381110dde216442587e326ce0d4451381371451017601580110af204f4a849481090a153c02e864b15762adc0908f950dae05bc05d405da902058c39a813d014e028c02e80b9170a2f5c62c83171b721bbc631848b1f2a317a05cc0a702c611d4048955b109a212c428881710561eb422288ff02f206840978be31b72323a051c0a7160e315c20d86472365023e9928a2680bb12fc09e8af71606556c426884b102e20ac3f2813f0172107c8dd864f0dae05bcb1483b7277e087457e83172e550046015857901460044510802b014600442a789d3141605ac51683e5143a12fc9c98851252221241db94a1237627c495683192b0a1b745144011802201742bc8abe80bb00442bc8ca318360f945c683bb0632541c94888b100ba327c36e89bb02ed017609b89a5193900462a7801115962aec5548ab70b0e56d442887ad109620ac0b484bf1526040436883bb07e23a5c48484e3035a1b743738423011e1ee2008c54f02c6050c008939310a24a4402e8dc31826541c5c2405d82c64e4c428929108ea051c1f288fd10920edc02e91bb1721051e0b1939310961f9441584bf16f604043688e971232138c20f8c1f0d5e09343888c228023058c2bc87390a9e051c0a685370a721a4423884751736186c008414d90a24a445c493b3182d051e0b1814718562c648c883bf100e1e1429b85390d22184496f414782c611d429c88512522) (ReplayFast.packedGroup 6 0x1ce43ba803118ae0e2c05c8a1d073e1e144578c83134a0f6440d84d10dee0c840b9829c81730bb405c8a1c873f0dbc94384c515a90bb637b82ec8737322407cd51b01f10e36acb93c481f331f407c8c810636166c5c4848517b60c5c40f8c850e6a0edc1e68b0729021b04053860481f3287463e80031576121440f83852376058caef91c481732f6c55d80b902c603e21c5c00314390e061118b0686ff210c89e4379a7fa3924003436f82c64caa1a8c67325860d421abc64b06ad0d461a88c2286d3164c091435186d21b8444d8b2325762aa45e783d902220dbc3fa835116f50dbe41d84f1182d0da695f8c18831f063c85a4069a1b24ff4086810b0a0601a497941a98352384a1b1c4bd0b3a1bac90343618d3a3a121afd2a324e61a5213cc28907760c644d34213a876084c13c917d2be10d761f089051595090e12192d486b7320416d8bda86af033435443558c5a189406685d685db043c9eb400980120bb2126c0090499064e004819282f300240bc4145801205120aec00902b900ce0048032800f002400341238012048a08ac00902290d16004875c867b00247a8432b80120caa10bc009042d01be004806e820f0024083432d80123fd2192c0091fcd0c7e0048644862300247ef430580123cb2181c0091d690be60048e9080cb0024032420d8012246a0f7c0091389079e0048dcc8333002459340a980122702036c0091369015e00489b280ab002434f40538012267a028c009133500960048024808f00240364045a0260c7a021ce2708d1010643890b7074207ba009cee303863b12004c0510012233402980130b0e01143a082f90062104c1024015839240ba009c05300a20834004c05100a6015418188cd00ae00246a68013002a05f402287410082010c26980990b06079a004c009008e0104333847b095500264668051008e010c054800909fe258c8ce871480130c142c380a9033200240228741119a104c47688ef06222334023894b11e210e44b18a50860b066400480450eda0c14654885d0019066618194e912c6233400a8013036a05ec02080431f260dc48a08199074252da189d0cf11a64082004c00912ed0c163b780448607010402181e906490be600483050089079e4b190b68013199402288cd0082010c1818587290212bc8e2800905f2079c1928313074223ac70983cb0e8a4ee447c85430175079e17c88cd0606161ca408041095e471400480150026010c0bd81e685f323341818587290212bc8e282f900130ff4004431380a6014400a80130082010c02a805702fa3f646a6400d801a2b02181d51b060601164b78015008a004c189817b06590c4e00188cc821319942e44045919a000c05488cd062624fc0228053002a042402882050082010c02b88eb03de150c2bc844109710c4e022805300a20814020804306c101160298051040a0104021804529420e840f3404580a6192c022804300aa0e34189832106da1a7419683a10ea10cb60288053040a0c96020804303cd0c8e1e683b286270154029838d002a23340848051040a01040218983062636ec15c80a90e350c4e3258739119a0144009893f07520e842e480990a86185a188c76d11e50c3682a81c31f4d0b86170840e84f718fc13d430592ee1db44b5430392d61dcc4ad403b8076049a17cc051130d0bce3768cf085db03cc99e817a852b1a1c6334129825232220dbd0ab208a06dc83d40c585da546c17a852b1646000c4f680c5052a0bca17ac2ed00ba546c18d850f264a2c8c1db800313da0314179ca0b1122289a062ca2906f227c202ecd5f05e614ac31484050a56546c98b805d2a360bd406284af08d10bd6179800314550316295951b05da4c5c17a8df32522228c062877302de321217ac52b2a361dcc61142f38ce20c6c3b483fd079d0bb659193172a3646c436d86fb05da0c6c338876907b20ff41db90a5179e01745ee8be517b6167425e848f16e50bb6176931717d10bb6a8d931705da0bc63b98be685db4c5c94d85c513f50b4e5c58bdd06f2324a165c6d12c0d0b162a485470c5651da15ac4c1052b28ac2608295077a282a153c3550e4d0a5626089f084ff19244a7427b897e11d4989427384fe049a138ca2304db28b4134c771145109761ab850080ff01fc70940c38da212fc37483170185096e37186b4833f41240db90b4828736ec86c8142833741a4840819b033e3f1477a90d928ae36ea12cd34527e21bec2f841a1834213ec9aa424d80ca1ada0c9c6d30dea04cc01b84c709fa369c0c9945284931bdca50864b0bea3a9c2db9277006e0e04294404b8392012a115c0ed2689089e9a18037111d08861bf8530843f1bd439390c3235908662368272820b09ac3c7402fa8525424452864d005d036e06d836f066e041209fc13f2245085600189f083b3192c313414d87b205320b7c57126f1005e32486af0daa3a9c4a795791b6e005c49a4103800628b2018c0310a361bd40b7886f0d4607fc3958157092a000c453879709fa514c6c792ed03b6074c0ec876505ea369c2c989ed094e040a018c51b02de1cac0ff81570dea21bc35189bf096a12bc25b89b513321d94018420f881e260c17c4209a3da4b520b7c16f0bfe180428d82090f2e381c0bc420982de1bd428d87270eba07fe0b7851b02f105be28d816e83fb470c51541f582ae)) (q (ReplayFast.packedGroup 6 0x4fe00180670ca61d541e680a5234205fc086874f0e8604fc139840d049d04fe03386530e9e1a8c0018755079a02940bf92ab0e8656748d083b70fce000cacc8d811bb61a8c34e80731c0e14041398447081a0d84600881f17fa206c12f813f2081029698280670ca61f9c3aa83cd021a000c43882071b02566439482a505d602942b092cb18f9029698280670ca61f9c3aa83cd021a000c43882071b02566439482a505d60b9413180a485d710cc2b98a65108e0b9405284db0e223f0c0b08c4a85cb165443842a5800621c46c084331586299455d410d80ce194c3f38e490219098e3888c84810b019c32987e703e60214086d3fd0219021603386530e9e1a743aa83cd00061ce40428893234209cc8d881f3081a098a139d4db27ba04ba131c05f049f0d7466941d58f8a5ac2086c5970085021603386530eaa1ce400183cd024207cca74867f0cd20d74206835e80cf54240338263000629fc5498a731575019e12781f304c6000c982873929ae04346c4851527fa019c34b823504e618bc36981d50ae602143888ada83ab000c0ea8711172a2b6c5418e6315cd09ce34e966a84c7542412781f30e2a093c0fb82630fd211a2131c1f327fa165a007c1f30582062c007425f800630ec6768ba726522b52127c24f04be02441318f070ac215cc63e95492595098e98280031bb608d49f980910ae62e2464082231e25097e1278573160d093e001930504be022c0488b0f04c6093c6c08e4908662994583424f84c64c1412f8091161e000c063824f150229f42148101202e3604219424f84c6097c12780912d2a0e9c1d283a1260a000c6c084331bb608d41038b0f0e721fa4b3580d72b321a74145836b095e3a1c8a58e670bc217743418471253e3124172424f84c6000c0bf824f040d098e12f809104c6535c3ca8fd484c7000c12f80910116000443890d9058229fa12fd5091e0a000c6ed93050fd2035c7248ed7000608d4788820502ae05647938f470e220cdc5ca42599b8e101a126c5271c4d08f61038e26847702d433385d681b704e406d41218e7604820efc607216d07764c986b4832f0004761418784964c8a06cc0d90549049e0da82728237346c12641178e760962070c63506a903060ef9292803b007405e910b225e1c3c5ca40bd8666438a058c11b05d500763dd812704e61db4552400d8bf61caa000d457211a49146c481dd003a000492290d92722003486c841109fd0036713800c803b4ff4922400183ba1a5c00184af03ba097c883869b04ce030492290d9075604e407080cd254202c416682ef003a098c1a58349032e00040c385bf1d5213a42e081170f4608f2000c0bd2872000411d4349a48a033405880191129061e86481871e850b3e252868b06aa183a0eec25f248a03240a881dd0409097e922825f1e72061c85f80c902a20d32131c2cf2131097e1cf924504be362434b425f873e491486c83ab01c20e8c3858373069204e44a887a50ffa098c1d7837b04be099c34d8d65059e2a7a1d7c39f07624912131c39f248a43641d580e1074625443d287fd02720d241d7826306f60ec638893fd032d0ebe84981871e210eae7708187206d0e8e86c88ba873f000c2f292448737000c10342a58cf619b201ec465085500a601e82a500510e0e2358595258d08ae0e9822a8683344c565433ba0223f140e28fb2867332b41f683e507d62d4c60e93d717c10bfe86c93fd0a010bb67b38caa851b1e84088843905fd054e2ac815324d50a2e0a58e6a84f729bc07d8a668483169450d41698b26001a097c309051e59fa07ec309051e0ffcb3f91ed2da500ae2ad802a81f732246338559085212fc07d82410a6603f450b80031d2e04bcadf882681fb319c2ac842908ea12fc1c182410d9e0a4c0b4884d10961e1447d882b114249e413584e50672157c07e8a7a82d3216463340fd879a194caba40fb85da090407d85ab01fa209c0b48cd5148209ae25f855d1d2d05a607e881305da03ec2d585a908ea32242ac848881fb322412082ed071e03ec2d485ab01fa4964ada81690ab211d46298a7b02de520c44f4169848203f492c83190d9e166c39a84bf106656d42ac82ed04821b3c13d86db0bc2142438493cb14f103f68d1925919aa29049a0861902d103ee1cf861901f6496407e8cd5148205a625f855d2c1503f61cf86190c160e6c64440fb873e0a2c146860b04820c6417686cf10ae1e9c3f083a30b66220493c84250842296c4d080030ac205a41dd8adf06820cec07e80fb04d61decb84877c873f09041cf84bf18ae296c0b49341100e1e14995439f873e090442b83a324f2296cab8929926810e8e3f0831919aa29041dd972a873f09048d19341148209048d1934108ea18fc52d839b885215645fa4383945a09046338c89237a2c5a176cc67191210a42ac84bf048238ac42f882f1d2e28b2120cba117620904426955b13f2000c2b24241976218fc2ac842908ea520a065c241043502e61c580b918fa04f462b8a1d014e479458340b9943a02e41cd80cb22a631fa07cc1f71575032e05c839b01f231f409e82ed070a207c1c181d92a12315c2b084af1f7a042c8928f291ff6032c0c6907a8707207c1c2881b081e4462176c703078e04f463e8369053a315c9f9856108363d2a14ec3830e2902e63f4854f294204dc369839b18fa) (q (ReplayFast.packedGroup 6 0x474c10c938c84371a0c13782750bb21ab410d42a380ae1fca064c0c91d0e3bda14dd53b2316131c2d685a6852f08ac4a68178852b1c0c31c413b80064d6a00ac13b1f4a00547b9427b9b7609ea13fd3fd06f239242cb427b83d2274a13bc3ed0b610996a37927b0d0900e614383190b361ccc01c878a84771a8c36b92ab04f50816724834e80b707dc8344051852e016c02841fb84464b220a4c161029107763f486d30dee036c01487268113022464a40458e7e3e2c066862704750016022800483770da4b35404b945a012c4fd41998b4228b20c9c003158d05a6001814482cb000c5578a9515ce059456c4049820201220aec36f279e45a207dc0fb1969055e14d85c8828b055ca8d8145000a0d020a2c005028a114c0ae8ac3028a2b1c0b485e32e3905a60028ac902ba2b0c55d8ab7028a10a4715845310be52044178abd03f64ae20a2cac103762b040188abd09222adc55d815d158610a4002814502d2064c01482630d3a3bfc2ff85ed089a26145624193958200c455e8ab9156e2aec0ae8ac3085200140a2816911ea098c562944d28da26120b4c0db23fe45520aecac102ae274c5498abb000a2b243648145156e5ca4080889d105600c455e857b1aa1055e0ab8a93000a2b2455b8abb02d219cc0ae889b2586227454e8ac70fca5a5c4e941699512199455d918f0ec61da455e86fd07b212f45498a9d062e2aec0028ac90d921cc499292c3158a0ae4a85415d82de40d40b783b724b9055e002845282270da498240f382ae084a002c00515822adc4e9802d02d200145608ab713a6036c0164005956e274c2c380f302ba2aec0c98abd0a16161c4e9800523622b2c157866715762af425e8ab7131212b4561963b0852044c8a885e1055249da0aecabb03262af425e87390d56192c002820508f6199ca138aa902ba07742e480e705060664a508137244a1bdc25683b726722b145658a9d085616740f188c1228a137c8084199800a2b1c0cc82b2840b2aec0c98abd0a16161c4e98ab70c96001430a847b0cce509c53f95490dc60244a5085271e91064e0c9800529022b2c2c3807d05ad064e2c38ab713a603ce2be802c800b2ae455d864b000a2b2c13287e929421b4c09b8579158a2b0455b86e504e62af409981670dea00dc0c983a501e6081496e4273897a22dc21c850b104109960028acb158e2adc3b88ac10af200b44e9400595761d0ca40951b0dbe4c9455e8ac5000a2ada0cccac7033246c418d86fd15765c9c5564199958e55ec3328769157611ec3328273017606641d089d3156e29fca8484630c920244561963b04c909ce55481812a322a72131c0290e5509862c9820684bf35fca0382e90c9a18c212ec0a116b1096e12d80a116ba1db45ad425b98f21db463b423198f23c0463b41a786fe401c0d38f328427000c6a942058d720972087c0370e3e043a101c579072d076e7aa8ebf034e3e7a0eac365290d033ea60820305260ecc35293bb052608140ea81db05c6080c00183fd07661ab43528861019e084c100833d09a9084e0ea820507fa0a4c10183b306421ab43df953704fe084a102c2031bb61e6c10282312a6d081614982030766218439f832103aa19444c1867e84075abc43041d590c25abc9fd419ba97205e20a3d3b9028e384a084c73b0211063e2e590e704b5050e312862d02860e9c8a04143a58a07720a0c19b028606140c740d9a7b638d204cc29518c9015607d8ce8805312bc0bc85930051012e1ef8a0a805312dc3f4817902ae0cbc018820506ea00a433680990cd2198c00d89ed2abe515c086832f22023ea406c82d1221100a6025817902ae08143f4803106ea0c946c4810d096a083402a899904ee40948ac910922ba3d2c846910121e2050422d8028809705e40ab82050062362408681d715ca3a1c25a80551332409482b91591f52452c88491010282012a086c54f0fd204340ea8c8683db12d4341832b0a4a1caa0eac10d072228720a2cac90ae22ada09fc7330dd210f48dc41279396135c806410d8a9e1fa4b6b40ff896e0e0c69e40f5838e07b44e940db8b22048a062c019003e1c0c2c540a58eda27aa046c7731451021690f86f9018901f637a94a1006e3a9c3f486d30c961ce4333857d2c7611ec8c384790b921b8c07a8145079d019e3b78a22809b42f481984eb2175010e0168c568073216c3f289150e1e1b02016c003260a019c32987550fce0f34086804328ae0adc15e802d00725abc0678d812b32347410280990866052c03e820318fa15840468f7120e241b48438fc320f2422481680bf08ae036a01cc02d00ce194c3aa8043010a0f34001873929d219fc315820318fa15840469066805b019c329875500860af415b9457021a021415193050ae602947ea8f81213e00b484980ff020200e405f8261009a58ec862404d8852108c02640a58ae6019c3298755008604341e68003260a5abc0678d81013210cc03e82030496421ca018fc28087043403386530e9e1a8c3aa83cd0fce000c98280a502fe56748d0843100861d0c09f857304be376c6c095990f7a07549e2805702960c2488d840d06c20ae4093843a83ab194c0ea425f80ce194c3f3874f0d4602140018755079a02940bf93052b3a10c4021813f0ae604348628fd50852093e0808b908087000c10380430a8a11ac9a1847b0971) (ReplayFast.packedGroup 6 0x21c50f84bd0dce142c32594a10cce172403d8a250b8e00fc18c8223141652944f2407b806a360c03d82112a19021e008807c80cb00443ba4039805e004401c951b1452308c001814502c232a40fb83bb06323214140856904f238645ac83d9257500e6a8d8039028a01940178a290022081ca40831b238a0d3c1e683a100e3128452c4065802200e41038145005e546c64f8a2902c60c6c8e2934900b632a202cc2811fad01561e2815c8087012405c4039805e000c1fe8487145100be01780392902000c02a8043143d015617a8a1a80870044382802f08d2144402a86e10072010c0018a0b07fa245c148854f0232288202ac039005e000c02a83fd252e289a02ac02f0436010e01780390716000c0c0840313f500e601780030e0a0044138402f8e0a0044234804300aa010c332814500721b1438280112902149c50e8a1f0dc212f403286fd090a226c90f8a0b13da286c39b831901420d8c513824521f20a2400886650e720f641ab8d7b091e12641db83590d0611b42f4802f00b1019625e838526b627ec7288e4d0cea20d492740558e0a52048094039828a07dc00882070e0a010c01c9519070a207c85540438ee20accb3b870504da00441038771191200e608097011fae4ff4867402d82fe061c834401180220da4b7a4011805a004429980390172044c0388a24805b0da402a808703761af40088533007202e42ae84bf008604041b481690a6e212c41584e304d6213447d8003027a00b40898c5f0e1a245481d404386d207e201cc3690072282c0168c1280730da41018113002201541b480390ca61d541db80fb00860194038c4af1432054c50d4065897e000c2ae82190289010e0218c1f00ca2892021c04314a5019625f855d0432059201cc011022603ec00881130072305c60f84af1826054c60a403980ca00e400881132bce12bc6388c5503f62e1a032c039095e2c1201cc011022600e45878b0702a62c0a01cc03900ca044c5c8406580aa00e45ca86dd050e197400884770e6a166c320887d115a248410a814480730a1c32e801108ee015439a8113077201941f283e300e2029c2cd82232d6e00e43c38785252a064c64287c710b2125c04a82ac814f0154008811302ca2892038c1130c82191c62f406587721974a31806525221904458875f0dba32c2032c65d0229015603280551431019602a8a1d0226015451280110ab211d402a86d30c7e10a44f88065102a1222032c4290d9a156425f873510b620ac7159279123213842f083310a12391c36d872280ab004408987e9021a036c01894a103ba001c13183b703e6178402a80030e6a0514053816306de212c42887ad035a01945c4835b18f501963f6824e80ab000c02a8c57028a2e140618bd680230da4089801100ca31f4b1d87e92d2a01c42ca827f2cd61a9434e84b7096a192c39c8ddb2b32381c88d848306d60db49a491ed019604f4a8492451441032e1e7840d025e19a43584071acd61a8c34e806500e2032c17f95090e2a2882065c59700e2147410684b5095e192c03280110e7204f410b80cb00be19a420582d90485032e0bf840d2542071c07a802d159901c62cb87e900ca394c0aa829d1441019600880fd2562192c2bc96b10226037c31582652d2a535ca9d803d2cd608ec032859700e228c406589d3143207c411f8a1c819703fc2cb4071890218dc35280090a3a083412286212c2a0494065802480cb4ac425785791bee12dc25a953b007a59ac351969508ba16548e7806500e200cc0044071ad2a00f4b3586a50d3a2b9422394d7079e07c4068836b036200b4021810118b22a2c093900e80cb473ca6b815f2a760e34341830b079e07c41458065054601c40d8c1b126b64462038c1f3005a010c0808c59223601c41f782b917de19740e541e183c2102a11fca250852414486381bf228908ee2bc823a81bf15e406f823b93e207e60168b8481bf044c2bc86530e9e1a8c8c48755079a0edc3f38145010e1b7411d8a19141607e4512811f1436166c31f80df275108ee0168c1326523152101c043143903f62bc8a2d005a319a06fc64b0e720a0c14489ed00be0c24a6d866906ae12d433f967f2506476a008c1130e72037c00885cf0af239041cb83b7079e23249588003042a086c4e686530476057c5208a6f06325ac4525863f0b3611c431584b70d6203f44f6866121c9037e06f85cf0021037e0018a210006044c39c8579040639044f88a0b1432047c1db88c9079e4ac418c8a250d461d240af859b0c7e46242a28a1b08e218ac32e80df096e0a2435880fd13d9086e0018a0a84334c3429b406580ca1d6c2a241298252321a0f0c6f7054d045614384770e66518c1c3929111521a32060c30f1439021e631802d145100ee9928cb6803b101c6af400980120da491d862b060a59b46739163006200740e980c103c23c2c0bc823f26e252e41618003070a04ec50e8ff3222a137488b401d896a12dc91d862b0c6e188ca9d918b098e0a6c28e820d0432086c356866b0a9500261b4916319ce0a5ca74941d053601cca5c800907b2102c99c81df1c821352004d163052e0a6ca5c80730a3a1464a0e953b2476021c00494e91f16339c8c584c7096e083410c805300761a0c08a8217065654341ac83cf2d2a007201dc62b0c6e0bec01d8cd3023d086631586370436)))) (q (q (ReplayFast.packedGroup 6 0xc440b8823c801701241ec801100aa511c1ae8311079a0e94103846900ca01642a294d70e96552414a826d0a4e0c4c0058f0680b3004402a83d9288e0d7402484690622081c1e687390c4618ac2a186a100b202ac38a826c80b3150c024805880cb0044006931880b300441264055913600d43ad81d880930f6424380490069014631b862b090211fc2e682f919fa133c2e1404f83c6013a026c5430e9d01261ec8311009215043f4404987b2121c35b81450072010e0068b9880730fac0068b72800b11ec01c80490e9a013400286670dc5001623d80050076012402190b306b9013e4dc8144808711ec01c8005007601243a6874b008601342a08059001a0044103931921810136021803900921d2c008803b040e1ce48c394270d5605cc02680490076001423d804f0092509c0218051236e362401d91870022081c00683cd13e201c4034405180761ce401c80490e9a0044002847b044e0194028840d03ce0152034c03b0289014601c80490e9a11ec25d809d00a1019601c942700220124021803b0e72461c3a586ab02e6081c026405980b2103c33c840a80b3177c027c04f079d015633385c880a311ec028404f89761032026cae102890126a5080438022001400682d508d100fe860858d229100ee0068214800b003410a8011040e4a6c912852708d219c439c91b1238a0d5cabd86fd21ba001201cc1a3002200345cc8b8f0fd209f201ac00d028a2e641f28b7a803b1dcc01c803f00860074a408085006a37cc402886718ea324c43b803a806b00fc01a82f0803b00fc01a82f1028a012401f8039006a1dcc166838f0f5e007463a4049807e0232021c03f0ee65b8a01fd51b00731dbc1c7874128b60b341c7803505861dbc4ba897117d600fc0da877305121cc46f9880510064a443e888671146010c65d865b04721bb444882dd0f920bcc16f92a504ce115405f81390bce041436387fb00720df2021c9370b0e1d0433186f3131232d4a18896c807f0e3c3b7803505121d045f5814528b64a3494888a318ce05bc64440398fc60c6432d828904721bb444882dd26ce1f2417992a505be0d4c133837701c602fc27684552c6d00d63b795190206546401c876f0b0e0a24166838f0e821efc1ae86f71732250431e8cb50daa17d401a8725043a0dcc75540398ee61dbc2b78567190a546c516400d805e00340088ca91452000c0a2820703ee318c01c8c9f005a04f402a8b12807300bc008800d195228a4001814503ee081c1a78058801b00e4008803f00060514021864f23764c141db804900d200346568c1d2d4e1ccc18c816107ca0e5440187e511ca0dcc2178133194e0b2c646400d80860044024803f0006081c0a2803903ee00346138c8902c2040402794d71fad00360219305009246ec1db803f001a305c09b8064801b00fc001814503ee010c98280490a9e46ec1db8039020200341f28148801b46ec00883cf040e1b4c39c804d02ee1aac006404d8022092403d840b1f9d00360088207028a1b4c39c90d902ee36249fe810b0dea1bcc37b800d03c2008460c844b17da0132027c04f1f6901a60248043260a153c8dd83b7002200fc0018207028a00e40bf818700b600440018145183a326419c8319207e31fa027cd8927fa34c2024c6d3007e010ca52864f0022000c10387930136012463f80f908363c1a024c6d300865294024803f0022000c1038145020201f40278069161901f608080110006051462e806983ee3f5a027c03f02021b4c02194a50092193c3c9809b01223b62024c5150216007c7b04043807e00e4a5083b7009252940218cb5162e088c63387811911010e027804929420edc01f8003028a01a4299804280d3004401f8003028a013c0fb804929420edc09b864b040e1b4c043806918fa2f7c08080c280d3004401f8003028a013c0fb8049294a04dc10386d32c76029c372806927ce01f4065809517b5032e08080c317ae46f45f140c38dee0afc7eb407d95fa046c57940698022000c0a281f729420edc3f4854f026e081c36988ad115622a41e8882b0f52030c08088b90366032c048903b16123f4437a807d098e01a2065cc590c3e2f5a061cc5719022c1c5ed849d012b046c5a640878006051439994a5062e0fac3748087014e16744d288ab012a1f9406183811901030e47290f706e604cc5848223191d029e5888c83195e46f46304095915a22ac40b83d10fca5cac62b8c81160e49d424e8c69169a11ec33c4087800605141f5831718fa089464e972b13862692027c01118fe00446528049294a2c34b56803e809352841db8137002200fc0018145007201246568ca7183a1b9432b83191376013c637807d1919012601c803f0006528400883cf00f60edc3f4854f026e081c0a286d30e7207dc0438c271842269445588a910561ea460b8101009222e40d681b3183630640af808b0dea01f401b84c700d2078451b4087800605140fb803900f6153c39c831902c24d3440387ab035e022c043840d0cd204bc18483570411021e008814503ee081c860407b8e720f6402f835c80cb0c64001814503ee153c1f2934d02924a444589174807f00443698a19007228b45118a1d1dca00fc50d8473294204dc51386e504e6287c37a80370e463a9c2f08c49144900fe00880651dca287450c8039145a1ccc511873908f6) (q (ReplayFast.packedGroup 6 0x12bc95086fd004605e42c786fb26aa00ec0a2806b9b760e840a3403b93a609ec9dc87450a3d008e01191c507fa1bf437d93f10036021437c8d810b2a12bc2c9844d058a00ea011d1c507fa0fec00d80850dfa1be437d83a1095e36042ca93f1089a024c0a280230e8a164c031c105096a113201dc0ab0209008e047809d0146021a00dc6f108d21bc433280850dfa1be437d869d238a0fec1fe803b0112095c12a810b0046006c0358063089602bc25584b8814703f404d408981122f9c65b8b59022208e481e811726aa06aa044c7730a220274047809b011208e481e935521fd021637d8085191a03dc37d873b01460fec591805f1611028e07b86fd0df21bc437d873b238a1d841fe8b090c9a02ec25780a302162d3c5ee8c91028a31ac11c80a1070a0b4c7c6410ba61e471c8e9410382064b6c1da40f78df61bc48d786650dfa1be45ee8c91169e0a14870814507ce324c5ee82d317160c5c2cf80f7120617841808d63191d021637886fb023a1bec04241098cd2193433f812e81fb08e432d828c8003000407e8870820b415c8ab915882070a6499940ff9c66060c86c81bc81fb436416040fb8e4e0d1439140f9833e420207bc65b0dda551a07ac73126f9001600282308133001404c4089800a0222075c00505d903a600281fc81cb001415a40e3800a0eb206fc0050311036e002837481a7001426a40d1800a3d5a065c005098101d60028074818b001459240c3800a3aea05fc005275d02e60028854816700146d640ad800a4baa055c005094d02a600287fe814f0014632409d800a2fa204dc00516b502560028a2a812300142bf408f800a32e2046c0051849021e0028c76810b001464a4081800a330203fc005194101f600283d680f700145cb4071800a321a034c0050db1019600283d280bb0174032914309b2402a032c4db09ae403a02ecaed228d016e03f817a80b300142c14055895e3a1a028c005021a04a2027c87b25b62b82026c04d235e0d42026d481192647141ec922b145101260268567005a5b8caf5402d80920144016804e80a30f0c503404fa3621b6c027402d8ae200b2027c6c9097a463418c8b94809b5bac024c0050f7e001402484e90b0e104c26a40498d920044024804d015a0c745518a07078615d40b093a111524a042578bf2809b010c36484bd00921b9c056804d140e0f0c2ba918c809b0124056922b023d01266088aef0ada2732021cfab077a1cc4021932501d20b2c3d9889d02dd010e3b689368077001411640399f020b047b890d9091900d67b581951d6d00be017819d11bd00ce002825b04b900be7a7818b1e9900b60868bee804b00140944019aa7600ca008c0050f7d003600285848017422c810818d1e91001601c8011004a0034382800523621a74b35854f00061214a408469005e2e2c5b980350bde0512002c02500220e6c01c8121007200343828011004a00eca4084690c9600640fb81451646001452c90d903d20334a56802d01060422002c039001a1c14008802508d200640fb8145164600ec332864b0016001439c87c30d02172c1508fbd0211006601c800d0e0a0044a40801908d100ee00687050022009401c84690016001402e820702fe0514125805a8073010c0068011285d00b6005805d004a03ac07281e9010202ca00cd013003100360128003028a00b40068393008500b6012800300ca0044103864b000a00340278035172a3a3c0b194a1005a016c1db84a9292200e41f685df165602a43134035800a00345c64021859e0b62005c00b004a000ca5280508033004429390ce8017002c0068b94801700bc10a80650022081c00584690a4e2a3c867400b8076002c35293bb00ca0f34026400ba902004400584cb0042006413840218e72012200cc0030022002c2658019003e008432980050e7200d438180c5024a0c7c1e3936125e203dc3de836102fe0ea49a4956a806b00440018065040e0e148558011000611a40328207000a120c15c8937243200d40bf400b8076002a01ac005079a4cdc05c814d0069002e005803500a30194026c011040e001401640498da61bd42e1403585260c8a005c653000a05fca48943302fa0f3403c82c7059209d44aa4005804a000c0268005009e01240a2800d294204dc1db800b079a2e4c5c38b85008627c45c48b7b0dca26ec1398315006a2e2a005c04d0086012409b8005009e00340058b8513e22e4c4d2916d170e204c93a8af6809f00440068b8e809b546c024c01108d20014024804d0022404c2938207028a433c0fb8a1b1452287450f8a190dc209cc047404d8022404c2938207028a433cb3b81f704d101260088469001a520413e8042806b1b4c0b3400b8016009600689f08017002c012830307b252f401a96392a92521c73e864b00a6189c0088207028500d600594a106360142012c00b063600d2005c00b07b200948e2804e804b192c024802500160f6418883a702120142012c00b00920f6431580250d3a1dac02840258c460f64012804d062101460a28039126d0096315800b07b21da4027400b80920f64002873900161a8c3558055004a18ac02890f906b90096008820707b201240058055098e034c26684cf0d561ce402c85490e9a1d9c1ae82470cd2055c0124059898e004423485270a82389a02ac4c7002211a429386ab0d46) (ReplayFast.packedGroup 6 0x1440a29245032a43644a240518036010c01d83690b2a0bf4846908b1f8a1364028401b8036005a02dc3691289007600d801c8097509c06440438086012639e80ab00b23aba021c03b02f20514021805b009601248b180aa809305140218dbb00b6012c0a7810d0711010e02193fd00ed010e00b803b00ca0da40248043004218748c7945710e2165c28d80d2809300ec03280770a360004024407782f200ea024c08500fa01241d94065802e515c7c5804900ca008430e8077076602ec03e4077802e01240328145064203bc1ce80f900ee0ba443080d080ef033405a8089081d019602180bd0769016e1b4803b802e016c86c8077013e00ec9e494570122065c51182071c4e016c0328077010a020c05f40858d4a0c840d04083829e0084235862504420eca03bc03b012200ec10381452792012a032c73f0076061c6f0405b80760514103809127924e4201dc03b040e016c390814480b7016c00b848100ee11ec9eb80b700c901de056813080cb051478f820b1b7602b4095805b81e20312024c29901c100e60a28035809206f2019c083093e52b2000c0650066000c0a280010e7e00ac1c28035042605440a58ffb208a016c7cd81c90072446488881a51e5218cc15d801b05c1016e6ed945704be016c0e740658066000c0a280010e7e00ac1c28035042605440a580cf208a00e47cd9457039e02e402dc05f121d00e60e181c920f602e488c403580020e140158033000605148558035038206fc7cd904528ae436424d4035806600040158385007242ac01a8003028a446404d82972a4100e685580030072051201ac3850056000c0a290ab015202740fb83c9222200d488c80b9007306dc83d90d9030a3fea01acbe107ce0fac5a991af126d00ce00d80d2800b016c0024001890a0004069402f87b2077c86c806a801f06a49dc400181c602141f9848500ca0514002803300024be41098151004a003c7218f5a801f032c059400181860da401a808507e6038c0328145090a001401980c307b20004a5c94e903bd00060a2800100ee00e4017815501ba0832000c14503be000486c81e5001d00d62cb80c2801f003c01a40c3890a004204dc3a128ae030a042c09b059a02141498321076a1214032814501c60014081803303a22e64a6b8025019704047ad409b80ca1cfc065805f0135038e24280fa819712145ae80650e7e017a042c48501a5019600183f50109016e2488032808b19340224049901a2a9a021cae103d6051200bc04300b6081c024805b06d2005c063806501965abc0d340c1a2963ea40e49056811f44b482481c91f41016e03280430092005c0a280cb00b60cfca2b8e1280b7019400b805b2281021e00690b680b7005c0658065008601240a290d901ce016a024c0c1010e01240328091011d03060328369011f021c072801700860514385833521b2515c04740b18296084a043c04304c2021ca2b80e5002e010c03282fd0161021e02180c1010e02aa060c145068e2512043c0170e7a152472486230c5619fc922404f82b2084a026c0730cfa1caa024c0170086051404680650fb2515c0a04017803a034c00b80268087000c50580270086005c06940438006546c51484030181005e37a8016805b000c013402b810e006c07b80870cca04ec15c881f01c60e3c7d583190056120c8c782d3008601242b591c5009e0f64026802c810f038c49b81350eda2f9c059801102760ae440f808701f60fba07bc42d1f55021e18b80e301ee1cc41f5937b115622a43f1883724620aac2418009009e0b4c33484bd02220b6cad3927d09ea32c465b8237086a17a42ed404f80120b4c071872f009e04ec40f82b9010e12f449b840f04ee197c059876d1d0204fc5f3404f82760fbc3978009057203f449b840f009d03f68e284070037006c8d8404f809e074207dc4af002103de35f86cb1729026e69b809a817b0c84b6140a18b2a03ea043c089010d027610a9318812702840e680931f5100ae0b5802b077a0c64305860907324a64aab408d836a0812027d3ef009d020605e89f080eb01d404684870101023603a8487195a051451682072cee15bc00690d080eb1d640a283e507da0fac0468c1d00ea2f8439f80f6811b05141f28b350ede0fac1f68759011a01d404e80f780be03a603e87b081870d0c430406d8b2a035c23593ad00da0a7a057c307174d028e5988024812707cc09140198c5618dc38185070a0214647ba89950b69001e0038018811f3db47b193848113006c90f4027804e287a025c4f921a1009e00e8a2d012a019c00e8a2d004e005c50c86f70de6012c5138657095e286c12084732502519c456402781a60076013801d238a54642034027a38a10044fd867314164b0c970401d88060074013408784b2471200ec6f1002f282c04389ed002e288c00e8094810f0cbc33480870c9a19fc032939e810f02543348989002e288c505876f145a28944f2889b27861b1c4fd89d301864d9200bc095095e286c50c8031143e04345058017144a166c36380e908e6190c3a3889f112e46c4411916d1e4628b494089ed0cba0f647c385a2810b511c069403b801a1522011d0ad036a3e74b9781b924aa41f200dd1c507fa1bf437d801b004605e49aa83fb0de212bc950803b070a038cac3814480771cec8e28761003612dc33683fd07f6))) (q (ReplayFast.packedGroup 6 0x83c0058ddb074254d41299111005617b4a91400f806600240eb8055040d003600b80330012075c002801b081e0e8400e830901a10026002803304560e6c1b484af000e3a1c001814500120302005c06d000a081c6ed8029269d000600b80331326001400780130066003c1d080d1000a002c0a280011c2649540308e350019002e0008033001e0e84a2b800b010d003e01994d7001e00040a280110066264c0028019074e01f41588045006a253407692f5031e1cac31585dc803300040a280110066264c0028019002a4cdc08392db006a1ab43528033000a396492a40198066051400280d100ea303403c9457012e0184011400f800205140088033001e00d4a2b94d70e29003e019800526de253497a916b043e389c0128c7e80030da4019819b0066001400b873f0002000c0868031028a45ac007804112225524009c015081d003ea2b87148003005c0008005070a00ac03e80d10a750026009807f0ac2029a002c033001e002c0048003000a081caa49140801f002403e400ba9ae00ca002c007001201f401980032922002c6ed80050dee007c19087b1009e03cc058836d04a2252c37b836d0ba2098a005c1230066000c007800b095e4b6a007c003003e0024074400b800600cc00f8009028a002c00780d90031003e0018033003e001c007400ba1b200cc00495490e2900160018005001500660358034801f000c0a280190e2a38cc01a83710742003a00cc00927d21c52002c369005a00641f9800900060514002954925f600ba002c02d00320fcc48780091c6e0e842428003028a0bf42578005004d0066001802d090a05141b48037016212bc7438018806f000c0048145095e55246fb871521b200d2013c0d103b500260018039006e00e40138003003e54b401d8ddb1b02001c0679535045e015c05880088077000c0198039003e0a4c013952d000e026c9fb8123028a00bc719800f06e100e600b8293004e4fdc01c803b007a2e3c38b8c7e807b009c0018017028a081c01c829327ee00ec0fb90b48077000c103814501d6037c0fb876f1fae01ec08080708073009ca8f8016804f009c0008016806f000400f40338006002a013c0330006002c00b83a1004e0114001800b040e051401c807501fd009e00180270066005c00583a1040e05140468045006a01d45189011007e43045278b8e806700cc01380030016007c1d08ae501e64272019c0270dee000c016800b000e0e840bc8a31021e4272016c003003d009e00b8037000600c4103800b103a0e8403a803f18fe2e3c0809010804b01d402e401f803e002a010c0950042019c0168027004a0004086803300421d6401d84af008500ee39f801507e6017a012c0210eb2034c0128a21021a279401d803c80870084019814513da0fb4012803d00161b9c0af92db131e024c5224025800e0092019c02100ce001c01e8033144100f60168a1e806700b40138033007a27944f886cb0526008439886e7098a2864945937310960edc41b920d13f63a3407a8a25144e1b54277403d805a009c0108001014900ce0038033021a00b450f8a2100772864945878511424da44f8403394521db4010402d80421d64069803100cd0096511876f0043006c516400d828a0034017401d803a005c012832103ea00b410394a921c20082016c01d002e0094190822b065200b40a2808f000e4faa016c017003a009435694bd018e0354100802d04ea5434a1d804708ce0002016c3070429009600b94bd018e035497193372c9a524c1c6950d0036000c0e9808106ce0662010c15b0021007e003817e803b005c0eb80d505ee444400e800100561ec41c6401d83ae081c06a82f7003a07b41c6401d83ae081c0039491278a056406a8e6105ee002600d830904c6145c7d7840e800f0da400d80070012000c00e85470d461aac05080d2801354ec00384af028a002c6ed8d811d0e031c06b859529d2381c8e7803d0536111c00486af021a098c4a5806f00c6030434185450c6e02e4b3d823501a22cc405740098036005c00080088033030406980990ae60092004c07d01a2028a003c01f03fe007c263800706d21512003c01f002e002430f8069000e14740b6800b0002131c257863700a60064010832704520cb2010c01700fa075200fc01f0042036c00e802716c20da401985488043007c2578df70015007e00f802d028a008401a402d803e00740f44021803e0da49dc8dbb29d2006c01081470095008605c8dba803f00841b483050b2e007c0a7812d02da00b2010c00b146205e200ec175002d0056326828f02120c2402f80212aa2102c17380008027158c2bb8c5a8017010c1a3801d028a004c8e2800b0096417a005c01d0026051400a91c5001500760a2805100260054a2b801d008606342f2833a803b3b8c0e28f3a802700ec0248013003a0da40a289450097043406940138092010c028803b028a01340098d430096064402d404d809200ec045836900c9012e7ad81c31f650126021803b28ae1794024836924890126021804904660074010804d01a5002e0058509008608cc06991b700960162005c04300e6002c01d8369021a4562005c0510086020c042807705fa002c069408580e6010a041c043003a0d1c03980510086051403b90550016070c2f28fa680ef376c6c0814503de515c0a5830c80cb) (q (ReplayFast.packedGroup 1 0x160038017006600240eb80050036103c39f8014800f0344003800f0015001e019800903ae001c103400b806600240eb8017040e006c00683a9000a) (ReplayFast.packedGroup 0 0x420014001801b0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37324 : (runProg 6 (evenMask 217) (s37324,get4 s37324 0) p37324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h47 h64 h78 h90 h96 h102 h104 h106 h111 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37324 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,Z7129,(R u1 Z6 1)⟩,⟨Z791,(R Z4804 u78 78),Z791,Z791⟩,⟨Z1597,(R Z5472 u106 106),Z1597,Z1597⟩,⟨(R u120 Z2710 120),Z6350,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u65 Z213 65),Z3835,(R (R Z7359 u47 47) u111 111),(R u65 Z213 65)⟩,⟨Z1018,(R Z4911 u106 106),Z1018,Z1018⟩,⟨(R u117 Z1917 117),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 (R u104 Z2901 104) 120),(R (R Z6589 u47 47) u111 111),(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨Z459,Z4182,(R (R Z7627 u47 47) u111 111),Z459⟩,⟨Z1182,(R (R Z5102 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z2238 u111 111),Z5741,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3040 121),Z6784,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4494 u102 102),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1430,(R Z5337 u90 90),Z1430,Z1430⟩,⟨(R (R Z2398 u78 78) u102 102),Z6094,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3333,Z6942,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,(R (R Z7164 u47 47) u111 111),(R u65 Z32 65)⟩,⟨Z879,(R (R (R Z4830 u32 32) u78 78) u96 96),Z879,Z879⟩,⟨Z1718,(R (R Z5516 u32 32) u96 96),Z1718,Z1718⟩,⟨(R u117 Z2739 117),Z6416,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z301,Z3878,(R (R Z7431 u47 47) u111 111),Z301⟩,⟨Z1070,Z4957,Z1070,Z1070⟩,⟨(R u104 Z2009 104),(R (R Z5630 u32 32) u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u121 Z2932 121),(R (R Z6677 u47 47) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z529,(R (R (R Z4262 u32 32) u90 90) u96 96),Z7723,Z529⟩,⟨(R u121 Z1274 121),(R Z5156 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2278,(R Z5776 u106 106),Z2278,Z2278⟩,⟨Z3098,Z6829,Z3098,Z3098⟩⟩,⟨⟨Z667,(R Z4587 u106 106),Z667,Z667⟩,⟨Z1476,(R (R Z5362 u90 90) u102 102),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6150,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3425,(R (R Z6998 u47 47) u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3727,Z7239,(R u68 (R u65 Z115 65) 68)⟩,⟨Z945,(R (R Z4848 u78 78) u102 102),Z945,Z945⟩,⟨Z1803,(R Z5550 u106 106),Z1803,Z1803⟩,⟨(R u53 Z2760 53),(R (R Z6484 u47 47) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3984 u78 78),(R (R Z7458 u47 47) u111 111),(R u4 Z345 4)⟩,⟨Z1123,(R (R Z4984 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u57 Z2091 57),(R (R Z5652 u32 32) u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2948 57),Z6722,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4414,Z7771,(R u4 Z561 4)⟩,⟨Z1313,Z5224,Z1313,Z1313⟩,⟨Z2328,Z5831,Z2328,Z2328⟩,⟨Z3158,(R (R Z6860 u47 47) u111 111),Z3158,Z3158⟩⟩,⟨⟨Z713,Z4698,Z713,Z713⟩,⟨Z1509,(R Z5401 u90 90),Z1509,Z1509⟩,⟨Z2613,(R (R Z6221 u47 47) u111 111),Z2613,Z2613⟩,⟨Z3495,Z7063,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3784,Z7298,(R u68 Z168 68)⟩,⟨(R u4 Z982 4),(R Z4873 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),(R (R (R Z5593 u32 32) u96 96) u102 102),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2822 53),Z6526,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4028 u78 78),Z7517,(R u1 Z398 1)⟩,⟨Z1157,Z5026,Z1157,Z1157⟩,⟨Z2157,(R Z5685 u102 102),Z2157,Z2157⟩,⟨(R u57 Z3002 57),Z6760,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z602,(R (R Z4450 u32 32) u96 96),Z602,Z602⟩,⟨Z1378,Z5261,Z1378,Z1378⟩,⟨Z2357,Z5994,Z2357,Z2357⟩,⟨Z3255,Z6904,Z3255,Z3255⟩⟩,⟨⟨Z743,(R (R Z4752 u78 78) u90 90),Z743,Z743⟩,⟨Z1567,(R (R Z5436 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2666,(R (R Z6284 u47 47) u111 111),Z2666,Z2666⟩,⟨Z3563,Z7090,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z7135,(R u1 Z18 1)⟩,⟨(R (R Z808 u78 78) u96 96),(R Z4812 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R Z1601 u96 96),Z5487,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u53 Z2724 53),Z6366,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z225,Z3841,Z7388,Z225⟩,⟨(R u53 Z1038 53),(R (R Z4924 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1945 u40 40),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2917 57),Z6612,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4202 u32 32) u96 96),(R (R Z7682 u47 47) u111 111),(R (R Z490 u90 90) u106 106)⟩,⟨(R u120 Z1212 120),(R (R Z5118 u32 32) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2242,Z5751,Z2242,Z2242⟩,⟨Z3060,Z6791,Z3060,Z3060⟩⟩,⟨⟨Z655,(R Z4512 u102 102),Z655,Z655⟩,⟨(R Z1444 u90 90),(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u64 Z2466 64),Z6112,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3351,Z6952,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3708,Z7178,(R u4 (R u1 Z36 1) 4)⟩,⟨Z894,(R (R (R Z4835 u32 32) u78 78) u96 96),Z894,Z894⟩,⟨Z1729,(R Z5521 u102 102),Z1729,Z1729⟩,⟨(R u117 Z2743 117),Z6434,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z322,Z3882,Z7440,Z322⟩,⟨Z1097,(R (R Z4966 u32 32) u96 96),Z1097,Z1097⟩,⟨Z2022,(R (R Z5635 u32 32) u96 96),Z2022,Z2022⟩,⟨(R u121 Z2936 121),Z6682,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z540,(R Z4284 u90 90),(R (R Z7730 u47 47) u111 111),Z540⟩,⟨(R u121 Z1280 121),(R Z5193 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2290 u106 106),Z5794,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3102,(R (R Z6836 u47 47) u111 111),Z3102,Z3102⟩⟩,⟨⟨Z671,Z4600,Z671,Z671⟩,⟨Z1487,(R (R Z5374 u90 90) u106 106),Z1487,Z1487⟩,⟨Z2573,(R (R Z6158 u47 47) u111 111),Z2573,Z2573⟩,⟨Z3452,(R (R Z7031 u47 47) u111 111),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3735,(R (R Z7254 u47 47) u111 111),(R u4 Z154 4)⟩,⟨Z956,(R Z4856 u78 78),Z956,Z956⟩,⟨Z1814,Z5566,Z1814,Z1814⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6502,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z3998 u32 32) u78 78) u96 96),Z7470,(R u68 Z365 68)⟩,⟨Z1127,(R (R Z4989 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u121 Z2123 121),(R Z5662 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2952 57),Z6733,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4426 u32 32) u96 96),(R (R Z7788 u47 47) u111 111),(R u68 Z574 68)⟩,⟨Z1347,(R (R (R Z5235 u32 32) u96 96) u102 102),Z1347,Z1347⟩,⟨(R Z2345 u111 111),Z5842,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3202,(R (R Z6875 u47 47) u111 111),Z3202,Z3202⟩⟩,⟨⟨Z722,Z4726,Z722,Z722⟩,⟨Z1519,(R Z5410 u90 90),Z1519,Z1519⟩,⟨Z2639,Z6234,Z2639,Z2639⟩,⟨Z3530,Z7068,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3791,(R (R Z7304 u47 47) u111 111),(R u68 Z172 68)⟩,⟨(R u4 Z989 4),(R Z4883 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6549,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4071 u32 32) u96 96),(R (R Z7536 u47 47) u111 111),(R u65 Z421 65)⟩,⟨Z1163,Z5045,Z1163,Z1163⟩,⟨Z2189,(R Z5697 u102 102),Z2189,Z2189⟩,⟨(R u57 Z3012 57),Z6768,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z609,(R (R Z4459 u32 32) u96 96),Z609,Z609⟩,⟨Z1389,Z5290,Z1389,Z1389⟩,⟨Z2361,Z6014,Z2361,Z2361⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z6914 u47 47) u111 111),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R Z753 u111 111),(R Z4759 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1571,(R (R Z5441 u32 32) u96 96),Z1571,Z1571⟩,⟨(R u120 Z2693 120),Z6302,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3569,Z7097,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R (R Z7142 u47 47) u111 111),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R (R Z4816 u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z5507,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2728 53),Z6382,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z248,Z3864,Z7402,Z248⟩,⟨(R u117 Z1056 117),Z4936,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,(R (R Z5620 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u57 Z2921 57),Z6623,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z512,Z4218,(R (R Z7694 u47 47) u111 111),Z512⟩,⟨(R u120 Z1224 120),(R (R Z5122 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2248,(R Z5760 u106 106),Z2248,Z2248⟩,⟨(R u64 Z3071 64),Z6802,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z659,Z4552,Z659,Z659⟩,⟨Z1458,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1458,Z1458⟩,⟨Z2493,Z6125,Z2493,Z2493⟩,⟨Z3357,Z6967,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3715,Z7192,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z914 u90 90),(R (R (R Z4839 u78 78) u102 102) u106 106),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5531 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u117 Z2748 117),Z6450,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z329,Z3886,Z7448,Z329⟩,⟨Z1104,Z4976,Z1104,Z1104⟩,⟨(R u104 Z2065 104),(R (R Z5640 u32 32) u96 96),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u121 Z2940 121),(R (R Z6702 u47 47) u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z545,(R (R Z4318 u32 32) u96 96),Z7743,Z545⟩,⟨Z1296,Z5208,Z1296,Z1296⟩,⟨(R Z2294 u106 106),Z5801,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6844,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z677,Z4620,Z677,Z677⟩,⟨Z1497,(R (R Z5381 u90 90) u106 106),Z1497,Z1497⟩,⟨Z2582,Z6182,Z2582,Z2582⟩,⟨Z3465,Z7048,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3741,(R (R Z7269 u47 47) u111 111),(R u68 Z160 68)⟩,⟨Z966,(R (R Z4861 u78 78) u106 106),Z966,Z966⟩,⟨(R u4 Z1822 4),Z5585,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2786 117),Z6515,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4008 u78 78),(R (R Z7483 u47 47) u111 111),(R u68 Z372 68)⟩,⟨Z1135,(R Z5001 u102 102),Z1135,Z1135⟩,⟨(R Z2131 u106 106),(R (R Z5669 u102 102) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2956 57),Z6740,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4434 u32 32) u96 96),(R (R Z7809 u47 47) u111 111),(R u68 Z583 68)⟩,⟨Z1364,(R (R Z5239 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2349,Z5861,Z2349,Z2349⟩,⟨(R Z3206 u128 128),Z6888,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z731 u47 47),(R Z4737 u78 78),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5421 u106 106),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2649,Z6250,Z2649,Z2649⟩,⟨Z3540,Z7074,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3803,Z7339,(R u1 Z176 1)⟩,⟨(R u68 Z1004 68),(R Z4895 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,(R (R Z5602 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u117 Z2846 117),Z6556,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4104,(R (R Z7561 u47 47) u111 111),(R u65 Z428 65)⟩,⟨Z1174,Z5056,Z1174,Z1174⟩,⟨(R Z2212 u47 47),(R Z5715 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3026 121),Z6774,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z639,(R (R Z4465 u32 32) u96 96),Z639,Z639⟩,⟨Z1393,Z5311,Z1393,Z1393⟩,⟨Z2365,Z6030,Z2365,Z2365⟩,⟨(R u64 Z3270 64),Z6928,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z757 u111 111),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1576 u32 32),(R Z5453 u102 102),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u120 Z2699 120),Z6318,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3575,Z7118,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,(R (R Z7149 u47 47) u111 111),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R (R (R (R Z4826 u32 32) u78 78) u96 96) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R (R Z5512 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2735 53),Z6406,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3874,Z7419,(R (R Z276 u78 78) u102 102)⟩,⟨(R u117 Z1064 117),(R Z4951 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z5625 u32 32) u96 96),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u57 Z2928 57),(R (R Z6642 u47 47) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z522,Z4242,(R (R Z7702 u47 47) u111 111),Z522⟩,⟨(R u57 Z1242 57),(R (R Z5128 u102 102) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2273,(R Z5767 u106 106),Z2273,Z2273⟩,⟨Z3087,Z6814,Z3087,Z3087⟩⟩,⟨⟨Z663,(R Z4570 u106 106),Z663,Z663⟩,⟨Z1472,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1472,Z1472⟩,⟨Z2507,Z6138,Z2507,Z2507⟩,⟨Z3385,Z6988,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3721,(R (R Z7199 u47 47) u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨Z935,(R (R Z4843 u78 78) u102 102),Z935,Z935⟩,⟨Z1782,Z5541,Z1782,Z1782⟩,⟨(R u117 Z2752 117),Z6474,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z334,(R (R Z3923 u32 32) u96 96),Z7453,Z334⟩,⟨Z1117,(R (R Z4980 u32 32) u96 96),Z1117,Z1117⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5645 u32 32) u96 96),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u121 Z2944 121),Z6717,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4370 u32 32) u96 96),Z7759,(R u4 Z554 4)⟩,⟨Z1305,Z5219,Z1305,Z1305⟩,⟨(R Z2319 u47 47),Z5809,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6852,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z707,Z4652,Z707,Z707⟩,⟨Z1505,(R Z5391 u90 90),Z1505,Z1505⟩,⟨Z2608,Z6213,Z2608,Z2608⟩,⟨Z3471,Z7058,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3776,(R (R Z7290 u47 47) u111 111),(R u68 Z164 68)⟩,⟨Z970,(R (R Z4866 u78 78) u106 106),Z970,Z970⟩,⟨(R u4 Z1834 4),(R (R (R Z5589 u32 32) u96 96) u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2818 53),Z6520,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4016 u78 78),Z7503,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1143,(R Z5015 u106 106),Z1143,Z1143⟩,⟨Z2149,(R Z5673 u102 102),Z2149,Z2149⟩,⟨(R (R Z2998 u90 90) u106 106),(R (R Z6745 u47 47) u111 111),(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4442 u32 32) u96 96),(R (R Z7843 u47 47) u111 111),(R u68 Z590 68)⟩,⟨Z1372,(R (R Z5244 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2353,Z5970,Z2353,Z2353⟩,⟨Z3211,Z6897,Z3211,Z3211⟩⟩,⟨⟨Z736,(R Z4742 u78 78),Z736,Z736⟩,⟨Z1553,(R (R Z5432 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2661,Z6273,Z2661,Z2661⟩,⟨Z3547,Z7080,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3809,Z7349,(R u65 Z206 65)⟩,⟨(R u68 Z1012 68),(R Z4902 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1909 117),(R (R Z5607 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2892 120),Z6562,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z440,(R (R Z4140 u32 32) u96 96),Z7586,Z440⟩,⟨Z1178,(R Z5080 u90 90),Z1178,Z1178⟩,⟨Z2224,Z5724,Z2224,Z2224⟩,⟨(R u121 Z3036 121),Z6779,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z645,(R Z4470 u102 102),Z645,Z645⟩,⟨Z1398,(R Z5326 u90 90),Z1398,Z1398⟩,⟨Z2377,Z6062,Z2377,Z2377⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z6934,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4798 u78 78) u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1593,(R Z5464 u106 106),Z1593,Z1593⟩,⟨(R u120 Z2705 120),Z6334,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3583,Z7124,Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3593,Z7132,(R u1 Z12 1)⟩,⟨Z793,(R Z4807 u78 78),Z793,Z793⟩,⟨Z1598,Z5474,Z1598,Z1598⟩,⟨Z2716,Z6354,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z214 65),Z3837,Z7366,(R u65 Z214 65)⟩,⟨Z1023,Z4918,Z1023,Z1023⟩,⟨(R Z1919 u102 102),(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R u104 Z2904 104) 120),(R (R Z6590 u47 47) u111 111),(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨Z462,Z4186,Z7639,Z462⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z5115 u32 32) u96 96) u102 102),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2239,Z5742,Z2239,Z2239⟩,⟨(R u121 Z3041 121),Z6788,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4502 u102 102),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5339 u90 90),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),Z6102,(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨Z3335,(R (R Z6943 u47 47) u111 111),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3684,Z7165,(R u65 Z33 65)⟩,⟨Z882,(R (R (R Z4831 u32 32) u78 78) u96 96),Z882,Z882⟩,⟨Z1723,(R (R Z5518 u32 32) u96 96),Z1723,Z1723⟩,⟨(R u117 Z2740 117),Z6418,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z302,Z3879,Z7434,Z302⟩,⟨Z1076,Z4963,Z1076,Z1076⟩,⟨(R u104 Z2010 104),(R (R Z5631 u32 32) u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u121 Z2933 121),(R (R Z6678 u47 47) u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z532,(R (R (R Z4264 u32 32) u90 90) u96 96),(R (R Z7724 u47 47) u111 111),Z532⟩,⟨(R u121 Z1276 121),Z5162,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2285,(R Z5778 u106 106),Z2285,Z2285⟩,⟨(R Z3099 u128 128),Z6830,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z668,(R Z4588 u106 106),Z668,Z668⟩,⟨Z1478,(R Z5364 u90 90),Z1478,Z1478⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6153,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,Z7005,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3729,Z7243,(R u68 (R u65 Z116 65) 68)⟩,⟨Z948,(R (R Z4849 u78 78) u106 106),Z948,Z948⟩,⟨Z1805,Z5552,Z1805,Z1805⟩,⟨(R u53 Z2761 53),Z6493,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3986 u78 78) u90 90),Z7459,(R u4 Z346 4)⟩,⟨Z1124,(R (R Z4985 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u57 Z2093 57),(R Z5655 u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2949 57),Z6727,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4416,Z7772,(R u4 Z563 4)⟩,⟨Z1314,(R Z5225 u106 106),Z1314,Z1314⟩,⟨Z2330,Z5836,Z2330,Z2330⟩,⟨(R u64 Z3173 64),Z6865,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z716,Z4702,Z716,Z716⟩,⟨Z1510,(R Z5402 u90 90),Z1510,Z1510⟩,⟨Z2623,(R (R Z6222 u47 47) u111 111),Z2623,Z2623⟩,⟨Z3501,Z7064,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3786,Z7300,(R u68 Z169 68)⟩,⟨(R u4 Z984 4),(R Z4875 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),(R (R (R Z5595 u32 32) u96 96) u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6534,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4032 u78 78),Z7522,(R u1 Z402 1)⟩,⟨Z1158,Z5027,Z1158,Z1158⟩,⟨Z2159,(R Z5686 u102 102),Z2159,Z2159⟩,⟨(R u57 Z3003 57),(R (R Z6761 u47 47) u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z603,(R (R Z4452 u32 32) u96 96),Z603,Z603⟩,⟨Z1379,Z5266,Z1379,Z1379⟩,⟨Z2358,Z5998,Z2358,Z2358⟩,⟨(R (R Z3258 u111 111) u128 128),Z6907,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z745,(R Z4754 u78 78),Z745,Z745⟩,⟨Z1568,(R (R Z5437 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2668,Z6286,Z2668,Z2668⟩,⟨Z3564,(R (R Z7092 u47 47) u111 111),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3606,Z7137,(R u65 Z20 65)⟩,⟨(R Z809 u96 96),(R (R (R Z4813 u32 32) u78 78) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1602 u96 96),Z5498,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u53 Z2725 53),Z6370,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z228,Z3854,(R (R Z7389 u47 47) u111 111),Z228⟩,⟨(R u53 Z1041 53),(R Z4925 u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1948 u40 40),(R (R Z5617 u32 32) u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z2918 57),Z6616,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4204 u32 32) u96 96),Z7688,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u120 Z1215 120),(R (R Z5119 u32 32) u96 96),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2243,(R Z5753 u106 106),Z2243,Z2243⟩,⟨Z3062,Z6795,Z3062,Z3062⟩⟩,⟨⟨Z656,Z4528,Z656,Z656⟩,⟨(R Z1445 u96 96),(R (R (R Z5343 u32 32) u90 90) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u64 Z2470 64),Z6114,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3352,Z6957,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3710,Z7179,(R u4 (R u1 Z37 1) 4)⟩,⟨Z903,(R (R (R Z4836 u32 32) u78 78) u96 96),Z903,Z903⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5522 u102 102) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u117 Z2744 117),Z6436,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z323,Z3883,(R (R Z7441 u47 47) u111 111),Z323⟩,⟨Z1098,(R Z4969 u106 106),Z1098,Z1098⟩,⟨(R Z2029 u111 111),(R (R Z5636 u32 32) u96 96),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2937 121),(R (R Z6689 u47 47) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z541,(R Z4286 u90 90),Z7737,Z541⟩,⟨(R Z1282 u90 90),(R (R (R Z5195 u32 32) u90 90) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2291 u106 106),Z5795,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3103 u128 128),Z6839,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z672,Z4604,Z672,Z672⟩,⟨Z1490,(R (R Z5375 u90 90) u106 106),Z1490,Z1490⟩,⟨Z2576,Z6162,Z2576,Z2576⟩,⟨Z3456,(R (R Z7034 u47 47) u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3737,Z7257,(R u4 Z157 4)⟩,⟨Z958,(R Z4858 u78 78),Z958,Z958⟩,⟨Z1815,Z5574,Z1815,Z1815⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6506,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R (R Z7471 u47 47) u111 111),(R u68 Z366 68)⟩,⟨Z1128,(R (R Z4990 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u121 Z2125 121),(R (R Z5663 u102 102) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),Z6737,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R (R Z7791 u47 47) u111 111),(R u68 Z577 68)⟩,⟨Z1349,(R (R Z5236 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2346,Z5846,Z2346,Z2346⟩,⟨Z3203,(R (R Z6878 u47 47) u111 111),Z3203,Z3203⟩⟩,⟨⟨(R Z728 u47 47),Z4730,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1520,(R Z5411 u90 90),Z1520,Z1520⟩,⟨Z2645,Z6238,Z2645,Z2645⟩,⟨Z3531,Z7071,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3792,Z7305,(R u68 Z173 68)⟩,⟨(R u4 Z990 4),(R Z4888 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R Z5599 u32 32) u96 96),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2843 117),Z6550,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4072 u32 32) u96 96),Z7542,(R u65 Z422 65)⟩,⟨Z1164,Z5046,Z1164,Z1164⟩,⟨Z2198,(R Z5701 u102 102),Z2198,Z2198⟩,⟨(R u57 Z3013 57),Z6769,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z615,(R (R Z4460 u32 32) u96 96),Z615,Z615⟩,⟨Z1390,Z5291,Z1390,Z1390⟩,⟨Z2362,(R (R Z6017 u47 47) u111 111),Z2362,Z2362⟩,⟨(R Z3263 u111 111),Z6917,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z754 u111 111),(R Z4765 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1572,(R (R Z5442 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2694,Z6306,Z2694,Z2694⟩,⟨Z3570,Z7098,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,Z7143,(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R Z4817 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R (R (R Z5509 u32 32) u96 96) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2729 53),Z6388,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z249,Z3866,Z7407,Z249⟩,⟨(R u117 Z1058 117),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1990,(R (R Z5622 u32 32) u96 96),Z1990,Z1990⟩,⟨(R u57 Z2922 57),Z6634,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z514,Z4222,Z7695,Z514⟩,⟨(R Z1229 u96 96),(R (R Z5124 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2254,(R Z5761 u106 106),Z2254,Z2254⟩,⟨Z3072,(R (R Z6803 u47 47) u111 111),Z3072,Z3072⟩⟩,⟨⟨Z660,(R Z4558 u106 106),Z660,Z660⟩,⟨Z1469,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1469,Z1469⟩,⟨(R u104 Z2495 104),Z6126,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3373,Z6977,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3716,Z7193,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z915 u90 90),(R (R Z4840 u78 78) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5532 u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u117 Z2749 117),Z6454,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z330,Z3887,Z7449,Z330⟩,⟨Z1110,Z4977,Z1110,Z1110⟩,⟨(R u120 (R u104 Z2066 104) 120),(R (R Z5641 u32 32) u96 96),(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u121 Z2941 121),Z6713,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z546,Z4358,Z7744,Z546⟩,⟨Z1299,(R (R Z5209 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2295,Z5804,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6845 u47 47) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z678,Z4642,Z678,Z678⟩,⟨Z1498,(R Z5383 u90 90),Z1498,Z1498⟩,⟨Z2585,Z6194,Z2585,Z2585⟩,⟨Z3467,(R (R Z7050 u47 47) u111 111),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3756,Z7283,(R u68 Z161 68)⟩,⟨Z967,(R (R Z4862 u78 78) u106 106),Z967,Z967⟩,⟨(R u4 Z1827 4),Z5586,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2788 117),Z6517,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R Z4010 u78 78) u106 106),(R (R Z7486 u47 47) u111 111),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1137,Z5010,Z1137,Z1137⟩,⟨Z2140,(R (R Z5670 u102 102) u106 106),Z2140,Z2140⟩,⟨(R u121 Z2973 121),Z6741,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4436 u32 32) u96 96),Z7810,(R u68 Z586 68)⟩,⟨Z1367,(R (R Z5240 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2350,Z5915,Z2350,Z2350⟩,⟨(R Z3207 u128 128),Z6889,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z732,(R (R (R Z4738 u32 32) u78 78) u96 96),Z732,Z732⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z5428,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2658,Z6254,Z2658,Z2658⟩,⟨Z3542,Z7077,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3805,Z7343,(R u1 Z180 1)⟩,⟨(R u68 Z1006 68),(R Z4896 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R (R Z5603 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2847 117),(R (R Z6557 u47 47) u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4112,Z7574,(R u65 Z430 65)⟩,⟨Z1175,(R (R Z5060 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2213,(R Z5716 u106 106),Z2213,Z2213⟩,⟨(R u121 Z3027 121),Z6775,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z640,(R (R Z4466 u32 32) u96 96),Z640,Z640⟩,⟨Z1394,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1394,Z1394⟩,⟨Z2366,Z6034,Z2366,Z2366⟩,⟨(R u64 Z3276 64),(R (R Z6929 u47 47) u111 111),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z758,(R (R (R Z4789 u78 78) u90 90) u106 106),Z758,Z758⟩,⟨Z1590,Z5461,Z1590,Z1590⟩,⟨Z2700,Z6320,Z2700,Z2700⟩,⟨Z3577,Z7119,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3679,Z7150,(R u65 Z29 65)⟩,⟨Z859,(R (R (R Z4827 u32 32) u78 78) u96 96),Z859,Z859⟩,⟨(R u65 Z1703 65),(R (R Z5513 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2736 53),Z6410,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3875,(R (R Z7420 u47 47) u111 111),(R (R Z279 u78 78) u102 102)⟩,⟨(R u117 Z1065 117),Z4952,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2003 u47 47),(R (R Z5626 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2929 57),(R (R Z6644 u47 47) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z523,Z4248,Z7707,Z523⟩,⟨(R u57 Z1245 57),Z5147,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2274,(R Z5769 u106 106),Z2274,Z2274⟩,⟨Z3092,Z6819,Z3092,Z3092⟩⟩,⟨⟨Z664,(R Z4578 u106 106),Z664,Z664⟩,⟨Z1473,(R (R (R Z5353 u90 90) u102 102) u106 106),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6140,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,(R (R Z6989 u47 47) u111 111),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3722,Z7220,(R u4 (R u1 Z90 1) 4)⟩,⟨Z938,(R (R Z4844 u78 78) u102 102),Z938,Z938⟩,⟨Z1796,(R Z5542 u106 106),Z1796,Z1796⟩,⟨Z2753,Z6478,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z335 4),(R Z3976 u78 78),Z7454,(R u4 Z335 4)⟩,⟨Z1118,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1118,Z1118⟩,⟨Z2083,(R (R Z5646 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u121 Z2945 121),Z6718,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4372 u32 32) u96 96),(R (R Z7760 u47 47) u111 111),(R u4 Z555 4)⟩,⟨Z1310,Z5220,Z1310,Z1310⟩,⟨Z2320,Z5815,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6853 u47 47) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z708,Z4656,Z708,Z708⟩,⟨Z1506,(R Z5394 u90 90),Z1506,Z1506⟩,⟨Z2609,Z6214,Z2609,Z2609⟩,⟨Z3472,Z7059,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3778,Z7295,(R u68 Z165 68)⟩,⟨(R u4 Z973 4),(R (R Z4867 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R (R (R Z5590 u32 32) u96 96) u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2819 53),(R (R Z6521 u47 47) u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4018 u78 78),Z7512,(R u1 Z389 1)⟩,⟨Z1146,(R Z5018 u106 106),Z1146,Z1146⟩,⟨Z2151,(R Z5677 u102 102),Z2151,Z2151⟩,⟨Z2999,Z6746,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4444 u32 32) u96 96),(R (R Z7846 u47 47) u111 111),(R u68 Z592 68)⟩,⟨Z1373,(R (R Z5245 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2354,Z5974,Z2354,Z2354⟩,⟨(R u64 Z3216 64),(R (R Z6898 u47 47) u111 111),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z737,(R Z4746 u78 78),Z737,Z737⟩,⟨Z1564,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1564,Z1564⟩,⟨Z2662,Z6274,Z2662,Z2662⟩,⟨Z3548,Z7085,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3823,(R (R Z7350 u47 47) u111 111),(R u65 Z207 65)⟩,⟨(R u68 Z1013 68),(R Z4903 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1911 117),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6564,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨Z446,(R Z4142 u102 102),Z7601,Z446⟩,⟨Z1179,(R Z5087 u90 90),Z1179,Z1179⟩,⟨Z2225,Z5731,Z2225,Z2225⟩,⟨(R u121 Z3037 121),Z6781,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4474 u102 102) u106 106),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1419 u32 32),(R (R (R Z5327 u32 32) u90 90) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6081,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3317,Z6936,Z3317,Z3317⟩⟩,⟨⟨Z780,(R (R (R Z4800 u32 32) u78 78) u96 96),Z780,Z780⟩,⟨Z1594,(R Z5466 u106 106),Z1594,Z1594⟩,⟨Z2706,Z6336,Z2706,Z2706⟩,⟨Z3585,(R (R Z7125 u47 47) u111 111),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3594,Z7133,(R u1 Z13 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4808 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1599,Z5476,Z1599,Z1599⟩,⟨(R u53 Z2721 53),Z6358,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3839,(R (R Z7367 u47 47) u111 111),(R u65 Z218 65)⟩,⟨(R u53 Z1027 53),Z4922,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1929,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1929,Z1929⟩,⟨(R (R u120 Z2907 120) u128 128),Z6602,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z464,Z4196,Z7648,Z464⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5116 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2240 u111 111),Z5745,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3052,Z6789,Z3052,Z3052⟩⟩,⟨⟨Z653,(R Z4506 u102 102),Z653,Z653⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R (R (R Z5340 u32 32) u90 90) u96 96) u102 102),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z6106,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨Z3337,Z6946,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R (R Z7167 u47 47) u111 111),(R u65 Z34 65)⟩,⟨Z890,(R (R (R Z4832 u32 32) u78 78) u96 96),Z890,Z890⟩,⟨Z1724,(R (R Z5519 u32 32) u96 96),Z1724,Z1724⟩,⟨(R u117 Z2741 117),Z6422,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z315,Z3880,Z7435,Z315⟩,⟨Z1088,Z4964,Z1088,Z1088⟩,⟨(R u104 Z2013 104),(R (R Z5632 u32 32) u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u121 Z2934 121),(R (R Z6679 u47 47) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z535,(R Z4278 u90 90),(R (R Z7727 u47 47) u111 111),Z535⟩,⟨(R u121 Z1277 121),Z5176,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2287,(R Z5782 u106 106),Z2287,Z2287⟩,⟨(R Z3100 u128 128),Z6834,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z669,Z4590,Z669,Z669⟩,⟨Z1479,(R Z5372 u90 90),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6154,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3428,(R (R Z7006 u47 47) u111 111),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3730,(R (R Z7245 u47 47) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨Z952,(R Z4851 u78 78),Z952,Z952⟩,⟨Z1808,Z5558,Z1808,Z1808⟩,⟨(R u53 Z2762 53),Z6494,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z3988 u78 78) u90 90),Z7464,(R u4 Z351 4)⟩,⟨Z1125,(R (R Z4986 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u57 Z2095 57),(R Z5660 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2950 57),(R (R Z6728 u47 47) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4422 u32 32) u96 96) u102 102),(R (R Z7773 u47 47) u111 111),(R u4 Z564 4)⟩,⟨Z1341,Z5232,Z1341,Z1341⟩,⟨(R Z2342 u111 111),Z5837,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u64 Z3174 64),(R (R Z6866 u47 47) u111 111),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z717,Z4704,Z717,Z717⟩,⟨Z1517,(R Z5406 u90 90),Z1517,Z1517⟩,⟨Z2634,(R (R Z6224 u47 47) u111 111),Z2634,Z2634⟩,⟨Z3503,(R (R Z7065 u47 47) u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3787,Z7302,(R u68 Z170 68)⟩,⟨(R u4 Z986 4),(R Z4881 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R (R Z5596 u32 32) u96 96) u102 102),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6542,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4046 u78 78),(R (R Z7528 u47 47) u111 111),(R u65 Z415 65)⟩,⟨Z1160,Z5035,Z1160,Z1160⟩,⟨Z2161,(R Z5691 u102 102),Z2161,Z2161⟩,⟨(R u57 Z3010 57),Z6764,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z605,(R (R Z4457 u32 32) u96 96),Z605,Z605⟩,⟨Z1384,Z5282,Z1384,Z1384⟩,⟨Z2359,Z6000,Z2359,Z2359⟩,⟨(R Z3259 u128 128),Z6908,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z748,(R (R (R Z4755 u32 32) u78 78) u96 96),Z748,Z748⟩,⟨Z1569,(R (R Z5438 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2669,Z6294,Z2669,Z2669⟩,⟨Z3566,Z7095,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,Z7140,(R u65 Z21 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R Z4814 u78 78) u102 102),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1603 u96 96),Z5501,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2726 53),Z6372,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z237,Z3860,(R (R Z7392 u47 47) u111 111),Z237⟩,⟨(R u53 Z1043 53),(R Z4927 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1949,(R (R Z5618 u32 32) u96 96),Z1949,Z1949⟩,⟨(R u57 Z2919 57),(R (R Z6618 u47 47) u111 111),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4206 u102 102),Z7689,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u120 Z1218 120),(R (R Z5120 u32 32) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2245,(R Z5755 u106 106),Z2245,Z2245⟩,⟨(R u64 Z3069 64),Z6796,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z657,Z4534,Z657,Z657⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R (R Z5344 u32 32) u90 90) u96 96),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u64 Z2473 64),Z6118,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3353,Z6960,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3712,Z7184,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z911 u90 90),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1761 u102 102),(R Z5525 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2745 117),(R (R Z6440 u47 47) u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z327,Z3884,Z7444,Z327⟩,⟨Z1101,Z4970,Z1101,Z1101⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5637 u32 32) u96 96),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2938 121),(R (R Z6690 u47 47) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z543,(R Z4290 u90 90),(R (R Z7738 u47 47) u111 111),Z543⟩,⟨Z1293,(R Z5205 u90 90),Z1293,Z1293⟩,⟨(R Z2292 u106 106),Z5796,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3104 u128 128),Z6840,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z675,Z4612,Z675,Z675⟩,⟨Z1495,(R (R Z5376 u90 90) u106 106),Z1495,Z1495⟩,⟨Z2579,Z6170,Z2579,Z2579⟩,⟨Z3458,Z7038,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3738,Z7261,(R u4 Z158 4)⟩,⟨Z961,(R (R Z4859 u78 78) u106 106),Z961,Z961⟩,⟨Z1816,Z5576,Z1816,Z1816⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6513,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7479,(R u104 (R u68 Z367 68) 104)⟩,⟨Z1129,(R Z4994 u102 102),Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R (R Z5664 u102 102) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2954 57),Z6738,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4431 u32 32) u96 96) u106 106),Z7792,(R u68 Z580 68)⟩,⟨Z1358,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1358,Z1358⟩,⟨(R Z2347 u111 111),Z5854,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3204,Z6885,Z3204,Z3204⟩⟩,⟨⟨(R Z729 u47 47),Z4732,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1535,(R Z5416 u90 90),Z1535,Z1535⟩,⟨Z2646,Z6242,Z2646,Z2646⟩,⟨Z3534,Z7072,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3799,Z7316,(R u68 Z174 68)⟩,⟨(R u68 Z999 68),(R Z4889 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R Z5600 u32 32) u96 96),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2844 117),Z6553,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4080,Z7544,(R u65 Z424 65)⟩,⟨Z1169,Z5054,Z1169,Z1169⟩,⟨Z2204,(R Z5708 u106 106),Z2204,Z2204⟩,⟨(R u57 Z3014 57),Z6770,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z637,(R (R Z4462 u32 32) u96 96),Z637,Z637⟩,⟨Z1391,Z5296,Z1391,Z1391⟩,⟨Z2363,(R (R Z6018 u47 47) u111 111),Z2363,Z2363⟩,⟨(R u64 Z3265 64),Z6923,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R Z755 u111 111),(R (R (R Z4771 u32 32) u78 78) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1573,(R Z5447 u102 102),Z1573,Z1573⟩,⟨(R u120 Z2697 120),Z6310,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3572,Z7108,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,Z7147,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z4823 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R (R Z5510 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2731 53),(R (R Z6390 u47 47) u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z250,Z3868,Z7413,Z250⟩,⟨(R u117 Z1059 117),(R Z4946 u90 90),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z1998 u40 40) u47 47),(R (R Z5623 u32 32) u96 96),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u57 Z2926 57),Z6638,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z515,Z4226,Z7697,Z515⟩,⟨Z1235,(R (R Z5125 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2267,(R Z5762 u106 106),Z2267,Z2267⟩,⟨Z3076,Z6808,Z3076,Z3076⟩⟩,⟨⟨Z661,(R Z4562 u106 106),Z661,Z661⟩,⟨Z1470,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1470,Z1470⟩,⟨(R u104 Z2498 104),Z6130,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3382,Z6978,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3718,Z7197,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z916 u90 90),(R (R Z4841 u78 78) u102 102),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1765,Z5536,Z1765,Z1765⟩,⟨(R u117 Z2750 117),Z6462,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z332,Z3891,(R (R Z7450 u47 47) u111 111),Z332⟩,⟨Z1113,Z4978,Z1113,Z1113⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z5642 u32 32) u96 96),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2942 121),Z6715,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4364,(R (R Z7745 u47 47) u111 111),(R u4 Z548 4)⟩,⟨Z1300,(R Z5210 u102 102),Z1300,Z1300⟩,⟨(R Z2316 u47 47),Z5806,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6846,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z705,Z4646,Z705,Z705⟩,⟨Z1499,(R Z5387 u90 90),Z1499,Z1499⟩,⟨Z2601,Z6202,Z2601,Z2601⟩,⟨Z3469,Z7053,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3763,(R (R Z7284 u47 47) u111 111),(R u68 Z162 68)⟩,⟨Z968,(R (R Z4863 u78 78) u106 106),Z968,Z968⟩,⟨(R u4 Z1828 4),(R (R (R Z5587 u32 32) u96 96) u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2806,Z6518,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4011 u78 78) u106 106),Z7490,(R u68 Z377 68)⟩,⟨Z1140,(R Z5012 u106 106),Z1140,Z1140⟩,⟨Z2145,(R (R Z5671 u102 102) u106 106),Z2145,Z2145⟩,⟨(R u121 Z2974 121),Z6743,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4438 u32 32) u96 96),(R (R Z7812 u47 47) u111 111),(R u68 Z587 68)⟩,⟨Z1368,(R (R Z5241 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2351,Z5958,Z2351,Z2351⟩,⟨(R Z3208 u128 128),Z6891,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z733,(R Z4740 u78 78),Z733,Z733⟩,⟨(R (R Z1550 u78 78) u96 96),Z5430,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2659,Z6258,Z2659,Z2659⟩,⟨Z3545,Z7078,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3806,Z7344,(R u1 Z186 1)⟩,⟨(R u68 Z1008 68),(R Z4897 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),(R (R Z5605 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2848 117),(R (R Z6558 u47 47) u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4126 u90 90),Z7579,(R u65 Z431 65)⟩,⟨Z1176,Z5072,Z1176,Z1176⟩,⟨(R Z2215 u47 47),Z5717,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3028 121),(R (R Z6776 u47 47) u111 111),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z641,(R (R Z4467 u32 32) u96 96),Z641,Z641⟩,⟨Z1396,(R Z5319 u90 90),Z1396,Z1396⟩,⟨Z2367,Z6038,Z2367,Z2367⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z6932,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩,⟨⟨Z760,(R (R Z4790 u78 78) u90 90),Z760,Z760⟩,⟨Z1591,Z5462,Z1591,Z1591⟩,⟨(R u120 Z2703 120),Z6330,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3578,Z7120,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3680,(R (R Z7155 u47 47) u111 111),(R u65 Z30 65)⟩,⟨Z864,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z864,Z864⟩,⟨Z1706,(R (R Z5514 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u117 Z2737 117),Z6412,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3876,Z7429,(R (R Z280 u78 78) u102 102)⟩,⟨(R u117 Z1067 117),(R (R Z4953 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2004 104),(R (R Z5627 u32 32) u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u121 Z2930 121),Z6673,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z525,Z4250,Z7708,Z525⟩,⟨(R u57 Z1248 57),(R Z5148 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2275,(R Z5772 u106 106),Z2275,Z2275⟩,⟨Z3093,Z6825,Z3093,Z3093⟩⟩,⟨⟨Z665,(R Z4582 u106 106),Z665,Z665⟩,⟨Z1474,(R (R Z5355 u90 90) u102 102),Z1474,Z1474⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6142,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3417,Z6992,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3724,(R (R Z7224 u47 47) u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨Z942,(R (R Z4846 u78 78) u102 102),Z942,Z942⟩,⟨Z1797,(R Z5544 u106 106),Z1797,Z1797⟩,⟨(R u53 Z2758 53),Z6480,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3978 u78 78),Z7456,(R u4 Z339 4)⟩,⟨Z1119,(R (R Z4982 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u57 Z2086 57),(R (R Z5650 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2946,Z6719,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z557 4),(R Z4374 u102 102),(R (R Z7763 u47 47) u111 111),(R u4 Z557 4)⟩,⟨Z1311,Z5221,Z1311,Z1311⟩,⟨(R Z2321 u47 47),Z5821,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6854,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z710,Z4690,Z710,Z710⟩,⟨Z1507,(R Z5396 u90 90),Z1507,Z1507⟩,⟨Z2610,Z6218,Z2610,Z2610⟩,⟨Z3473,Z7060,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3780,Z7296,(R u68 Z166 68)⟩,⟨(R u4 Z976 4),(R Z4869 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R (R (R Z5591 u32 32) u96 96) u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2820 53),(R (R Z6522 u47 47) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4022 u78 78),Z7513,(R u1 Z392 1)⟩,⟨Z1151,(R Z5019 u106 106),Z1151,Z1151⟩,⟨Z2154,(R Z5679 u102 102),Z2154,Z2154⟩,⟨(R u57 Z3000 57),Z6748,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z595,(R (R Z4446 u32 32) u96 96),(R (R Z7849 u47 47) u111 111),Z595⟩,⟨Z1374,(R (R Z5246 u32 32) u96 96),Z1374,Z1374⟩,⟨Z2355,Z5986,Z2355,Z2355⟩,⟨(R u64 Z3218 64),Z6901,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z739,(R Z4748 u78 78),Z739,Z739⟩,⟨Z1565,(R (R Z5434 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2663,Z6278,Z2663,Z2663⟩,⟨Z3550,Z7086,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3830,Z7353,(R u65 Z208 65)⟩,⟨(R u68 Z1015 68),(R Z4905 u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1913 117),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6581,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z452,(R Z4150 u106 106),(R (R Z7609 u47 47) u111 111),Z452⟩,⟨Z1180,(R (R Z5089 u32 32) u96 96),Z1180,Z1180⟩,⟨(R Z2236 u111 111),Z5736,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3038 121),Z6782,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4482 u102 102),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1420 u32 32),(R (R Z5328 u90 90) u102 102),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R Z6090 u47 47) u111 111),(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨Z3323,Z6937,Z3323,Z3323⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4801 u78 78) u102 102),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1595,(R Z5470 u106 106),Z1595,Z1595⟩,⟨Z2707,(R (R Z6338 u47 47) u111 111),Z2707,Z2707⟩,⟨Z3586,Z7126,Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3595,(R (R Z7134 u47 47) u111 111),(R u1 Z15 1)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z4810 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R Z1600 u96 96),Z5479,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u53 Z2722 53),Z6362,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3840,Z7373,(R u65 Z219 65)⟩,⟨(R u53 Z1032 53),Z4923,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1933,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1933,Z1933⟩,⟨(R u57 Z2916 57),Z6610,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4201 u32 32) u96 96),Z7656,(R (R Z487 u78 78) u90 90)⟩,⟨Z1211,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1211,Z1211⟩,⟨(R Z2241 u111 111),Z5746,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u64 Z3058 64),(R (R Z6790 u47 47) u111 111),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z654,(R Z4510 u102 102),Z654,Z654⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R (R Z5341 u32 32) u90 90) u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2454,Z6110,Z2454,Z2454⟩,⟨Z3341,Z6950,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z7173,Z35⟩,⟨Z891,(R (R (R Z4833 u32 32) u78 78) u96 96),Z891,Z891⟩,⟨Z1726,(R (R Z5520 u32 32) u96 96),Z1726,Z1726⟩,⟨(R u117 Z2742 117),Z6430,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z321,Z3881,Z7439,Z321⟩,⟨Z1093,Z4965,Z1093,Z1093⟩,⟨Z2016,(R (R Z5633 u32 32) u96 96),Z2016,Z2016⟩,⟨(R u121 Z2935 121),(R (R Z6680 u47 47) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z538,(R Z4282 u90 90),Z7728,Z538⟩,⟨(R u121 Z1279 121),Z5177,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2289 u106 106),(R Z5787 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3101 u128 128),Z6835,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z670,Z4596,Z670,Z670⟩,⟨Z1481,(R (R Z5373 u90 90) u106 106),Z1481,Z1481⟩,⟨Z2560,Z6156,Z2560,Z2560⟩,⟨Z3451,(R (R Z7028 u47 47) u111 111),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3733,Z7248,(R u68 (R u65 Z118 65) 68)⟩,⟨Z954,(R Z4853 u78 78),Z954,Z954⟩,⟨Z1813,Z5565,Z1813,Z1813⟩,⟨(R u53 Z2763 53),Z6498,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R (R Z7465 u47 47) u111 111),(R u68 Z361 68)⟩,⟨Z1126,(R (R Z4988 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u121 Z2121 121),(R Z5661 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2951 57),Z6732,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4424 u32 32) u96 96) u102 102),Z7787,(R u4 Z566 4)⟩,⟨Z1346,Z5234,Z1346,Z1346⟩,⟨(R Z2344 u111 111),Z5841,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3183,Z6874,Z3183,Z3183⟩⟩,⟨⟨Z719,Z4708,Z719,Z719⟩,⟨Z1518,(R Z5407 u90 90),Z1518,Z1518⟩,⟨Z2635,Z6226,Z2635,Z2635⟩,⟨Z3527,Z7066,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3789,Z7303,(R u68 Z171 68)⟩,⟨(R u4 Z987 4),(R Z4882 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),(R (R (R Z5597 u32 32) u96 96) u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6544,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4070 u32 32) u96 96),Z7535,(R u65 Z418 65)⟩,⟨Z1161,Z5044,Z1161,Z1161⟩,⟨Z2162,(R Z5692 u102 102),Z2162,Z2162⟩,⟨(R u57 Z3011 57),Z6767,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z607,(R (R Z4458 u32 32) u96 96),Z607,Z607⟩,⟨Z1388,Z5283,Z1388,Z1388⟩,⟨Z2360,Z6010,Z2360,Z2360⟩,⟨(R (R Z3260 u111 111) u128 128),Z6913,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z752,(R (R Z4758 u78 78) u106 106),Z752,Z752⟩,⟨Z1570,(R (R Z5440 u32 32) u96 96),Z1570,Z1570⟩,⟨(R Z2692 u56 56),Z6298,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3568,Z7096,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7141,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z4815 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1604 u96 96),Z5502,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u53 Z2727 53),Z6374,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z243,Z3861,Z7401,Z243⟩,⟨(R u117 Z1053 117),Z4934,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1950 u40 40),(R (R Z5619 u32 32) u96 96),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z2920 57),Z6622,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z493,(R Z4214 u106 106),Z7693,Z493⟩,⟨(R u120 Z1221 120),(R (R Z5121 u32 32) u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2246,(R Z5758 u106 106),Z2246,Z2246⟩,⟨(R u64 Z3070 64),Z6797,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z658,Z4550,Z658,Z658⟩,⟨Z1447,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1447,Z1447⟩,⟨(R u104 Z2491 104),Z6122,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3355,Z6961,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3713,(R (R Z7185 u47 47) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨Z913,(R (R Z4838 u78 78) u102 102),Z913,Z913⟩,⟨(R Z1762 u106 106),(R Z5529 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2747 117),Z6442,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z328,Z3885,Z7445,Z328⟩,⟨Z1102,Z4973,Z1102,Z1102⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z5638 u32 32) u96 96),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2939 121),(R (R Z6692 u47 47) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z544,(R Z4310 u90 90),Z7739,Z544⟩,⟨Z1294,(R Z5207 u90 90),Z1294,Z1294⟩,⟨Z2293,Z5797,Z2293,Z2293⟩,⟨Z3105,Z6843,Z3105,Z3105⟩⟩,⟨⟨Z676,Z4616,Z676,Z676⟩,⟨Z1496,(R (R Z5379 u90 90) u106 106),Z1496,Z1496⟩,⟨Z2581,Z6174,Z2581,Z2581⟩,⟨Z3462,Z7042,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3739,(R (R Z7262 u47 47) u111 111),(R u68 Z159 68)⟩,⟨Z964,(R (R Z4860 u78 78) u106 106),Z964,Z964⟩,⟨Z1817,Z5584,Z1817,Z1817⟩,⟨(R u117 Z2784 117),Z6514,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4004 u78 78) u102 102),(R (R Z7480 u47 47) u111 111),(R u68 Z371 68)⟩,⟨Z1134,(R Z5000 u102 102),Z1134,Z1134⟩,⟨(R u121 Z2128 121),(R (R Z5665 u102 102) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2955 57),Z6739,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R (R Z7800 u47 47) u111 111),(R u68 Z581 68)⟩,⟨Z1363,(R (R Z5238 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2348,Z5856,Z2348,Z2348⟩,⟨(R Z3205 u128 128),Z6886,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z730 u47 47),(R Z4736 u78 78),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5418 u32 32) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2648,Z6246,Z2648,Z2648⟩,⟨Z3538,Z7073,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z175,Z3801,Z7333,Z175⟩,⟨(R u68 Z1002 68),(R Z4893 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),(R (R Z5601 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2845 117),Z6554,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4088,(R (R Z7558 u47 47) u111 111),(R u65 Z427 65)⟩,⟨Z1172,Z5055,Z1172,Z1172⟩,⟨(R Z2210 u47 47),(R Z5709 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3015 57),Z6772,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z638,(R (R Z4464 u32 32) u96 96),Z638,Z638⟩,⟨Z1392,Z5302,Z1392,Z1392⟩,⟨Z2364,Z6022,Z2364,Z2364⟩,⟨(R u64 Z3267 64),Z6927,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4785 u78 78) u90 90),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1574 u32 32),(R Z5451 u102 102),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u120 Z2698 120),Z6314,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3574,(R (R Z7115 u47 47) u111 111),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,Z7148,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z4825 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2732 53),Z6394,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3873,Z7418,(R Z275 u78 78)⟩,⟨(R u117 Z1062 117),(R Z4950 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z5624 u32 32) u96 96),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u57 Z2927 57),Z6640,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z517,Z4234,Z7701,Z517⟩,⟨(R u57 Z1239 57),(R (R Z5126 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2268,(R Z5766 u106 106),Z2268,Z2268⟩,⟨Z3086,Z6809,Z3086,Z3086⟩⟩,⟨⟨Z662,(R Z4564 u106 106),Z662,Z662⟩,⟨Z1471,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1471,Z1471⟩,⟨(R (R Z2503 u111 111) u128 128),Z6134,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3384,(R (R Z6979 u47 47) u111 111),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3719,Z7198,(R u68 (R u65 Z65 65) 68)⟩,⟨Z917,(R (R Z4842 u78 78) u102 102),Z917,Z917⟩,⟨Z1776,Z5539,Z1776,Z1776⟩,⟨(R u117 Z2751 117),Z6464,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z333,Z3892,Z7451,Z333⟩,⟨Z1116,(R (R (R Z4979 u32 32) u96 96) u102 102),Z1116,Z1116⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R Z5644 u32 32) u96 96),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2943 121),Z6716,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4368,(R (R Z7751 u47 47) u111 111),(R u4 Z551 4)⟩,⟨Z1302,(R Z5212 u106 106),Z1302,Z1302⟩,⟨(R Z2318 u47 47),Z5808,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6848,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z706,Z4650,Z706,Z706⟩,⟨Z1500,(R Z5389 u90 90),Z1500,Z1500⟩,⟨Z2607,Z6204,Z2607,Z2607⟩,⟨Z3470,Z7057,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3775,(R (R Z7287 u47 47) u111 111),(R u68 Z163 68)⟩,⟨Z969,(R (R Z4865 u78 78) u106 106),Z969,Z969⟩,⟨(R u4 Z1833 4),(R (R (R (R Z5588 u32 32) u96 96) u102 102) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2817 53),Z6519,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R Z4012 u78 78) u106 106),Z7492,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1141,(R Z5014 u106 106),Z1141,Z1141⟩,⟨Z2147,(R Z5672 u102 102),Z2147,Z2147⟩,⟨(R u121 Z2977 121),Z6744,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4440 u32 32) u96 96),(R (R Z7827 u47 47) u111 111),(R u68 Z589 68)⟩,⟨Z1370,(R (R Z5242 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2352,Z5966,Z2352,Z2352⟩,⟨Z3209,Z6892,Z3209,Z3209⟩⟩,⟨⟨Z734,(R (R Z4741 u78 78) u106 106),Z734,Z734⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z5431 u32 32) u96 96) u102 102),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2660,Z6262,Z2660,Z2660⟩,⟨Z3546,(R (R Z7079 u47 47) u111 111),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3808,Z7348,(R u65 Z202 65)⟩,⟨(R u68 Z1010 68),(R Z4901 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),(R (R Z5606 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R (R Z6560 u47 47) u111 111),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z436,(R (R Z4138 u32 32) u96 96),Z7580,Z436⟩,⟨Z1177,(R (R (R Z5075 u32 32) u90 90) u96 96),Z1177,Z1177⟩,⟨Z2219,Z5722,Z2219,Z2219⟩,⟨(R u121 Z3029 121),Z6777,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z644,(R (R Z4468 u32 32) u96 96),Z644,Z644⟩,⟨Z1397,(R Z5325 u90 90),Z1397,Z1397⟩,⟨Z2368,Z6042,Z2368,Z2368⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z6933,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨Z762,(R (R Z4793 u78 78) u90 90),Z762,Z762⟩,⟨Z1592,Z5463,Z1592,Z1592⟩,⟨(R u120 Z2704 120),Z6332,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3579,Z7123,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3682,Z7163,(R u65 Z31 65)⟩,⟨Z873,(R (R (R Z4829 u32 32) u78 78) u96 96),Z873,Z873⟩,⟨Z1712,(R (R Z5515 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u117 Z2738 117),Z6414,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,Z3877,Z7430,Z281⟩,⟨(R u117 Z1069 117),(R Z4954 u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z2007 104),(R (R Z5629 u32 32) u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u121 Z2931 121),Z6674,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z526,Z4252,(R (R Z7715 u47 47) u111 111),Z526⟩,⟨(R u57 Z1253 57),(R Z5154 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2276,(R Z5773 u106 106),Z2276,Z2276⟩,⟨Z3094,(R (R Z6826 u47 47) u111 111),Z3094,Z3094⟩⟩,⟨⟨Z666,(R Z4586 u106 106),Z666,Z666⟩,⟨Z1475,(R (R Z5357 u90 90) u102 102),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6149,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,Z6997,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3726,(R (R Z7235 u47 47) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z944,(R (R Z4847 u78 78) u102 102),Z944,Z944⟩,⟨Z1802,(R Z5545 u106 106),Z1802,Z1802⟩,⟨(R u53 Z2759 53),(R (R Z6482 u47 47) u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3982 u78 78),Z7457,(R u4 Z340 4)⟩,⟨Z1122,(R (R Z4983 u32 32) u96 96),Z1122,Z1122⟩,⟨(R u57 Z2089 57),(R (R Z5651 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),Z6721,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4382 u106 106),Z7769,(R u4 Z560 4)⟩,⟨Z1312,(R (R Z5222 u32 32) u96 96),Z1312,Z1312⟩,⟨Z2326,Z5827,Z2326,Z2326⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6859,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z711,Z4692,Z711,Z711⟩,⟨Z1508,(R Z5398 u90 90),Z1508,Z1508⟩,⟨Z2611,Z6220,Z2611,Z2611⟩,⟨Z3489,Z7061,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3782,Z7297,(R u68 Z167 68)⟩,⟨(R u4 Z978 4),(R Z4870 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R (R Z5592 u32 32) u96 96) u102 102),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2821 53),(R (R Z6524 u47 47) u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4026 u78 78),Z7514,(R u1 Z396 1)⟩,⟨Z1155,(R Z5020 u106 106),Z1155,Z1155⟩,⟨Z2156,(R Z5680 u102 102),Z2156,Z2156⟩,⟨(R u57 Z3001 57),Z6749,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z599,(R (R Z4448 u32 32) u96 96),Z599,Z599⟩,⟨Z1377,(R (R Z5248 u102 102) u106 106),Z1377,Z1377⟩,⟨Z2356,Z5990,Z2356,Z2356⟩,⟨(R Z3237 u47 47),Z6902,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z742,(R Z4750 u78 78),Z742,Z742⟩,⟨Z1566,(R (R Z5435 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2665,(R (R Z6282 u47 47) u111 111),Z2665,Z2665⟩,⟨Z3551,Z7087,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3833,Z7358,(R u65 Z212 65)⟩,⟨(R u68 Z1016 68),(R (R Z4908 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2898 120),Z6582,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z453,Z4166,(R (R Z7624 u47 47) u111 111),Z453⟩,⟨Z1181,Z5101,Z1181,Z1181⟩,⟨(R Z2237 u111 111),Z5740,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3039 121),Z6783,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z648 u78 78),(R Z4486 u102 102),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1429,(R Z5334 u90 90),Z1429,Z1429⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z6092 u47 47) u111 111),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3331,Z6941,Z3331,Z3331⟩⟩,⟨⟨(R Z784 u32 32),(R Z4802 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1596,(R Z5471 u106 106),Z1596,Z1596⟩,⟨(R u120 Z2709 120),Z6342,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3589,Z7128,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37324 ok37324)
